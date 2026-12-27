import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 11342749829) (lf 1144030862913814612) (lf 11342749829) (lf 11342749829)) (node (lf 114912455614601) (lf 936847139521822752) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484325) (lf 130852622024736) (lf 16980484325) (lf 16980484325))) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1941681) (lf 139648178307096) (lf 1941681) (lf 1941681)) (node (lf 9076770979996205891734) (lf 96766150443016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 1071953475720151088) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143619751945) (lf 900805696709787676) (lf 18143619751945) (lf 18143619751945)) (node (lf 516135) (lf 136353669906516) (lf 516135) (lf 516135)) (node (lf 123710025195679) (lf 936825694481678348) (lf 123710025195679) (lf 123710025195679)) (lf 17249050869)) (node (node (lf 18144022454295) (lf 98965375549492) (lf 18144022454295) (lf 18144022454295)) (node (lf 1135012671697354908) (lf 1116978477548830748) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 108203214782563847118798886) (lf 130851816718356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 128657491771530) (lf 1466460) (lf 128657491771530) (lf 128657491771530)) (node (lf 131407344877742) (lf 118758262374436) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86871016292486) (lf 13087801408) (lf 86871016292486) (lf 86871016292486)) (node (lf 96218744414351) (lf 95668115193886) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426767385) (lf 999873890375925768) (lf 66526426767385) (lf 66526426767385)) (node (lf 974951) (lf 130855843250256) (lf 974951) (lf 974951))) (node (node (lf 101715094446217) (lf 963857191004717086) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023575) (lf 16912449648) (lf 2023575) (lf 2023575)) (node (lf 53332690051105) (lf 96766553096206) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099734106302)) (node (node (lf 122608365592719) (lf 1144021520219095098) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 9150593959243499175976) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498697) (lf 6272631660065350516762) (lf 57731273498697) (lf 57731273498697)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 1117019160754192486) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 1112511168247480408) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 7969786166841337839658) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 16644595832) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 126455112319016) (lf 62126769446959) (lf 62126769446959)) (node (lf 136903762026697) (lf 8781316788803793485836) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641107641) (lf 129757942218856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87421711769747) (lf 954870334661230632) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 7822203197156533583896) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490641) (lf 8781343814799604269076) (lf 141302345490641) (lf 141302345490641)) (lf 70926889590881)) (node (node (lf 53330676293661) (lf 1116999922857476160) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559289) (lf 9150593972437638709312) (lf 17248559289) (lf 17248559289)) (node (lf 62129453998121) (lf 118757591285786) (lf 62129453998121) (lf 62129453998121)) (lf 3326241))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 1098997070630109332) (lf 5903624711100845686792) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023603) (lf 8781650071668893925418) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309060) (lf 1026904287253135384) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466515) (lf 116561118134336) (lf 1466515) (lf 1466515)) (node (lf 1126021967331868826) (lf 93467883945996) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599003) (lf 1071975465952706648) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 95666840666158) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 8486258964412544385052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8634112179769926238370) (lf 8781388850795878055956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751809)) (node (node (lf 864779649745649816) (lf 1135017070347386952) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1035945575462789314) (lf 1117019159479058534) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425576) (lf 738678305993293856) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309873)))) (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 15369281669) (lf 1035945575126450262) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013001) (lf 972867687452180516) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856897071) (lf 8707836068278599090208) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171595) (lf 13087506460) (lf 1171595) (lf 1171595)) (node (lf 15906152589) (lf 98966515908636) (lf 15906152589) (lf 15906152589)) (node (lf 53332287348821) (lf 8707655911099364409352) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114405) (lf 118760544075846) (lf 16712114405) (lf 16712114405))) (node (node (lf 84628054252200188107210772) (lf 963856091493089308) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 126458199326806) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 8781650055176219508748) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 52229017165839) (lf 1135006071473012788) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 8265006123018195828766) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 8781541973183208931348) (lf 131407277777063) (lf 131407277777063)) (lf 3211529))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 1144037463741677664) (lf 57727649128485) (lf 57727649128485)) (node (lf 893021) (lf 15570722920) (lf 893021) (lf 893021)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (node (lf 131403384971407) (lf 117658348077086) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441764553) (lf 1152996279988224008) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023655) (lf 127557845188696) (lf 2023655) (lf 2023655))) (node (node (lf 119307817394313) (lf 107212987826206) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825639465) (lf 139654889193596) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329633) (lf 122055320911886) (lf 70925010329633) (lf 70925010329633)) (lf 2105473)) (node (node (lf 8191210140627843104910) (lf 954870336271843392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356162593) (lf 1026913081534218280) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243881) (lf 738675007458410522) (lf 62129454243881) (lf 62129454243881)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3260783) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 1144040762276560998) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698602707) (lf 1112519965682810988) (lf 14698602707) (lf 14698602707)) (node (lf 111225898279995991730552880) (lf 114360618450986) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86321931657363) (lf 17047249022) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369155863667154990) (lf 139649252048936) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 123709622395033) (lf 7305604284502109274124) (lf 123709622395033) (lf 123709622395033)) (node (lf 136904835801273) (lf 140753327095916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6862900449933387776138) (lf 1035935127954047016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 8265096191712208519192) (lf 16711622825) (lf 16711622825)) (node (lf 123709622460577) (lf 87970862596116) (lf 123709622460577) (lf 123709622460577)) (lf 70926889394241)) (node (node (lf 10625756967207516225564) (lf 1144021520621748288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197630113) (lf 9298276011418640646208) (lf 141300197630113) (lf 141300197630113)) (node (lf 108807751488355205353373736) (lf 129752707727386) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408169))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879669901) (lf 95667712540696) (lf 11879669901) (lf 11879669901)) (node (lf 52232775721031) (lf 8191020976244990836744) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 11811913776) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 107212585173016) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530132) (lf 136352327729216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556701) (lf 8191147079233580695564) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 1071978764487606364) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521223397525) (lf 1135014320159031342) (lf 88521223397525) (lf 88521223397525)) (node (lf 1532061) (lf 8264925057125391384604) (lf 1532061) (lf 1532061)) (node (lf 107598678076773038304280612) (lf 8560054943508725055508) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 9482770506747171569856)) (node (node (lf 1008911880453062808) (lf 963886881576763476) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1646665) (lf 666607519627640840) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 7305676353091263610912) (lf 16846266603) (lf 16846266603)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 1117010368419266646) (lf 6912598055) (lf 6912598055)) (node (lf 972891882211819656) (lf 12013928496) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1648379043718676526) (lf 1062937480238170144) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 147336437276676) (lf 13087604776) (lf 147336437276676) (lf 147336437276676)) (node (lf 26941189349391) (lf 117658213859356) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332287348761) (lf 9127559176) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549845) (lf 129755660517446) (lf 16980549845) (lf 16980549845))) (node (node (lf 84122774184073) (lf 1116978478823964700) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 138553498501216) (lf 1564851) (lf 1564851)) (node (lf 1008928926708973726) (lf 5903624714399380570126) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358985967)) (node (node (lf 88521357582479) (lf 864793392365174842) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341871) (lf 900812291967615016) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 1044916484390486036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 1117018061242564708) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7584096337) (lf 15973376110) (lf 7584096337) (lf 7584096337)) (node (lf 70926084202601) (lf 936838888621211684) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 98967321215016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930391) (lf 5682263784414951669772) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950943320) (lf 14898937948) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7969714099905612644488) (lf 1144001176099864606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543129) (lf 7822122132363240767512) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313249) (lf 140747018862606) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841345)) (node (node (lf 18144022470681) (lf 1008913531800387648) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806208975238511067168) (lf 1116985074618597416) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 66528037642341) (lf 765696605222682650) (lf 66528037642341) (lf 66528037642341)) (lf 3162395))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 138551552344176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 51133264076821) (lf 6493884492663606050824) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 127554758180906) (lf 2023669) (lf 2023669))) (node (node (lf 99516339658901) (lf 837753102903230488) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 11677859886) (lf 106114751783081) (lf 106114751783081)) (node (lf 8265118743802991411352) (lf 8559982881516640485388) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 9187586568371679461560) (lf 1062958370959097926) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618172539877081226) (lf 1135014319756378152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 67623924883483) (lf 7084261378811794538524) (lf 67623924883483) (lf 67623924883483)) (node (lf 1153045214564909216) (lf 8560009907512451268628) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 70926084087873)) (node (node (lf 106113677910173) (lf 1008916277022687304) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 1117002666804641864) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 8707755000186771390490) (lf 136904835915977) (lf 136904835915977)) (lf 3195179))) (node (node (node (lf 9740205152083657170948) (lf 3391869) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906201765) (lf 109961363914776) (lf 15906201765) (lf 15906201765)) (node (lf 122610110882003) (lf 84671522357256) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007157) (lf 130853695766576) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 12148056213) (lf 126457259802696) (lf 12148056213) (lf 12148056213)) (node (lf 53332690001951) (lf 118756651761676) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 8707908159957497610334) (lf 2072701) (lf 2072701))) (node (node (lf 10537361557) (lf 900818890849321012) (lf 10537361557) (lf 10537361557)) (node (lf 12953493661) (lf 1008892085954936860) (lf 12953493661) (lf 12953493661)) (node (lf 134706081079461) (lf 8707655917696434176020) (lf 134706081079461) (lf 134706081079461)) (lf 3162371)) (node (node (lf 15235113123) (lf 1035944471856726100) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 16577036300) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 792721501521838112) (lf 16040943787) (lf 16040943787)) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 1026943873429831776) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 13960110160) (lf 1925315) (lf 1925315)) (node (lf 131407411994799) (lf 792723700545093668) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 148437156880390) (lf 13087703092) (lf 148437156880390) (lf 148437156880390)) (node (lf 97318524510351) (lf 136349911810076) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769429) (lf 140746616209416) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443416757) (lf 13959397456) (lf 16443416757) (lf 16443416757))) (node (node (lf 119307280507017) (lf 810734803673841694) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564823) (lf 136354743648356) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297)) (lf 141304358887615)) (node (node (lf 105014032031887) (lf 1008908580441292858) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 8412670153098246389800) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 8781713109969049321492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 1144039659006836836) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712328) (lf 1062963873282097232) (lf 1712328) (lf 1712328)) (node (lf 62129856716849) (lf 1071946878650384420) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 116559507521576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043033) (lf 7674512144379207122956) (lf 136903762043033) (lf 136903762043033)) (node (lf 113643749955258445145505848) (lf 17180917852) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822190145161560200) (lf 864783496760524840) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526453) (lf 8264852997332330070040) (lf 12953526453) (lf 12953526453)) (node (lf 106390194929471084095537232) (lf 5903651739295679725588) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70927023743073)) (node (node (lf 53328528793625) (lf 1035935129564659776) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268019740704) (lf 1008901981559586862) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500738601) (lf 8191147086930162090010) (lf 66527500738601) (lf 66527500738601)) (lf 3293467))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 163830319898658) (lf 1135043458626453624) (lf 163830319898658) (lf 163830319898658)) (node (lf 119311307530389) (lf 9445363544462503018504) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007219) (lf 891806190882308138) (lf 2007219) (lf 2007219))) (node (node (lf 7822122132367603810436) (lf 954846693215076376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 483379) (lf 123157382692916) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 720652912367501324) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 9445795924111591833670) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521691) (lf 864786795295408174) (lf 51129505521691) (lf 51129505521691)) (node (lf 12550758555) (lf 9150296715071022415900) (lf 12550758555) (lf 12550758555)) (node (lf 15504023779) (lf 90169885884436) (lf 15504023779) (lf 15504023779)) (lf 141304358969569)) (node (node (lf 123708011454623) (lf 109960491827272) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468220762355195910) (lf 9372081019704308629600) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 136904835899561) (lf 1071941381092245530) (lf 136904835899561) (lf 136904835899561)) (lf 3326251))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450149) (lf 125354526933016) (lf 1450149) (lf 1450149)) (node (lf 118211661586583) (lf 90169080578056) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 972874282710007856) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 117661971955796) (lf 516153) (lf 516153)) (node (lf 1576312652513853470) (lf 129751768203276) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 14020102025499227553884) (lf 9445795942803289505896) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805813389) (lf 1026919680415924276) (lf 10805813389) (lf 10805813389)) (node (lf 1482909) (lf 8486529180390187106332) (lf 1482909) (lf 1482909)) (node (lf 1099008066820260004) (lf 9932865556) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260675)) (node (node (lf 10773132748219717271556) (lf 1117009265149542484) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729796874249) (lf 16577101844) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 10738171936) (lf 1941613) (lf 1941613)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 15369314469) (lf 1008923973604081750) (lf 15369314469) (lf 15369314469)) (node (lf 119310502125705) (lf 1112511164489383968) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554371817700) (lf 140748226822176) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 900812294652502150) (lf 10201686040) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15906250893) (lf 86871887822876) (lf 15906250893) (lf 15906250893)) (node (lf 9076798002144061472918) (lf 7305703361494888349704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 8781650074967428808752) (lf 7852564533) (lf 7852564533))) (node (node (lf 48930482233365) (lf 900827138327379996) (lf 48930482233365) (lf 48930482233365)) (node (lf 319511) (lf 138552693194836) (lf 319511) (lf 319511)) (node (lf 140202833862871) (lf 999876089399181324) (lf 140202833862871) (lf 140202833862871)) (lf 17249050861)) (node (node (lf 18144022454287) (lf 107214464221236) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 1144000075715706908) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 140747421515796) (lf 131407277777123) (lf 131407277777123)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3277149) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 1135030260728823904) (lf 26940786663433) (lf 26940786663433)) (node (lf 761937) (lf 2023516) (lf 761937) (lf 761937)) (node (lf 139654017663150) (lf 11006607396) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95667109314694) (lf 13422911560) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384971431) (lf 98966650126366) (lf 131403384971431) (lf 131403384971431)) (node (lf 103971162662587912732344344) (lf 1044909887320719368) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 974935) (lf 140751448047696) (lf 974935) (lf 974935))) (node (node (lf 119307280490633) (lf 1008893187278503966) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361316282518) (lf 17046683760) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329689) (lf 7969786151448175050766) (lf 70925010329689) (lf 70925010329689)) (lf 9445881521099733975230)) (node (node (lf 7010483411371519295630) (lf 900825487919087680) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 9298167911833444024360) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 6493992588950267789338) (lf 57731273498665) (lf 57731273498665)) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 1117019164512288870) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430150867) (lf 1062968271328608344) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 792726999079977002) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 46732801187861) (lf 16912572540) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 11275206696) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307448473) (lf 5903651734897633214476) (lf 119311307448473) (lf 119311307448473)) (node (lf 141303956185305) (lf 130857453863016) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120407194837147) (lf 963862688562855976) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 9150395792063801491480) (lf 12953526425) (lf 12953526425)) (node (lf 123710025113761) (lf 6051252713483388846100) (lf 123710025113761) (lf 123710025113761)) (lf 70926889590849)) (node (node (lf 53330676293657) (lf 1135012668542779456) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953460897) (lf 9298167925027583557696) (lf 12953460897) (lf 12953460897)) (node (lf 66527500509225) (lf 10335518746) (lf 66527500509225) (lf 66527500509225)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 85772107743256) (lf 129204361715875) (lf 129204361715875)) (node (lf 134154714497172) (lf 6051198663690790535176) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056419) (lf 108863462883376) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 1035911486507892760) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 117660629778496) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 96766418878476) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 8707908156658962727000) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129505521685) (lf 107214061568046) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581243) (lf 756690506821730332) (lf 1581243) (lf 1581243)) (node (lf 1876069) (lf 6494019607249497178132) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 1008894837821505688) (lf 1144024265844047944) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 963880284776317062) (lf 1135043453861691504) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129196200) (lf 8707601881097975398432) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375413)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 117657073221718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035209) (lf 90167940186148) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574767) (lf 8781623044573571514400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 10604339230) (lf 1269899) (lf 1269899)) (node (lf 1941645) (lf 105563585773596) (lf 1941645) (lf 1941645)) (node (lf 66526426882133) (lf 108860778528776) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114389) (lf 13288308806) (lf 16712114389) (lf 16712114389))) (node (node (lf 84628054252196339615170568) (lf 1008913529384468508) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515687) (lf 136353804124246) (lf 1515687) (lf 1515687)) (node (lf 122610245099679) (lf 9445732841830971326476) (lf 122610245099679) (lf 122610245099679)) (lf 70927023726687)) (node (node (lf 52228882915343) (lf 1135014320561684532) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 8265096195010743402526) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 972858889547218964) (lf 128108608413863) (lf 128108608413863)) (lf 3227913))) (node (node (node (lf 7158066364012550996100) (lf 3293535) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1035953271707844708) (lf 57727112224777) (lf 57727112224777)) (node (lf 761869) (lf 16577790056) (lf 761869) (lf 761869)) (node (lf 70926084202605) (lf 130852890460196) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1812111379) (lf 14362435670) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 10604118046) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043093) (lf 8707863076682223829000) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023639) (lf 129756868477016) (lf 2023639) (lf 2023639))) (node (node (lf 119309428072601) (lf 1116979578335592478) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639449) (lf 5829873772398985314328) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313305) (lf 127552879132686) (lf 70925010313305) (lf 70925010313305)) (lf 70927023841401)) (node (node (lf 8191210140627843072142) (lf 963875882702389312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862583841) (lf 9150611973642008690728) (lf 70922862583841) (lf 70922862583841)) (node (lf 66527500755017) (lf 8707601877799440515098) (lf 66527500755017) (lf 66527500755017)) (lf 3375385))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 136348770959472) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 5460866824533992112136) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279994892218925104) (lf 118758665027626) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108257235091) (lf 878287699444989976) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369155863667154984) (lf 105564793733166) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 136904298930329) (lf 7674539165976971395084) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445854497302812360920) (lf 140753461313646) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043492070650799079562) (lf 92368305782824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 1008889886931681304) (lf 16711622809) (lf 16711622809)) (node (lf 141302345441441) (lf 7305631310497920057364) (lf 141302345441441) (lf 141302345441441)) (lf 70926621089889)) (node (node (lf 10625756967207516225560) (lf 954873081494143048) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602264933327044768) (lf 8486529204579442917448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835916005) (lf 140747824168986) (lf 136904835916005) (lf 136904835916005)) (lf 3424553))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906250923) (lf 98966247473176) (lf 15906250923) (lf 15906250923)) (node (lf 48934106488855) (lf 8559955857719852957704) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 122057602613296) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 1116976279800709144) (lf 10671562903) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 138551351017536) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441811996) (lf 8560081960708442816524) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 1153043558988234844) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223397517) (lf 1144021519413788718) (lf 88521223397517) (lf 88521223397517)) (node (lf 2072763) (lf 8265006121918684200988) (lf 2072763) (lf 2072763)) (node (lf 130307766132963) (lf 8781415872393642328084) (lf 130307766132963) (lf 130307766132963)) (lf 1157564759124213952)) (node (node (lf 2885984291) (lf 1008922874092453972) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 12013600776) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 765699903757565984) (lf 15906726059) (lf 15906726059)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1135024763170685014) (lf 11342766243) (lf 11342766243)) (node (lf 1044949476249747592) (lf 16577331248) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1648386740367253550) (lf 93469494558756) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 85771370446980) (lf 11678081070) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026184060971) (lf 123155772080156) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526426882121) (lf 122054918258696) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549813) (lf 130855172161606) (lf 16980549813) (lf 16980549813))) (node (node (lf 119307280507029) (lf 1116999920441557020) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466535) (lf 139653010145376) (lf 1466535) (lf 1466535)) (node (lf 1144037465621479582) (lf 666610816350584846) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304358985951)) (node (node (lf 105014166282383) (lf 900822189384204346) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575611) (lf 9150485872852442087464) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394278) (lf 1071938082557362196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678582280) (lf 1117018065000661092) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62128917192777) (lf 16577839214) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 972867685640241188) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 8781442908838841073806) (lf 102265856147496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709622509721) (lf 5903624713299868942348) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643749955258445950943288) (lf 15570108508) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7969822190145161576596) (lf 878297596123529256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120705081) (lf 8264843990133075312664) (lf 8120705081) (lf 8120705081)) (node (lf 53332287299617) (lf 891790797719519246) (lf 53332287299617) (lf 53332287299617)) (lf 70927023808625)) (node (node (lf 35736342749213) (lf 1026926277485690944) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664705568816) (lf 9298275998224501112872) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 62129454227529) (lf 8781415875692177211418) (lf 62129454227529) (lf 62129454227529)) (lf 3195163))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 139647305891952) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12544308438262711230546) (lf 76974940848136) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056437) (lf 129753781469226) (lf 2056437) (lf 2056437))) (node (node (lf 117108525703317) (lf 864774700667502616) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460905) (lf 109963242962996) (lf 12953460905) (lf 12953460905)) (node (lf 9150562459341049888920) (lf 8781343810401557757964) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302006923448) (lf 1153030364848685126) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1286173) (lf 1144006673658003496) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 7822131141761518780444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1153045214162190496) (lf 8707583860102396117012) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 141304359002361)) (node (node (lf 123705863954589) (lf 1008916280780783688) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1035951067114553440) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8707836064980064206874) (lf 136904835915945) (lf 136904835915945)) (lf 3244331))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400973) (lf 116558433779736) (lf 1400973) (lf 1400973)) (node (lf 119311441748167) (lf 693629115579973640) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 140749300564016) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 1143997877564981272) (lf 14429642899) (lf 14429642899)) (node (lf 16443154581) (lf 136352864600136) (lf 16443154581) (lf 16443154581)) (node (lf 69825498701855) (lf 9395994636) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 9445777922907221852254) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361549) (lf 954862086377865268) (lf 10537361549) (lf 10537361549)) (node (lf 1581213) (lf 9150593952646429409308) (lf 1581213) (lf 1581213)) (node (lf 1099008067021611234) (lf 108861583835156) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3195139)) (node (node (lf 8338730055520019054755) (lf 1035944475614822484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 12013649934) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442795) (lf 108862389141536) (lf 15772442795) (lf 15772442795)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 123154631360608) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 16577593424) (lf 1925339) (lf 1925339)) (node (lf 140203773485231) (lf 8707655926492527198244) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 148437157003279) (lf 12483387450) (lf 148437157003279) (lf 148437157003279)) (node (lf 97318524477583) (lf 138548935098396) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287332377) (lf 891787499184635912) (lf 53332287332377) (lf 53332287332377)) (node (lf 9298276040562678857908) (lf 122059750096976) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88520954912905) (lf 864777999202385950) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 15435956326) (lf 2023615) (lf 2023615)) (node (lf 53332690051161) (lf 87970459942926) (lf 53332690051161) (lf 53332690051161)) (lf 141304358756543)) (node (node (lf 122606218076303) (lf 102263910432826) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 9150539916047970631720) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 87971265249306) (lf 1908841) (lf 1908841)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 1144039662764933220) (lf 128104447402121) (lf 128104447402121)) (node (lf 1835217) (lf 1071971072536854608) (lf 1835217) (lf 1835217)) (node (lf 70926084186217) (lf 1153011673151012900) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 29138736029715) (lf 1138800) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 117659019165736) (lf 1450033) (lf 1450033)) (node (lf 123709622493385) (lf 666609716838957068) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956283625) (lf 127558247841886) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 878307491728326696) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 7822176175558769311768) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 84672327663636) (lf 123710025179345) (lf 123710025179345)) (lf 70927023743041)) (node (node (lf 53330676293663) (lf 105562445316160) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664302850080) (lf 9150593962542034059310) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 57731139051561) (lf 8707655920994969059354) (lf 57731139051561) (lf 57731139051561)) (lf 3178785))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 163831125229611) (lf 1144050654123114616) (lf 163831125229611) (lf 163831125229611)) (node (lf 134704738771093) (lf 5460875831733246869512) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056439) (lf 936842187156095018) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309074) (lf 954870333587488792) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482931) (lf 12080513076) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 8560009903114404757516) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 999917870841036888) (lf 8523833403) (lf 8523833403))) (node (node (lf 15944730714125) (lf 878307492130979886) (lf 15944730714125) (lf 15944730714125)) (node (lf 16845856939) (lf 9297870667660967264284) (lf 16845856939) (lf 16845856939)) (node (lf 15772475619) (lf 738671708923527188) (lf 15772475619) (lf 15772475619)) (lf 141304358969537)) (node (node (lf 123705863938201) (lf 109964249923656) (lf 123705863938201) (lf 123705863938201)) (node (lf 1468229558448218118) (lf 1035953266137808996) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108474212521) (lf 8707908122574102265882) (lf 128108474212521) (lf 128108474212521)) (lf 3178801))) (node (node (node (lf 756688309476966532) (lf 3408255) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879620749) (lf 10201464856) (lf 11879620749) (lf 11879620749)) (node (lf 122609976533143) (lf 738665111853760520) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 8781623053369664536624) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 878297595318222876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466983) (lf 123159530176596) (lf 466983) (lf 466983)) (node (lf 1576329145255452702) (lf 130851279847436) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 14020102025498824900700)) (node (node (lf 10537312397) (lf 1026927929504596020) (lf 10537312397) (lf 10537312397)) (node (lf 2072757) (lf 1026906484464451612) (lf 2072757) (lf 2072757)) (node (lf 1099008067021611172) (lf 122055723565076) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3293443)) (node (node (lf 10773348921001831055364) (lf 1117009268907638868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57730333745161) (lf 936847138716516372) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930661) (lf 122056528871456) (lf 68727060930661) (lf 68727060930661)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 1026938372113596502) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 12013830180) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 8560181050895361425440) (lf 1957999) (lf 1957999))) (node (node (lf 900812294652502148) (lf 13087473688) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1351821) (lf 92369446043676) (lf 1351821) (lf 1351821)) (node (lf 9076798001593970114710) (lf 792708307382304776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 8707908134668730171440) (lf 7852433461) (lf 7852433461))) (node (node (lf 48929945329673) (lf 954848892238331932) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123072213014) (lf 139652204838996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 1044912086343974924) (lf 123710025162911) (lf 123710025162911)) (lf 16980549869)) (node (node (lf 52229017165851) (lf 1116991672963498036) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 9298275991627431346204) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 891794096254402580) (lf 128108608643271) (lf 128108608643271)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 893009) (lf 14899634270) (lf 893009) (lf 893009)) (node (lf 139654017630382) (lf 122056797306916) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95668115988618) (lf 13423370312) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015105904783) (lf 105563719991326) (lf 105015105904783) (lf 105015105904783)) (node (lf 103972048137830297584074776) (lf 1062924286098636808) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2040055) (lf 14496268376) (lf 2040055) (lf 2040055))) (node (node (lf 119309428007061) (lf 1035914785042776094) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (node (lf 53332690018337) (lf 8191147080333092323342) (lf 53332690018337) (lf 53332690018337)) (lf 9445881518900173848766)) (node (node (lf 8191075032088930599054) (lf 900827140743299136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 9371954888128416448552) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642343) (lf 90170288537626) (lf 66528037642343) (lf 66528037642343)) (lf 3195157))) (node (node (node (lf 738671712145571973) (lf 3162479) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128104447385737) (lf 1135033563021803622) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698586323) (lf 135805256138844) (lf 14698586323) (lf 14698586323)) (node (lf 111225898279995991999184976) (lf 8707655929791062081578) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83417800140907063963435012) (lf 16913031292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369129474381430824) (lf 136350717116456) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 136903762026649) (lf 6493947545257412608012) (lf 136903762026649) (lf 136903762026649)) (node (lf 141303956185273) (lf 140753058660456) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407194820755) (lf 1008913530189774888) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 8265006119719660945432) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 6272613642368306118676) (lf 141302345490593) (lf 141302345490593)) (lf 70926889525345)) (node (node (lf 10625756950164884652056) (lf 1135014321366990912) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17248559281) (lf 9371954901322555981888) (lf 17248559281) (lf 17248559281)) (node (lf 108807456308923179341512744) (lf 122056126218266) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 86871619387416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134154915848340) (lf 81372987424776) (lf 134154915848340) (lf 134154915848340)) (node (lf 2056403) (lf 114361021104176) (lf 2056403) (lf 2056403))) (node (node (lf 5838675991) (lf 1035935126880305176) (lf 5838675991) (lf 5838675991)) (node (lf 31339638464533) (lf 123158187999296) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555767837) (lf 7305703363693911605260) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 1044957166320730204) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521677) (lf 1116988374428614702) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953542813) (lf 9150341751067296202780) (lf 12953542813) (lf 12953542813)) (node (lf 59930430971941) (lf 93468420816916) (lf 59930430971941) (lf 59930430971941)) (lf 141303956119745)) (node (node (lf 1008911880453079196) (lf 1144024269602144328) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035937878814244998) (lf 1144050653250650224) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 6494019613846566944800) (lf 16040960235) (lf 16040960235)) (lf 3391797)))) (node (node (node (node (lf 1161947396767268868) (lf 3260743) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3154452519) (lf 117660831318102) (lf 3154452519) (lf 3154452519)) (node (lf 128107668906121) (lf 12013879338) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438291503) (lf 999887084515459104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1400971) (lf 13087522846) (lf 1400971) (lf 1400971)) (node (lf 1062946280492531852) (lf 109961632350236) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 48934106603545) (lf 114358336749576) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712114357) (lf 122059079008326) (lf 16712114357) (lf 16712114357))) (node (node (lf 84628054252200188107210760) (lf 1035935127148740636) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515671) (lf 138552827412566) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 8781695091172493295628) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747966)) (node (node (lf 88521357615247) (lf 1144013270727770164) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 8412580081105698816040) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526599) (lf 8707836061681529323540) (lf 131407143526599) (lf 131407143526599)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 125353654616164) (lf 57727649128457) (lf 57727649128457)) (node (lf 892941) (lf 15839158380) (lf 892941) (lf 892941)) (node (lf 62129856946257) (lf 140748495257636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 131404458745999) (lf 136350046027806) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441764505) (lf 8707908112678497615880) (lf 119311441764505) (lf 119311441764505)) (node (lf 2039929) (lf 130856380121176) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007049) (lf 1116999920575774750) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639541) (lf 6420169582758764707864) (lf 8120639541) (lf 8120639541)) (node (lf 53332555800609) (lf 129751902421006) (lf 53332555800609) (lf 53332555800609)) (lf 70927023841393)) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953509409) (lf 1035920280788975656) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500754985) (lf 6494019610548032061466) (lf 66527500754985) (lf 66527500754985)) (lf 3408153))) (node (node (node (lf 4764852231) (lf 3309935) (lf 4764852231) (lf 4764852231)) (node (lf 6789194545579406164104) (lf 136352529055856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14698569875) (lf 5682227753418909384712) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 11409260586) (lf 1007733) (lf 1007733))) (node (node (lf 117108525670547) (lf 878294296514854936) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702697) (lf 116559910174766) (lf 11879702697) (lf 11879702697)) (node (lf 136903761928345) (lf 693631314603229196) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445854497302812360888) (lf 972886377337913414) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618172539944263818) (lf 107213658914856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1026904285441196056) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 720657310414012436) (lf 141302345375905) (lf 141302345375905)) (lf 70926621089857)) (node (node (lf 10625756967207516209176) (lf 954873085252239432) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630403) (lf 1026930673720262728) (lf 1630403) (lf 1630403)) (node (lf 128108608659657) (lf 891797394789285914) (lf 128108608659657) (lf 128108608659657)) (lf 3457321))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400997) (lf 102264782405656) (lf 1400997) (lf 1400997)) (node (lf 103367511432038939215151126) (lf 8781316786604770230280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 127555160834096) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 10268893319) (lf 10268893319)) (node (lf 12416622741) (lf 139650862661696) (lf 12416622741) (lf 12416622741)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 1071984262045827164) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813403) (lf 864790093830291508) (lf 10805813403) (lf 10805813403)) (node (lf 16980074653) (lf 9150449837458353291292) (lf 16980074653) (lf 16980074653)) (node (lf 134706081112293) (lf 96766955749396) (lf 134706081112293) (lf 134706081112293)) (lf 1157564758855778496)) (node (node (lf 2886000675) (lf 1008922877850550356) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 16577003528) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943843) (lf 8707628902695739670560) (lf 16040943843) (lf 16040943843)) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 1144031962425442390) (lf 11745435815) (lf 11745435815)) (node (lf 1044953874296258696) (lf 13289021510) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503584177088541540398) (lf 765702102780821540) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 125354795368476) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106505241) (lf 127552476479496) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443547861) (lf 140750776959046) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929289) (lf 1135014318951071772) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 126459138850916) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 8559955861018387841038) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358985919)) (node (node (lf 122606352326799) (lf 954865384912748602) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575599) (lf 7896161319033439420456) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 8560289130689348747284) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260685))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678565896) (lf 1135032459752079460) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15034097864) (lf 17181335680) (lf 15034097864) (lf 15034097864)) (node (lf 62129856913457) (lf 8707836070477622345764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651726) (lf 105564391079976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136903762043081) (lf 6493920523659648335884) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955258445950812216) (lf 15838576732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822186296669536392) (lf 810740301231980584) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120639529) (lf 702645112269930520) (lf 8120639529) (lf 8120639529)) (node (lf 70925010280481) (lf 8560181040999756775438) (lf 70925010280481) (lf 70925010280481)) (lf 70927023808609)) (node (node (lf 53328528793629) (lf 1026927930309902400) (lf 53328528793629) (lf 53328528793629)) (node (lf 11806492703664705568800) (lf 9372062974519473537064) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129454227497) (lf 96767358402586) (lf 62129454227497) (lf 62129454227497)) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 139651063988336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 102762974726248130400632852) (lf 630578720796672008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007267) (lf 130853293113386) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 878307490654584856) (lf 117108525670533) (lf 117108525670533)) (node (lf 105564995961000) (lf 116560312827956) (lf 105564995961000) (lf 105564995961000)) (node (lf 9150593986187843141784) (lf 6051252709085342334988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056315) (lf 8707863110767084290118) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236565) (lf 1144021519011135528) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909034) (lf 8264852999531353325596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 8781370836397368541204) (lf 1859683) (lf 1859683)) (lf 141304359002337)) (node (node (lf 106113677910169) (lf 1026930675532202056) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630687899719) (lf 9298276029010826690656) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608430249) (lf 999883785980575770) (lf 128108608430249) (lf 128108608430249)) (lf 3260715))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (node (lf 1941675) (lf 117657945423896) (lf 1941675) (lf 1941675)) (node (lf 122610110881991) (lf 87970057289736) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131109) (lf 891809489417191472) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546503) (lf 711654512359882780) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 138551887888456) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418591) (lf 122055186694156) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727329366109) (lf 8781713150650979549278) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521223348365) (lf 963869285632622644) (lf 88521223348365) (lf 88521223348365)) (node (lf 2072769) (lf 9298167905236374257692) (lf 2072769) (lf 2072769)) (node (lf 1062977070778040484) (lf 114359142055956) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3219847)) (node (node (lf 1351717) (lf 116557561593940) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 16577052686) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 114359947362336) (lf 16846250155) (lf 16846250155)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 123158389456992) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 14496981080) (lf 1794187) (lf 1794187)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997190170861574) (lf 13087752250) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105015240155279) (lf 139648446742556) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426865689) (lf 8560181037701221892104) (lf 66526426865689) (lf 66526426865689)) (node (lf 991351) (lf 127557308317776) (lf 991351) (lf 991351))) (node (node (lf 101715631349909) (lf 900806796221415454) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 136354877866086) (lf 1368215) (lf 1368215)) (node (lf 53332690051153) (lf 93468018163726) (lf 53332690051153) (lf 53332690051153)) (lf 140203773386943)) (node (node (lf 122608365592731) (lf 107214866874426) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 8265105207707556298792) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243941) (lf 720660608948895770) (lf 62129454243941) (lf 62129454243941)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 126453166243942) (lf 97318121808009) (lf 97318121808009)) (node (lf 15034097864) (lf 118759269040216) (lf 15034097864) (lf 15034097864)) (node (lf 62129722695729) (lf 9445795905419894161444) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004497941) (lf 1597552) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 123156577386536) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930389) (lf 8191020978444014092300) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956283577) (lf 129757271130206) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 32437673631771) (lf 900812293779554344) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 7895963151853741735960) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490649) (lf 693635712649740308) (lf 141302345490649) (lf 141302345490649)) (lf 70927023611969)) (node (node (lf 35736342732825) (lf 107215269527616) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575585) (lf 9298167915131978907694) (lf 12953575585) (lf 12953575585)) (node (lf 66528037642313) (lf 108861986488346) (lf 66528037642313) (lf 66528037642313)) (lf 3211553))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 11745452195) (lf 1144050657881211000) (lf 11745452195) (lf 11745452195)) (node (lf 134154915848402) (lf 639585920051429384) (lf 134154915848402) (lf 134154915848402)) (node (lf 2023651) (lf 1062942977796309034) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 963853892469833752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532083) (lf 116560715481146) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 90169349013516) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 1044953867785830488) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237069845) (lf 954858787842981934) (lf 51129237069845) (lf 51129237069845)) (node (lf 16845856923) (lf 7822176177757792567324) (lf 16845856923) (lf 16845856923)) (node (lf 15504007331) (lf 8560027921910960783380) (lf 15504007331) (lf 15504007331)) (lf 141304358772929)) (node (node (lf 123708011454621) (lf 1117002668079775816) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520135) (lf 9150621013826612281444) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835670185) (lf 9445777885523826507802) (lf 136904835670185) (lf 136904835670185)) (lf 3211569))) (node (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906250917) (lf 136349643374616) (lf 15906250917) (lf 15906250917)) (node (lf 9076798002144061571270) (lf 8560027915313891016712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 1044931877553274928) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 878300893853155356) (lf 1253401) (lf 1253401)) (node (lf 466967) (lf 125358553464916) (lf 466967) (lf 466967)) (node (lf 123710025195735) (lf 140746884644876) (lf 123710025195735) (lf 123710025195735)) (lf 17249050875)) (node (node (lf 720662262378037388) (lf 1035926879670681652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16980025501) (lf 9150611967044938924060) (lf 16980025501) (lf 16980025501)) (node (lf 1892455) (lf 127553281785876) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 11342749859) (lf 1135023663659057236) (lf 11342749859) (lf 11342749859)) (node (lf 119311039013063) (lf 12013797408) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726117) (lf 127554087092256) (lf 15906726117) (lf 15906726117)) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 1035945571368353878) (lf 15369412773) (lf 15369412773)) (node (lf 128107668971721) (lf 16577232932) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826572574823) (lf 972865486616985632) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 10470121500) (lf 1155211) (lf 1155211)) (node (lf 1941669) (lf 95667980976156) (lf 1941669) (lf 1941669)) (node (lf 1777753) (lf 8191147077034557440008) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 114362497499206) (lf 16980582645) (lf 16980582645))) (node (node (lf 48930482233353) (lf 954870333855924252) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515699) (lf 125358687682646) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 1071933684510851084) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606975724)) (node (node (lf 18144022421519) (lf 1116999922052169780) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 9372062967922403770396) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 8707754996888236507156) (lf 131407277777095) (lf 131407277777095)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1144037459983581280) (lf 26940786647049) (lf 26940786647049)) (node (lf 663565) (lf 16577708126) (lf 663565) (lf 663565)) (node (lf 1144045712696983726) (lf 127554355527716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 14228217940) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458746027) (lf 116558836432926) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709622509781) (lf 1071931485487595528) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089207) (lf 122060286967896) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 86870747643934) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 139654620758136) (lf 4362543157) (lf 4362543157)) (node (lf 53332689952801) (lf 9530212366) (lf 53332689952801) (lf 53332689952801)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104918) (lf 954868683447631936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 8486529186987256873000) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 7305649328194964455450) (lf 62129454243913) (lf 62129454243913)) (lf 3227925))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 1144040758518464614) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295916691) (lf 1153049059969204328) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991999184944) (lf 108863060230186) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 83418980732527781374738436) (lf 17046790270) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369155862660497448) (lf 138549740404776) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 136904298930377) (lf 84671790792716) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956054201) (lf 130857722298476) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073901723) (lf 1026927928699289640) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 864774698855563288) (lf 12416524441) (lf 12416524441)) (node (lf 141302345441489) (lf 6493974571253223391252) (lf 141302345441489) (lf 141302345441489)) (lf 70926889525313)) (node (node (lf 87046201075363972919820312) (lf 1144019867797536832) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17248559265) (lf 1116998268758130752) (lf 17248559265) (lf 17248559265)) (node (lf 108807751488355205487591464) (lf 127553684439066) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309861))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450155) (lf 92369177608216) (lf 1450155) (lf 1450155)) (node (lf 1761367) (lf 666607517815701512) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 118759067680816) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 83572212760600) (lf 5838725143) (lf 5838725143)) (node (lf 11363716797751741530148) (lf 12885819456) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057693) (lf 792710506405560332) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 1062971565098647644) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 51129237020685) (lf 51129237020685)) (node (lf 1532085) (lf 7822203199355556839452) (lf 1532085) (lf 1532085)) (node (lf 13134604257418583777378) (lf 765693306687799316) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 1157564759124410560)) (node (node (lf 1008911880453079192) (lf 963886877818667092) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1035945575395639430) (lf 1144052852273938544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726115) (lf 93469226123296) (lf 15906726115) (lf 15906726115)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 1117010364661170262) (lf 6912548903) (lf 6912548903)) (node (lf 1044953874766045382) (lf 16577282090) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1648386740367253606) (lf 1044923081460252704) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1155085) (lf 11275427880) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 118756383326216) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 127556637229126) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954929301) (lf 107212853608476) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023609) (lf 136354475212896) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479638) (lf 9445777877827245113356) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 115457138711704186634616894)) (node (node (lf 122606352326811) (lf 1144021519816441908) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 8412616109902717845544) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 8781623037976501747732) (lf 131407143297191) (lf 131407143297191)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 89464347790445215167578120) (lf 125357412712548) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1712209) (lf 16577822828) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 891802892347424804) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 15033524320) (lf 10403094675) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 95668786282536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709622509769) (lf 78074720927756) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926621024345) (lf 140751984918616) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6789122479188201341064) (lf 1134993976845107230) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 7084252369413516525592) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313297) (lf 130851414065166) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841377)) (node (node (lf 1318945) (lf 1008911878976176192) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 9150620980841263448104) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273269289) (lf 93468823470106) (lf 57731273269289) (lf 57731273269289)) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034123428) (lf 138547794247792) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8043744303020015894674) (lf 5903588682303826657288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 122057199960106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86321931657349) (lf 810731505138958360) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 123156980039726) (lf 12953460911) (lf 12953460911)) (node (lf 9150593986187843240136) (lf 8191048000041778364428) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 9445854497302812229816) (lf 999907975236386886) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618171440365453450) (lf 1116999921246863400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 1134990677303492632) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976446263456) (lf 8191075026037589147668) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 70926620958785)) (node (node (lf 88521357631641) (lf 963880280748900424) (lf 88521357631641) (lf 88521357631641)) (node (lf 1728707) (lf 9150611991234194735176) (lf 1728707) (lf 1728707)) (node (lf 128108608659625) (lf 8560181047596826542106) (lf 128108608659625) (lf 128108608659625)) (lf 3162411))) (node (node (node (lf 9740205152083657170950) (lf 3375485) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11476967565) (lf 105563317338136) (lf 11476967565) (lf 11476967565)) (node (lf 103367511405016791359471638) (lf 6493947543058389352456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 129754184122416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 1134990678310223896) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 116561655005256) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 114358605185036) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 1071986461069115484) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86322065875085) (lf 878307492533633076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581237) (lf 9371810766343270563868) (lf 1581237) (lf 1581237)) (node (lf 130307766132901) (lf 792714904452071444) (lf 130307766132901) (lf 130307766132901)) (lf 1157563659344150720)) (node (node (lf 11208532131) (lf 1026937272601968724) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 12013633548) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846282987) (lf 96767761055776) (lf 16846282987) (lf 16846282987)) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 11342766215) (lf 1026943869671735392) (lf 11342766215) (lf 11342766215)) (node (lf 1794243) (lf 16577511494) (lf 1794243) (lf 1794243)) (node (lf 1648386740300070958) (lf 96768029491236) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 148436083138566) (lf 12080734260) (lf 148436083138566) (lf 148436083138566)) (node (lf 61026049810447) (lf 10469900316) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526426882073) (lf 129751499767816) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 118761215164496) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307817394327) (lf 756691608145297438) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564839) (lf 15301738596) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 6493947546356924235790) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358887647)) (node (node (lf 87421577519247) (lf 963872584167505978) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266164902) (lf 8707863083279293595668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 1135032463510175844) (lf 97318121824393) (lf 97318121824393)) (node (lf 15034097864) (lf 17181892736) (lf 15034097864) (lf 15034097864)) (node (lf 70926084202545) (lf 1044925280483508260) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7748434236364146507923) (lf 15436177510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 109962437656616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441666201) (lf 81373255860236) (lf 119311441666201) (lf 119311441666201)) (node (lf 113643491687329514818043960) (lf 15972810844) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822190145161576584) (lf 878300894658461736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 7822131139562495524888) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 972855591012335630) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 35736342749209) (lf 1035933476740448320) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664705503264) (lf 9372080988917983051816) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 66527500738633) (lf 792718202986954778) (lf 66527500738633) (lf 66527500738633)) (lf 3277083))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1135043454868357240) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623764) (lf 8559919828922833928200) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007251) (lf 140748897910826) (lf 2007251) (lf 2007251))) (node (node (lf 6641530511650192507012) (lf 900803497686532120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 117659824472116) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 87970325725196) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 8707908146763358076998) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143888236557) (lf 878304193596047406) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 711654510547943452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 6493992585651732906004) (lf 6913040483) (lf 6913040483)) (lf 141304359002305)) (node (node (lf 123705863954585) (lf 1035937874786959432) (lf 123705863954585) (lf 123705863954585)) (node (lf 1468229559387750471) (lf 9372063005305799114848) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 136904835899593) (lf 1044919782925369370) (lf 136904835899593) (lf 136904835899593)) (lf 3309867))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906201741) (lf 123155503644696) (lf 15906201741) (lf 15906201741)) (node (lf 119311441649815) (lf 720650713344245768) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 8781587024572645507120) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429708439) (lf 878288799225069596) (lf 14429708439) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 139651399532616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576329145255452758) (lf 127552744914956) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 14020102025499227619436) (lf 9445795937305731367006) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10805813397) (lf 1008905281906409524) (lf 10805813397) (lf 10805813397)) (node (lf 16980123805) (lf 9371954881531346681884) (lf 16980123805) (lf 16980123805)) (node (lf 1099005867797004452) (lf 118757188632596) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3227907)) (node (node (lf 55528894308389) (lf 116561319690324) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852041) (lf 12013699092) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234498218) (lf 118757993938976) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1117015862219309152) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 16577658968) (lf 1925259) (lf 1925259)) (node (lf 139654017663206) (lf 114360215797796) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 96217938911367) (lf 12886040640) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 92369580261406) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769369) (lf 8707754990291166740488) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040503) (lf 129756331606096) (lf 1040503) (lf 1040503))) (node (node (lf 119307817394325) (lf 954849991749959710) (lf 119307817394325) (lf 119307817394325)) (node (lf 2023591) (lf 16643981424) (lf 2023591) (lf 2023591)) (node (lf 70925010329693) (lf 765690008152915982) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106334)) (node (node (lf 122606218043535) (lf 1116994971498381370) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9150548923247225389096) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 8560009910810986151962) (lf 66527500755045) (lf 66527500755045)) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289445) (lf 126456924340326) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728595) (lf 135804182298712) (lf 1728595) (lf 1728595)) (node (lf 70926084186161) (lf 96768432144426) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46731190542357) (lf 16644137080) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 125355600674856) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709622493337) (lf 8559955859918876213260) (lf 123709622493337) (lf 123709622493337)) (node (lf 136905641238745) (lf 140752387571806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1270031589472165906) (lf 954855489308098600) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 16711622837) (lf 8264898033328603856920) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179297) (lf 8559982885914686996500) (lf 123710025179297) (lf 123710025179297)) (lf 70926889590897)) (node (node (lf 53328528777241) (lf 1116998270033264704) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526433) (lf 9371954891426951331886) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642281) (lf 114359544709146) (lf 66528037642281) (lf 66528037642281)) (lf 3277089))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 1144052853146370172) (lf 12550791339) (lf 12550791339)) (node (lf 118761551708308) (lf 5682263782215928414216) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023635) (lf 1071950177185267754) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 1008889888743620632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 12483166266) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 6494019602851450667020) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 1062968266563747928) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 963865987097739310) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911211163) (lf 8412471988117571960860) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442787) (lf 8707601874500905631764) (lf 15772442787) (lf 15772442787)) (lf 141304224751841)) (node (node (lf 123708011454617) (lf 1135017066589290568) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044231) (lf 1117018059967430756) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425608) (lf 90170691190816) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244337))) (node (node (node (lf 900812293645844612) (lf 3473791) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450125) (lf 138548666662936) (lf 1450125) (lf 1450125)) (node (lf 9076798002144061571222) (lf 765686709618032648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 1062946276331192368) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143619768329) (lf 864776899690758172) (lf 18143619768329) (lf 18143619768329)) (node (lf 417815) (lf 14227996756) (lf 417815) (lf 417815)) (node (lf 140202833862875) (lf 891789698207891468) (lf 140202833862875) (lf 140202833862875)) (lf 16980599021)) (node (node (lf 1302559) (lf 1035935128759353396) (lf 1302559) (lf 1302559)) (node (lf 2072733) (lf 1035913683719208988) (lf 2072733) (lf 2072733)) (node (lf 61029942616135) (lf 129752305074196) (lf 61029942616135) (lf 61029942616135)) (lf 3416479)) (node (node (lf 12148088997) (lf 1135023667417153620) (lf 12148088997) (lf 12148088997)) (node (lf 128107132035271) (lf 16577200160) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484331) (lf 129753110380576) (lf 16980484331) (lf 16980484331)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p25732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x257e2dd8c7c924324840fb88e1146a275406084e3124b019463349219242238447788d709c616ec71b49218182356c63184e300ca277a471c687111e284c4718a030e8a282a471c689140a07dc34589e700421a34008820b003e005c26584c701ba237404089cf0182019463142b9868a0ae425584bd11a326ac501875114150ae646883450572279c4d384b113d61d444fa48d1867e0d144b68975096225dc2bdc75113010ae600f8011067e0d2c06e8345111e005c24386850572275c060857b096a02047a98be88af70b5c192830d0612022c04489ab05d21f943bf87ad021206bc0db81a312410ae61a2830b0612223c1b8808d0112234447189ab124a15ec106895f05721874505873b1429238e1b8888f13ae030400f8011067e0d2c06e8345002e12d404088e31346019463585c11375238e0088017069612d404084b106e2223c46889d701821a1400f833f01ba0c94186830b06121a9404580890046121c50386630b2a210c0d68f5b13a2316c49148d191a2007c008833f069603741868309011602244c981ad11c5281e25889d701821a141928487140e3d6c7afca270e76286a7adc2d7038604243d7c7af05d21e043f54a0786120c1c046808b06c2004400b834b096a0204258833f0d821a94447837100421c84391861d08e219bc2ac820b056a1d444cd8961041a15ea4ebc34b068a234c46e84b1132f237c3a888e691a3007c008833f069603741a28309060e0234045820f1eb615ec468892586120c1c046808b132e0d8437486e3142a1cc450948e3802e00444718a07124a030425a808113ae316e0328c5a9327007c008833f0696037400b899311c6281c06084b50102275c7a8c06518c9264e00f8011067e0d2c06e834506120c1c046808b041e3d6c2bd8f5111a312c44c988d11eba1b8c1b049938182264a7a8c30d06120c1c20e808d011602244cb83610dd2143c28b853f0345264e1a58309060e02340458017002212d425880811ea227444c9873d06c21ba44f14f5b86960d1400b80111356234c25a80c10102268c7a8c0650b5e31aa2bdc68505ae0d2c3608345064a0e1418287ef0f0a1f8c17482e7018207d40fb88dd11c212c47ae86010af5317e34386cc86e30dc4447485590ae2152625cc5f0e451afe0b28d3886e322ec1b888bf0d7e312a634c7510e72271a625c89f0e76231a35fc6bf0996231c39c88ae8d7f31a444188c70e721cb445788c3097a131c451806506ee229c441801f0022221c06c8c4b017e14fc0ec8c5b11150dc61b886bf117622bc3a28375118531a600b80111ea1317e20e808b0112008c01080170022144407481d503450dc67ad801700223d4435f88bf18be007c00884bd098e0dc406c88831ea6229c625888686e3022c043801f00220dc406e817c98bf14fc0ec81dd117e007c00884bd098e036444188a3114e222c4438065017e316e045808918b631a40c58c5e9eb7132c45f4a57881a04a404042b591be285c4bb89d103ee0ad235fc8bb1eea3d7c45d8f5b14ae1afc44f87471ee2230a52bc3a30d4e22ec4df874714ae1b74390861d0bc21a3c7b84f5f91760b547ba8f5b917e132c7af84c7113e228c1618f5b19013dd644f8751115d3dce7b987510e8a270a7b9c9af0e8e288a7b8c6dd05021c1a50fc9bf0ea2287a625c0bf18953dbe69c816519613db66308cb302b232ea630c15f02ae3532625c08b010e317c630815718953dae20384389ed31d2450d4f678f021eba7b2c50d03593d8e16e86a70dd219ba7b0c3110cdd0bde16d82f69ebf005c0088f549ebb237c477874911a53d6e03288829eb339bc3798e689eaf1b641aac2d906a93d56206807e9ea701944514f51881a02027a7c73d13753d3643c881698f31b7439042b580ca31e2159c2b3062e0ad23d4c84b0f513c6635580ef088611fa5f2c3051e321ff25cfc6a5173d2f8e354821d0aba164a2bac6530cca118209cc5750caa15ea098c139061a04c25e3cbc717c61cc45f24f4b8d2a15ca7a4c75d07321c8a0bac1751e8f021c01f8092908711d41f1477d8efa210a1f2c3cd07c93d161a486d288cb296c50f873d137d117e22f865708c93d0e329866508b9095610c859684a30944185825481d303ac0748511083a00aa5cfc34b0da12e6e7a18b9f174212245cd4f439e862e742458b969e87123c24c8b949e8302240514f3f843e15642c94f3d8d121b2a792c0890142028c03f807d01ee0e841a38f068fa30fd479247758eea1f4412c48239096208a79dc1831e73013404b47d78efa1f5a79bc5e508411f1e41687c69e6b135c3374f3390660962798c86d0fa13cbe02480989e5b0134795c29501313ca604c883390661f42793c4db08413c96025806a9e470a4c12c4f218d0e1b3a78fc24900fd3c761a183ca900f21ac40347c38f8621b43c44f1b860a1f8c78cc8790fdd3c5e11e807e9e2b04040e24f13809a0262784c3a50dba3c22788c86b0f313c3e08a83229e1b21ac3d84f0b8f6620ce436879a8f8b216c3e24831906620c2236c44108d93c2635385070eaa1c8a067c0c9019e00aa783c6a904320c8a782c6a70c3a3c0e10f8598975f3c0c5f085b5175d3c0e2ce85a3176116862ce85a117a13c0610c85929dff16742ab85689dfb0c9c1d94efb8aae1602100c1fd040200aa358c69d0d612d0e19383311685) (q (ReplayFast.packedGroup 6 0x62c69c47ef860a1adc3f7891f90f221723d5c3350d3a1eaa477c8c30e86227a3e6c8570f99235e46b810c91c3022c04488df8a0e069246cc08d01160b74374836091af230c39f88ba90b322bc086874111860dd442c48d1938e1d3c51348cf90022186431886090b315ec0864471874a11c428847af9ece219a3d6c7350e6e26ba3d5c2330d6e193e3e6885710c915ee3a585558e9e26ea0d4c8e310bd06960d2831903510ad615a816706e3057466143518116021c1b88350896b206c1d883ab8f06200a1a8c08b010e0d421b8cf6d1edd0d467b68d3c856b022c0438cd91a9a056c6ce42259bae34140ab8e0e821b22fc1b8810d056a223c11281ad12ee1a941a886cd068a15ec4b643518d0e26243a28980844b06b42338023002e004426584c701020f8c467897100ca25744be834f044a25e21a7c6a50d12263418586cc844b16ec64a41ad8d4a1a3419f86cc821b1a9444783710042007c00b801105c6043436686890d16082c0d684cb098e037404088d9044a23844c989d4844b07dc1a8822511ad06b601082e300220dc4352810d0d9a1a24105868b0d0e223c1a781ad13fa1d144fa41ad86e2223c15a86a5021a1b3433886890d0e1a2c01082e30022082c1a781ad0ca60eac51a874514590eae23386a5090e07dc1a883ab099a277c39789e30732312a1d5c1f706520b8c00f801101ba0eac477874511cd0eae16b86a301ca03041758d5b0fc6147c3c284b4869f0044171801f13d6285c0fb835113a2133406e88df044b03046ac41ad80220ca417182d70d46007c24381ad069e27ac50b81f705ce1f943bf87ad06a2274426680dd1eba03940608d5d0212042c1d58224869f06b419484870e92248451a81f7069e3d7426689df06a316ec713434f85ae039406081c305d60ae64f38108835b269c4d789b3138607dc2718e22821b223c19482e3056a1a8c23386a506e210740458089003e0044243830706120c341a286c106960ae426384c101ba04340d689a7135e234c34280c101ca0d444c88555138e0d3c36e872309da144423681a3102e06bc3c287ab02110d3e4d38685135e023404589c309c6364469e8d67069e08922aac6a308ce107438484ef071e143c1128d9486a3023404583610dc61ba44e1872f138d06b62338023003e1074227801105c603741868309060e1a8c4cb80e50f5e27ac220868501820d4433181ad13321b8c7b18a230e62289a0d6c68506520b5c351808b01120e1411282e91a2a34fc3f18785102e11b4276818b035a248a1a8c32905ae023404583610cde26642aa8385044a0ba46b48d3f0fc60d443c288590c9d1ebe194875113ea039448f44b5902e11b2086c2b508ce008c15c84c1098e0d2c1a2888f06521a941b88017090e257c1f389d7132e0c2c184830706520b5c351808d011603943d789eb096a2344490873d021a28043d586dd0f0a0d843f78995070a0c123d7c0e505ae1a1406087af021527be3f282e893af1a8c4d389af11a6110434280c101ca042c3d587ad0f0a1dfc40b881308da147c22a495f85721304263834b0d820d14447832905c60b5c15a837100420044243895f0416275c4d388d313661a1406080e503ee042c17589e791c61eb24ebc01f00220b8c06e899701ca275c4f58a1b142e03042da81f71ab9275e19482d703861d4408689f5145a1eb434280c103ee1dfc3f282ea92bf15642b986011ee6293c7b489ba924b0c2c18487210cc6164a48fc68501823d6a15cc34b068a0ad423386a5111e0dc40118017002202041f182b9097a247c492806512ba019400b802307c60c2c4af498d8ab216524afc95f0b8232524afc2e30042004451e85950ab2082c51681f712bd25762d783d5193924964d189d10ea2276248fc99711a50ae615a8467002e00441a58081068a223c17186a506e2007c06e84d10572220a48cc7ff11c721cc3f242b98046119c00b83e306160c2419482d70d46121c07282b91396269c03284b511a204343d587850fde0c141c58385071228044ca891f0a0e2376374872291a30c34184808b011206bc0db81a3123d12d6107820d13e225742cb861d13ea1cec50042b981823d44451422586520b5c11582251e360baa15ac6a5111e0dc400f801700220ad4366834b067e0ae425e84b1098e03744f3897511ba273c040899285730dc435282b50d9a0d1415c84b511a10ae61b886a5056a1b3415c834b068a223c00b80110102238c25588d08f97218c3e548e38d4a1b3419f834b003e004406e88e312ee27ac46f899313a1238e35286cd0696134419f8345061a0c24045808911c624944b688cf0e7a038c4c68f6512312496008801f0d4a1b3419f834b01ba0d1449289a711a6268c4c9c0c11ea12496008801f0d4a1b3419f834b01ba0c34184808b01121d4439e89d701c6249448f8f65140120f643c883c924b038c06089251ea2278a492c6dd0e46143449348e3803e004406e808b01123d7407188e31242030449289c3125e1cf40d6850d14bd24963a484e3124a268a490c9fd0e92269a471c9890e9225b215ac88f06e2005c00886890d0e1a2c34682b512e625d44bc8989096a12c425c808112e225dc46780650b76138c65142b580421a34008868904161a2c343888f06e2007c00b88e3096a12c425c808101ba0ad449088d991b227bc4e581f700ca) (ReplayFast.packedGroup 6 0x2fc22b42e9856a0bf4086801f0022121c17489bf0d3a1ccc4e386a70dba3c2448d837d0caa19c434886930d1e269c4b689b3065a16c435b885d0f0a205c229872307620c5c2ca83d308ca26ac25988d301ba03046be446581ce1104237445389da140c3d689aa86fb3c2448d881913221b7435382e9137e114c18483470e46234c29f837d12c216f442c84bb1345114e40c89910dba1a9c17489bf08ca268c2de845306fb1a740458087090e14fc23988ff02fa0df405c896d065a1fb2253c1a905fd11ce0458087027a367c66881651bad119625d84c911a6119429f885912c1119636e86a708a711cc39142e98d4a18aa15ac2fd021a121c3a684650d4e1b7440c82e90c56267c1c284530976132425789f911d6283c19880e50d46110415a872307620c5c1d283a3125625940db84a7058219542ca83d3096a11ba15ac08b010e14fc42c82b4894f1a9c36e8723061211ce18b86dd0f01114e35382e90c561b74229821908e614fc3918309074a24ac25387818e0e0a1c7b8824e894f277404580890d1e28c42d98dc71a56062c75d447388a6277440c899f0dba1a9c011801f002e0044470892b0f02210c1f1872312fa129c2598473062216344fc88eb0cde06dc349898501ba030449047818116263451885b306fe24440d9813d1b3d114e1d8853f0a06141c229462b8692317a229c01707ca022c04489dd1482283c49585a707aa38146e781831a690ba636e895f05d10ad615a88f285d30ba426384bb0baa18ac1d8c6dd0d4e107c40d42e9883e107404680890046008400f801708e2174c17488430b0e25f2174c819133e0e1416c86dd0fde195432b86710d221a4c782898512ca0b0417486a70a061c8c18c848485d30c9c4fc808b010e121c507844105d21f943f5877f0f021ffc40a83b108a6115c0d78163017223ce0be891085d30c9c17480c306fe24423f7ca31090e1fbc25f84a711d6283c19880e506f60dfc4c289110d0606f405e82b985720bfa3f7c6dd0d4e1074011801f0c561c8c2bd83a3089e259425982c113f2007c008870706f60a041bf80dd130a35b406189108c57007c008853f06f60dfc06f82b5122115ee36e86a70e4625f418885830cdd11c636e85df0d0e12f4258844f0af5119639d874d05fa043420f8017090e296c35283490d0e1b342ee85d3099612f4258893d0b36278c1f2861f148e23cc5008a1514721a842ab868108820f54072846f1d26205c3158785106a159a17ec3750fde04341ba846506921a9434386cd0ba6008c20f8021127a1584046808908e218841d1821505f924f635285d90d9924e62038434926b1a9462f491d881210da48bc4750a212366204825291af0e5c1e548d1823e035a238c6dd0e423d8436e841d12fa11c4390481b8e4625f42aac3a30c4111962328a1b0aaa292a232ca1f08ca1d2c4d744658e9a1d3c50d435186a211923f7c7ef1ebe26ba3f7cc691e9e294a2bdc6a706921b342e985d90ac219bc18883130e42188417ec2cd055d043608687ef0af60bf23f7c37511ad1ebe34e867708da1adc48f881685fb0bf445747ad81ce11b21a8c7ad11a10ad615a835085fb1ebc086808b010e1fbc0ed82fd02f920661cf88d885fb022c0ed808905fa069425984c9097e121c05c80d10246206433b867912e5206648e869d0116206c49f893d128624d448b844101ce239c3bf881910be11b423786b707ea31c40c28c7491cf0b5c4f7481b923a225c34e82d705d21f943bf885f12b21ada17ec1db0966132425f869d0116021c243817d01720344089891d05fa24fc4e589730b861fb616b86790d6e06a417442fd923a1a7433b87ed1036239c2e186b710ba1e1440b82fd05fe25d240dc7ed0cee247434e87e30fca1e143bf881710be0bf435b85c3139d1fb633b891d128624d417e82d710360ba43c1c7830fd9247619a832d1269239e49e8971066a0bfe16b82e885fb13b434e808b011211b417e82ff01ce239c48e85070346278c1cb898091cf19dc34e808b0112222c0d183971272170c35b885f0efe1f9417488969147239c44f47ef8fde1ebc25984c9097e228c086497d8d4e1b7438f48a3890e22ac451888e92a706cc44f48a3914625f44534939922e24e4283873712a5260639b89a292fb0cd422086770d3a170c35b885f0efe204c22b497790e6204a3f7c7af110e0ad401184c90966005c1f180870a9204a43f7897712fa056c679497d8116370a4bbc08b010e05740b38cc919960fbc45147ef8116021c3f78c5502ba31323f7c16702b631ca15ac0b90116021c15a808b010e25f23d7c7ef12ee231a085c7af021525de08689770e56230a4bbc37512ed25f60b0815502c633324bcc2d701820ba24acc5bf0b86276205fc0bf018225624bbc89f0fde04344aec737118d216600f801101b20df406e47ef821a216446b84870fde14fc28388e706ea2574171c8d305c62586045808702fa23fc0d882b506a10b8e171894b86f625b2171c01f00220b8c1bf80d691cf1d3445d47ef8dba1a9c7a4872307060e7c1d283a312ba252c3f788d30e9a239a4a5c9390e9a252a3f7c0e3066e1fbc4afc68f0c021c1a4acc8ff06fa25b23f7c69d12be1d342df899112b226cc16c820d0fdd257e34e899b12c228b416c820d0b721fbe33a87ee92bb246c3a689269243022c0448d111a9e))) (q (q (ReplayFast.packedGroup 6 0x1e2e3c5806c924b03ac43b47a5845a041c037478b8f1201c643687a480df01c4000806e85970b2c3c5885b0fbd1e9e42d87a68f631ec443587ba924701447a0492180a200e403f47c18ff61f0248fc0270841246e0f8826492331c5c31148ff87a219ba3e7c5f108411b4e03686d30f9d23ce2a6843a91df046c03e48eb8a8210ea473c3af03911efe42587be91c31f3c43587da91a7021c46948dd8112234e02880a0918f02bc26d814a91571aac353850e914f0c4c33585928d8f1a9c36389248f6f212c3db48a38dfa1c0433748938aca3882441c6c709a92206361876e90f70b8416f802a8fc320b43f0487984960484040487780fe01f41a38132903706440c98322902f106c288481381e611fa3fac6a7073e2372391c6a70e451fae36b869f0e5a182c3864799812e1dfe034870f8f321b4e43587868d0b047c0f444d391de22fa20fc6a5098e1e021a8c06b05d3216c3c542b58d4a1b4a068c011002e0d0c1a0807a817f1a1405f84d306ee230a05fc4d3118603440d780bf096a107c15a86230efd0ad644f8351090e02fc0d780d1102e0ba415a8e730116022420e81a50a1e03dc0d1839d070613b42cd86c3118e226c45f869f0db60ccc38786b90f5b247c43b477f811606bc04480d1034a107405f82e90a1e0d4423a80f703460c5c3558597035e034405f84b5118e224c45b860d1ce10d4605f81af01a2205c17482b5035e022c044841d034a143c07b81a3073a0e0c2768817115e227c463889b0382070c34f86db110e220c387813311020eac3d642b58e520d4415a87ec85d3134c461877f01a2022c0d78089034a141425a8817017e107c3f582e91ce61d7c31188bf110622ac449849710350ba639482e90fdb1a94790477f811606bc04480d1034a134c461877f0fd714f415a8e728eff02fc46380d1035e022c04480eb03460e7444d86db0d3e134c461838306360694276881702661dfc3878877102621e444387fd0f591dfe394885905d112d6045808d01121dfa068c0bf01a21fb444f8e7309a610743fa87eb0a2e231c39b86ab096a22fc46184b310b11fd6498892f0e6e0ad449586a510b212d23f6c0d11ce602fc20e85130fd6248c48d873d1261034605f841d0fda227c25a872909a606bc04580871116114c461838902fa1d7c05c80d301a222fc4538897066619dc3fa40e992320bfa05fc8d309a603a445188bb11861d5443d80bf1ce5228e0d780e911c2134c45187550a821fac49748a389a6230c73986a7056a216445188be91a703a40d788e1096a227a43dc1af0aa521661a58f2090370234044881a8fdb144c3f6481b9c82348c14b8e7a90070ffc21a40e981d2227a269c4d306e61a123f6c1af011602240d287ec8d0b204c44344d38d0a02240d788af0de21074045889f0e9203a426981c3038239cc3b481a5102e220c443850f01d612e440181328d0b1a14045881b030636dc043808b0856331240dc0891a411a16342888a9027022c0438813198a05946db435785b204f41ab478585b20d5a342c685035e107c045808d011223840d285050f0a14f446388ab113e0e5c3b281a3117622fc18e80eb055e220c4498623092e182c73d4785835e1a143c2889e902f022c0448815861a0c240d14785811602243c24685835e205473987310d0a238446346858d0a222a40ac7290d0a06bc0458089111623840d284ed0a7a231c34f86d7102a0e2c387888310ee0cc443c87fd0765205646386d70d3e022c0d78089034a13b404380eb03460c241c1839d0266226c401870f05b2221c43d88730fee0d5c409c15702b2339a401c08b011203ac0d18383034a13b446387ad0d3e1b5c38787fd0fdf21e443b4685874e06bc045808702fe0e243f78729096a114c0be80b901a2034c44b88a7064e1a143fac2ff12320eca3f7ce730e8e22ea3f6c88b0fd7022c04487eb1b72060c69247eb811602240c281891a2d1f9e0c5813e8fcb0c641e547ad8116022407580d10346225c1cb8efd113d1e161cb83cb061a068a3c0c5dd1e891dfe1d082af063a068a315c80b10b61e722bdc097000e04fa2b5c8e1111514fe401880510e903a60d7808b0046008400880170112134c0d2850d074a068c07488af0386220a269c88b037622ba25ac88b036e220a239c12300f911c643187e688df21e43fa4465842a0abc184824e88af0e841574453910e254c44543b182be34ea1bec18b1b350bf67598dc702be33da174c89f12ba22fa171c2190b290ad645d8375017d04363488462817f0ad417e810d083e008c00b82e9017e246c78489c70e6626fc2ee85d30962268c1f189b70c3e26ac1ea86071d2502fe17482b505fa043420f841d011a02240118021003e005c0bf80bf137e17742e984b10bb2268c1f189b7135611c41ea89c70a2e13d474640bf85d2166c15a82fd021a121c34e8733138e02fc25f88d3066e0b8c29f83b10b9e26cc33a837b06fe1adc4b688ff10be02f43bf88e685c712fc17140bf8b36121c4d380bf1356039c1be84ed0f5e0cb44a5443f8ad619ba1bec9a7017e26ac2208023003e107422786770d5a1a742cd808b010e121c1d8857b0baa1a4c269896d065a1adc42f877f1026115c05c80c311fe076c0be40bf8cee1b74353869d0b36121c259850311a61c8c4be83b1066e0c642c386b7090a217c21f877f1026) (ReplayFast.packedGroup 6 0x21b2794c6dd0eaa1c1a793c6790d6d3c9602e8f40919f1b5c38643318cfa0cc44bc44b380ae0f8c259807c8933126434e410981c612740608108876b233c1da4f218dba1c8a2e2c5c50efa203a78cc3a50e4d3c3e40b850f074a1c824ccc5e50c051f363e687e8873b0e744cc47c99dfe20943e44f038d66233c1d94a53805e294a780c4db1dfb05bc4cc412b85d2256208bc12b022e0c8a77dc6a50bc139ee20d86028ee707ac3b94e4183d607ea71bc2c70136381678887da9b9f062404d4db98b160c8a6dbc4db03552d0e2f88b429b3f179431148c78336231a511c5f1144525960568322927b259416680eb127925b6091896c93870fcc4e1419f833e02826cac7a3176d330e0838cc29ad3234c1d089229abb0a5404d484b80ae0f9442583e28017002c12c4d4f865a1aca4b8c2971e251ba60558970873f1ba41cf8720873b0e740a74d3f852e34ee79489b69a7320dc37b4be597ca0eca69ac0610b260f82692c1890a42317a691c04b005e0fd44d789f114a5345e0c1809b0c22345641687a09a2300bc0248a530f0e3c445f44a158f662852492c92500f9334662a809a9987012463047b590161ed24b2c051109a216c090893c847703dc241412d8476259208cc12d02320c8a426c0a1109a3d02155c2ab055a0c8a4cdc05113350a9615082a4993b067c0d08322909b0e844264c7d807a014478b4c7988961202639c0af029d270e4ac804b08d2270a635c309034d25c60c2813e833306644b847b1830604fc3d881c48f6f060c3db813e98d304940898322976711445d94c67852e26dc419809a98c70f3479b4c618312149462fcbb718b7071462ac7bf0f3d31360308322989704c45314be98306025a5dbc189012d2ece08180c6974717945a1c08b1e4d15860f8856094bf041c52dc04900d1294e0808068949f085415847d7852202623bdc03901251dde3eb877a817707ac0fc80bb0eed292e3d387b4948f1a3419f86ce948311a45184a3d8316026a51cc0d70d3203620cac19511b928d6051881b11b928c62bf83d68bcf17a42f3866e945b0f6c147857d0c41289e23483d8936f07ac4db4a238552099250fc9bb0e1e019a50dc0b1089d03861ed862b1e25036e070801301b520fe26e866e8ad320fc4128568942f056c4eb4a15904e13e24f5c291140e1e6c3c88f3113d602423dcc7b90fae0962284c4490a1211fa509c6c30a961dba507c76f0eda1b743934a0b873e1ba4393443f8ada10fa503c2911e25281614b8f2e9407017414c8f409403028402c832293fb049c78749f989f227d6414880c93e3201c3c349ef80ae01f24f5c00504b1278e38b850e93bf02ac0ae813e93bb0c8c4ecc0f101ea00aa3dbc7b70f3e025a4ebc0ab027d2756799809c93a31a542bc49cf83d609624e5c58707c1271e23a83e093871e1c40383d884b70a44794825a937f003c05049bb80923caa4dbc29704b126ce3fb87fe935f15fc1ed49ab87b6269e30889a3905a203a4cdc03d1335267e2be87090c1d266e11e807a933302bc0a54997853e3d024cac049012d264e087811d064521e602e80a684b70a4412d487383161f9c003809690e30a54309486d8b0e0f92435c2590012027242dc237048e0c8a42bc05d0141212e0288f248f5f122c3d748458a8e24e2363c6c90d8d201601d88788d6b056c63046a38d423bea2c0c6a10b010d4e16c835288db1a8c236469d8d3a1ad235cc69d0d711ace34e86b28d6f1a7435b470d8d3e1c322d0c59f0b410b9e16b82e685d70b5c17547fb870a3bf23fcc8050ff11f663fd87d88f471fec3d1477390da1dca41cc857107120de4398870904b21cc41b47f790e61fda410c84b10411dde42d8776903f216c40f480b90b6202a3b8c86b0ee11fc643588448ef321ac41243058fe20c12006c77900191dce3b9800c8ef71dec00647778eee00323b8c771001926460b5809290b31a9442c47818d4a1e023f5c3910fd50b8e35482e29027112c40945cb8d4e31e21a7c5cb069d2636354898c93131a9c7a449858d4a3cf24c0c6a91e7d09563548254829b022c0a64149811605220a7c08b029d0546045815087cf0f341f343e1879a0f82053c089014d1c7e353871e92fb0ccc5a1436185ba0d82393c6a70e4d1c86353872084cb0234132414b8116052a227c3cf089d1b4635286d08d9b1a9436646cb8d4a1b2a392c6a70e4902de17080b68d9f1a9436745958d5216524bac6a91e05166635485988b231aa42c8491b8d523c022c9c6a90b25165e354859687c70f341f1456187a215820f9c2df03e5029604480a4814302240504093810e024a23ec6ab08f91216355848488ff1aac23f44838d56120a453c08d1235198633088a6895b12b478c4849909220a64258828909b0a6c191482d905a21324b9c70b0c25014e029805506450216017810500d1020e041800f0109135620384d492b3012c4ac40a38112016c15580a292e3065c191496d881a01f24b2c24b06451fce18288050fe51ece43687b2923717cc48d494b8112136c0cd894a92c308b4037495f8f121e46436879092bb080c1284959820e0fcc03448c78116231a4a9c34103d1252e0a580190141250e3738722927f2ecc5d18735176d0a961528322927b014401d807a9263041c034486395da2b9439a8ae889031aac240484190c62102497c22d0fa1)) (q (ReplayFast.packedGroup 6 0x21ea35fc05100ba105235ac6b50d7e05840b38d9c8d7f1ad435f8d3c833f01640cf4f73879a104c4524f078d521aac02e83e6895712ac221c44308b9354614e8193014d091e12380829097383c0b38d50848f3c9414e8857201201441248247109601dc1f283e30cc203dc783484b848e0924792829d0536215c1e6900900a2022443d884b20660f9c3548be31ee5410617082dd029d40fe0cd80a0a07b090403d503b815e05c402182f101bd40e626f883ea06f02bc0a850358ca6198c2bb4a0190362802819c6ab01ee0c8a818c7031e413bee3548efa8ee31dc43c34f7380a2022442d80771ee53fe620584389f3b03ac099447981e611e23dbc1590f6d1ec60ac87b09e070b0c781410986560422438c62f10e13c7e2058f1e83530cb40d4477f8e7e3fe222ac53b08a90fde1fb877e9e7f00ec79f44998cee1262278c48909e108462ce82109efb00ec7ce4f27865a3c9a2f9c75f1ef915862f9856090271aac409502f964e2bb43a18b28a05b015c2008f16a0570ffc21c502981d606aa7eec54308753ee620084389ebb0e5415b496d8c5e184228fc51f1eb9246e01d896c88f303bc23b84791f71210e1e688428aab155430f47a98ab2173c48d400d8f5200320c7c18f09b63f72813c0070f7a01c406350258a4a11a427c48ef807623ba78bc03d1e2d408e46e892307420ac2810c129081d407e2bf8bdaa03b040c0e24f958072015c20084b31f2901be4af806ea03701245db48ff879e23fa80cc3fd08711ba60aa86e8a02f1a2c365499f945a1e1a28ac475138e267c28a50158a0e1c8a809c7090c3d404611380490062403c0354fa9831214847d4500f8f0e3c443eb500d83ae01f2805c3f5135d4026028899698bf062462f4ff5895e120a0d4cff50352353a4dfc9bf0125401e0578148a00b186c21050038cf61b64800c5fb0ded1a8e34182fe89e313c42364211842218243514fff8a9210ea7fec46f1ead3fee23787e29e070cbc2df86790e9a3c0a1cdc39b055d3fe633985bf0d653fde33f82fe9feb19e417347618ec20d143f64c4d8cf231327f9c6870d951c961d187249fe30e041cd83609fdf1d1c1dd4fed82b233427f5c3a31e413fa62158ea490db0ffc4364fe78d1a0cfc3684f5f82ae060c47a48af916222bc01540f5874201f403f80f51ebe048410a83229fcb01fc07a812c88e700ec2394fe39e5a013431589ae9fc310246b4484988123eaa30ac615109213da7d4cfa909f13f7e3d1882e9fbb05b40a54fdb868e0c8a702c09b1c0a0b227ecc1eb1e453f5e7ea8cf89e6705c47994fd588563ad27e9c16f1e8d3f4608383fb00dd3f3e4dd82951f9b38141634fcb8832189a7e4c04101253d861e68f609e2b058c78a49a78afe0a4c4d34fbb9f763ad27e3c543086d275e0aa89d69f8b151c21b477583d61dd23eec1f300551dd616387750fb93f0e0f586110fb209627dbcfb701313f0602689ae9f7f01443bd81cf014d3ef609180829f77108c74f4fb99472117406c4fb78f4220b43094fb580362f8c1f2460f901e20b430749a7934e0f6a7d9c6110fb31f644274fb188023ebe02b83e49f5b15642c84fab8a9210da7d4c82f0f46025a7d3c42b19f13e965db85290e1606247d1c79f105213ea7d0c04b07ea1f444f889ae846f014412382371036029a7cfc4231d6933460c18cd10391231e0b888c69f3b02b408880dc9f37074c42b47f385b20e343f9491f8116137c1ae891e945b01347888807145a02627adc051124a23726cacf5b009a36544084f9987e6012c23489f907b135a629d84368967102401c84b31ea104fe0ac813e91a7014449188d31ad23d7a288c8071e2201347a9809708ce14427cbc3fd086d0f6e02583da9f2b01f41f180ef10ed113e334865508c502d605a844e9f27150421a446d81ce11b2626c32d0d39017e02f8c4c88ab0ff423a84ce8883110422a4f719ee23a7a7c8c3cd08413e3e02e83e29f1b03bc2404f8b8096289a7c4c82510bd247e48f814e9f0f2a64547848b15210bae0d482ea9f0b00941054f83820629ca7c0ca63151203045474f7f8d221c1a7bec4cb10b13dee28383a50e493c362138c1887ef0fdc1f98e868eff3a241f78e96854f01243bf809885470a8c153832290e73c347888872947b39ac0c58d208b8728f42e1879b00063de63c880909eef10946774f75884e3a7a7b9c0f100553dbe7b784251ee3109c67c4f6f9d3e2e3e2168cee87f3013404e43ed87da32341fa8e8687db0fb41fc8c8a8b7716ec5c74d4f8cf2353a7b6c78310e93da643088529ecf11bc4374f0b8d521a9c30f4c83809a01246414bd1809201aa5c9c05f07c92e4602180d68413082409c49658aca30123f3c2c91c0a3c4a2e1ca3d1e161f9a2e0c04301b6036416d89648b77170c2dd85c10b662eaa2ddc5c3176216ec5ef45c38b7a170c2db8ba8971f2e3c5c88bcd0b722f425c8c5b50b7e2f3a5c7cb91172616c45c74f6583362372288c17f0a213d8602e88428f9f02343e74d17852a345a07ac0f501d601f27afc07d00fe249410a81189ebb1c2c27d4f5b88d23d4e02683d89ea3100421b4f4f8e162dda7a4c18d01413d160c688dc9e7f048417680d69e7b012c1ec4f33815e0d640a7414d89b60532370c02b10f6086c19146df8dbe1b84210439187221c32156c2ad03260292797c40500ae) (ReplayFast.packedGroup 6 0x308a093c115009e09ec2168bf0822b013c4cd8425022a04a481e812704fa3054616804f133610940ca8129022a40f47bb81271a7a309460e829908d218b45064127809e266c08a8051024e213214cc04f047a00f460c8ff905311096027827b084a013c2e387b8884b10942e3804f0f6a09ec66b47b58b8e1ed4027827b0f7309f467c47b58b8e013c42387b90f6a40b413d8cec908f013c491827b17de24f23dcc5c7009e31f41f487b910b6248c46e827b051e05fc67b8cb719e237cc2bf862919ea18447b28847198e24363d989d690b7013c0288f170f691ee6027803d00a23c7c3dac27b19dd171e216804f05bf09f47ea429984fa0b7a027d009009e0a6461945338efa171a14cc04f0532306c2998bf1050610946174533809e0a642138c1a8533013c7838c1712460a646078ff9051e301c615857f1f86273c31887d3186e202c21d88eb0a8e309c2998c1e853710a4763404fa012013c14d827f19f50a6e0279009039f10ac75b404f80a24024044804f039e30541e6887b00722fbc7868fb11ff219820e7c08900a219ac189900907a616640e7803b10f6248c14d803b180a19ac32c82db1e1a3c7c61485770afe25fc51582cd03ee25220e7c1cf1e1a0a6e13f8bee839f3014189866b20120f4c2cc8659062a0144491823717de0a0c01c81cf185a15e478f82cd087630a403d908d217508de2158c20823310947cf404fa16201440278d51023200e411b8fbf00f50466028804f1aa2091c49188dd1e8a0a3c14c829b02fe06444fe885b0106100408c8e1d1ae633b46de8e4703d61ee450b411980a2013c6a8824712460a6c46e819110b604640ca89fd0106100411d90091ee2165c0bf8299051e3d143da8cf719e233d42bf846916111ed62158eb30afe24347118fc30f6a3592486c6310876153475c47b59c96393c6d785330f6a285a3d3c4271699091e5c784270c65013e13f8247009e0a0467c404f809e07ee2158e22809f07ec0278439080211ae2158e8a809f07ec027829d881210e2027c04f018b10ac6fc404f83f6248c14d90091ee20f4c2cb90b311ba05fc14e8299051e091c044881f009e067c7b2885b0afe3f5421d85010d6a05f44868b6116fe10842fe85b516f1013e40f82bb08720fa47f4857f1406273c7e187d30faa3cc431887a710161efc4238a31135e14cc30b846b000e013c6bd81610189280e6f98e4e903f10ac759469f99de18ce2118cf285cb0fc46f941c780f60c2c7ce40c58d3e040c06280c705ae0b9424481c707162f92299c3f1148107ee0fd8cdd084e387a0fdd0b31ee201445c7901f14063c942138cb719ee335c67090b70c6607ac3e98fb30f8a207c2be83e507ce0fa4201846719e214cc08184a50b3e16b40fd501f971e3dc4028901f19ee33b4319857f1e823ece1478fb3216d407e2138b8e9be711a481289f514612e3e6778b4d88563a62123c247059a248a123c247084a2e3a123cf712012248c46e829b053a04645a68401048d04662048118969b3dc485a85f9027242fc85e900912460a6c2cb90b90aca18a45ed901f169a15fc0818df2a17f10b467850bd91ba3e741a58f71124642d4804829b0b2e17e409c90b9217715943148ba917b616b45ef50b9885a33da80fcd7d1ae6159480f50b5885a33727dfc9fd05363efa7b8c27f1ee13dde07784829ee33dc47fc90b51eed42de1478299139e338285ac42d1ee33fe41408f70a16742cc65b803719b942ce01a80331ab142c6491893d91ba0a7449e50af8afe18a43084237859a08da0e7c03900a21dec49188dd059a073c03d5077831a41da1ebc46907ad42b607581a6848f091c7c78fb101d6164c334847f0a0a10da0a8c15106d2052a855cb6b16ea1cc45bb50a98caa17da853c3430265429634a845d0cd215da851c04914a542866db814ea13f0de406e436586ca054284ec05708020f8a84dc31d061604ca08cc119010542663818880a12f0d640a848ef80ae100447750959f221052849c53b122d424620283e2a11f197c22e508d8696132c099508b8732188a7dec40d1f793c5e2048f1691030f14440508986420c3c099508782fe3ce2842c4091f79420e1158e40a103101c6b4507f8a8e10ea83ec1070f3141ee075812ea0f31c2443187370e7a2c3a810c07b204201fa83bc16d03c13cf64038f3ca0eb138421050738876152420a49cb8b0e272c5c9861f0aaa11fc33287228d0b1524342479980921e62838c4071f55017e02f8842a0df153421e506d881610f2824c2f1209103d607a88dca07b0144093803d032a0f347838d3d207941ae1d781cca0d314a41d781ca96f716e45bd5067843e165a3d6c7ad0e19417e82f8990a0cb04140ae80c6a0c702c422e50618c3a178282fc00f1e910bbe17780daa07b02241e68f2510ae064c40d86e1043e204c1f34127807a049c81e505d8b1e0f9a82dc20b004a037a639c16f18e515a62ab85690b01189e35386a9055217c4313505986320c7415846398c7222f216fc2db05be196433585730415415e01d8111015a036282ac317034d414e1548f40a0a305c40a74db981d60c8a402c405100a36e41f247698a1a1da2827c3af0a520722826c0b302a1412e057816f01b141260578171172140de26d9036a08f0a4c308504582e6069a821c16f200d367630887f10fb534f60448051007a)))) (q (q (ReplayFast.packedGroup 6 0x15da5c2c3cf08c5240e4818b850e8a2e02659c4db10b532c62058138992b1cac5644c458d2e15e25f0c6210e412f7e1cc872297bb0e643ad83ca935f2f3466b89af196d0dc635a8371199a32ec0aa8cd897b7331c679815d196d2e962158ce887db0fb45d2437197b60dc46594bdb82c605646584bcf82ba33125e6cbcd1af205846fc4bcd82ca059c6a4483f8d523bec5d38c4486bb216c1ae883e97972e9c6154225844a371c0ac815f19b5139e273902692071d0454d438f871e1be2480ccf31b86055c6fc452b8a56146c685438d885633d21abc38d06ad182e480890300550e463058390975f2a6c54e872b1531139e0a984e71ea52ea605082ae96eb018482e4b7196e22dd43a2872d16ed2dd65c2874b16e92e9664a8e8f07de3a7258ec5ad16352bc62d48b1c834742840d145b38ac62ebc5d445a78e562e922d0c5a10b66169c5ed85bd17b9169e2d585a717bd16ce5e78bcb0b4a2f322d0c5a115e216cc2db8be0a14342840a44baf8b7216c44a64ba9929e29342da8a32974f2e9c5d78bdf17522f72847c05b1e81139e27484e715f5423623488aca0cb016c05050279ea62a4c2718a8e9ea72a6c58184e5162118b67a98e710c5a39927a9c6410c5e3a8210bc42d19e5084e10b8212942b00bc228906490e71b0c2f148178316146c50a4593830621cc2c9461b8836145c40b861b0746150439049e3831231848138db6930b3d4c7cf84670836278a070c04d01c11b2e36589850d0e180a6aec1891ab93f6e02880a300fa01fc5f280ed1fb5084e109802aa10715642bb507d8cea16c435950758dca1c7a839c2451f7941ae10a82b69e6f022479b448390ae028402c8482a0a319e46a78d399a72217a81ec03100cd31e681e8e1918f231ea81ed03d1cfa089c651503d845208ac64250378aca3aca816c5471f2d224e4498ea8a03b40746fe4edb8b6a402a5d6c6690cc613825d5c031210514a629885350a523b6a2afc02903e619a4331855f20e91956334865508b92e362d4859d17192ea62d48baa974f2e9c8168ba90b3e2eb2816c5b90b5a2f6a37dc6fb0d652e9e2df85a50b622e9a80fcf690d6540766ff85651bbd21fe2e982e28abb181c2ae43df8c0a25d207cc81300560f7c07c84828abb1c34324885510fd087610e855d03e540363048ec2a01707dc71349a78c6a269a804c6230c3e087c2ca4f67805a270a50ac4691429245e26d8916942b28544ef4981831236da223c447088a053a3c2c84110a51bee7b486488a7f1d1c1d9853f20051be636c86f71ece1e12326c5b903ee1f321ddc6f90c9a1bea1dbc61d13010be61dd82f9076d129e33c84a71a9d296e0808a5a8a6714cc4074fcd844e31e61168e26978f1c245e34bc38e6e2f0a1cec0af07392e3e1c78b8e89571a2c255477f866a1dfa079c0f318f130065018c009873280c61c48d38072234a7e1c6e508413efe29d843a8efb1df43c74f8b87e63e2a7d9c3f11fc53e860808d908807100c2394f9f809a1c5c070c6230c3e0a3c2be80e0855b028c1568a009f231abc580480580ae20127b8c5491f2d3d861fe8f6086bf06741af90369ecb00043eb4f478062089c03548e18c6a238278bc61f0aaa250a4afc4091f8924c64af89308f8701b43e1908288c319a432a84609e1b00b483e490d921a1e6a783c40b20dd206e16d833b1035309646e8051201918ee31d8ec11d92190c737463b984a39b431d8e72984b18fc31e8ec493473f044d190ae947b28f46da4be784be0e02118c32904612f266798451196d2f1e5e48bc717ce30925e4c7330e761cb45e44be78e9a1cdc3a18be697871cac39a8bc28cdb0c54336847e9c0b33b40268cae9be73f3404c4db78a4a4072692c1631a4936460c487989acb0fcc0258f8b13e327c40424a27877e07a22adc619043e156a1aec4df06b927d651389f5204905ae0b5877a85930a541644d5189b6022c7c84d3d8c5e3812682c857086e14147c74cbf805a024263ec21d0aba16524fcc46913f23d4a617c4cb148d1f363a181a884630b9c3e68230984f19448474b838cda196422e4b7197062e0439a8b7081db03ac07680a0984b1cac5754c1ba0f22c4a5f2cf4107420282425cbe51096336a5f2cbe51a0a05846c84be582c6059465f4b8f8db60d525bfc4ff08412de66bf84511d552d86298906a8897112c07980b6969b1a2c3674b45a0e610e2557cac3156a0b045574b2f94063062584c05d07c9290632c866d05b60b8406b80df023e1172470cf23052623841634a31897611720dcc227180906d641989ce836306d40dc81b116d506d65a281b5165d285e188831505ba0b840a48db72081280e2118c2081d30c9c07487fa93fb0c1c18a84c9026d1f760bd8f468b1701741e680891f1e0f94409858b0fb9164e3dd81c486bb02bc1ae9050818f03dc23f400b8016031a2adc55b0b25275e34b866e935f058c679460f8afe24f4318870b0c1d04ae09587d293370a2c75a493d8096402a314c0310c51216e05790508c5308ac7d045c5885237e21edc57f0c520fd411585650b8a0f6a426c42d085233ca423c4291d311ee62148ea48f6b10a46bc45c78852388a212c4291c990a662288a72824f10a464841158cae11fa027c127022a013c804827d1d8d049e08a804f201209ec2168cfa822b04540938c2f022a0a0c094cbf10856) (q (ReplayFast.packedGroup 6 0x4434887511186921b32887cc730c0228ca886c3a703561ab43a68c730c0228ba885c6a722131b7447f50b5864e42d2881c29321d5438e871895aa2030f34738857f1cc543a634485769ff7133403d45ad8b5a253249ac96312ce1cfc4b446cd883224d436686890c05305e6158c171e1630ca60bc3cd182e1aa42bf8631147d14de6988a55149a1cdc4de452f8a5e3a6429b8df898e731cc5288a4d0e8626f27c6c01d059e3d0279ec93111793b2e7658c909d473a8c5108a250e7e287277ec915121e1cfc4894ecb879a3a641f78e8a9d473a8c528874b14b13a8e3a287411499274e4e989e10e8a276a1fbc3f71916323c1f58c8c93cb27944f0872d13b5395e6988a550e6e2932698cd310e761d3452e4e419c821cec3a38a609c8329543988a509c0701944744d3193921ccc4e04c9980ca23c2639cc73138a1cfc4e04c738e9a1d1c52c4c37835624c6460873f11891f1e3e3873f0e8e244c0ee89c08f8f245452c81dd0e9a27123ccc42b1c99127e17188b8891f121c1e783cd1182127c24788851f1a22b23cbc6951151158e20b9100835734c40d58cfd0ac6024421680351d920a1c7164563835633f43cc8ec518e639cc61b8c3508321e5c3e38931050e09d437f8e2d1cae00d41148e410ac6180a498c63b11791e660d58cfd21d21e6469881ab19fa3cf470183cd1d2a2294205840719323abc016804b126232fa3ccc3e908721e626c1c01d1e8134c60d58cfd1e7a380c0b28eb8999710fc3014c738502332a153c02d054d296e2d285a9129d265e2df8948932b08642cc48db9172181c46447999d46109c0d58cfc81a7034c25f845e84b728bc4a385bf146506ae7fd8ea303560a7475787dd1b06440c75c41ab802a024c0b98ffb1d4606ac698801d01423d0464c8c371e7a380c1e68e95186a1f746c1810104b622147628a271a462244765822d132e39ca12dc01d17ca028405c8101110a03b40989081034d06ae1e68e951932096c1f483f307ea3abc7628f3d1c0606ac6c18101079a3a540258ffb1d463ae46928d691d7d0d3600a809283573cf404a8417002a009c1a6816f073a3bf463987990356044c1b380d68f333fec8408ea2869b025479e8e031ff63a8c6e5818302f63ae40ac88f72102069212dcc991e7a380c1e68e9500961e646c1827f1ce6096c6e58f3b0f3a0ba47a382851c59096e13f8e73079a3a5402584171dfa31cc0bf834d132a1e741748f471c5a09bc12d8e568f33326479e8e03079a3a547fd8ea3082e02e40178a5b02021e1c3cc81891d7e144475c853b1d5e04c422f845111b5441e00a8373012544162cd840f1149440e22f909188a222a27fdc4231d713dce1e683ed87da3dca7abc22d0e1d3cf687b801519fa34060bc8092999710b4764410b9eae3fec86940e581ca0cdc24b810b0d391f9618687e49973015c848481d999632e40ae8d008947128c79e881ca203009c0a843f9852e0fe2831c0db20c6035a87fc23d010543f62b78cf6a1f710ac75850f98856324287bc42b1d7143d675c842b19f92f6e5ed83b197ae0ec46bc50f38b2243c6867898d0c3d43be2158c52a1db10ac65b50eb9ce234be8638d2e899f1a9426750e9884e3a8a673c3170b2a1552513c347144d2f3e5eb8bcf19cd439e196907ca1cb0e9c1618aaea1c725a43a189669f5b17347d650e18d2a1116222845c8a2f0d0c1ca8db9064603bc28b50df872e0e5405250dd8ce61d0434e432b872a0b441e542b9865602f433f82b8a1b70b445b950d98eca1ada3f4c2e70fd23bfa86bc74705860eca3c2c3870765192630482110f0a192286ac01f0022035a869c32b1fed4346354821f0645433e30f821f0c4531f663e859507a200aa866c5e50c3d40de75a90371c45391614b8e44a197248c10a9022a19310a473450c785220a5472a4a27842a36e208bca01022e289a3bac2910ee9336e35586a907c127c64f8893c97b318dc66d4bd782b6059c6e14a13878e1c0c5094bc597ae2f643a18bc4a18b0c3418481aa85ff030c17f509fa13e0362253c32d094d430e34b80de8dff1bfc38288fea183089c018870e8a170c5c1848252818f142c06350bf872e06aa7dec5e50d953c6e1248fbc942b02ac50a4b8789b6052a5bbc2271e350d5e36c835696e70d0410a824c96df135c2104b6d97ca0ac25b5cb7316da2dbc39a8b6a96e72ddc5c3873d16e52dde39b874f16ed42f631a822d1f9d42ee5f281a687cb01842c783e48e1f01245e8870f1e553c6e3178fce933f17c4516406b8096267c0354389950a2a5c1618a8a85af0b5c1c48f1b2169279e3a98f2092f307547ce4109866619dc0db810913ce25e21dac74f076942e61a286cca16f0d143b290b2a0b70e644a1449985e2010c82d43b5866607041da849893bb0e844ee4db9874236e285ac67f05cd3d4e345834b098a1b3a35bc34b1ea519d6346833f05ed128633a84a10d6d1fa641c87e8a1671a2c25e86cea16302ac3d8505da0ba10a4610505d982230b41418237846e2fba813c3e908712a0e0ab8183150528162158c3c90a320dc4284833936e20cc502496592ca30a27a9c4cb0d9d342e0bc877a97771cac3978bba99b70a546f94cd9958a2b042cf8abe836b0a440da8a06999b14341d280f70e461994242452f8a5e14c46fa4cc5961e2c443958b12963b2c7458f4cbb8816) (ReplayFast.packedGroup 6 0x31cc2eb846d0102320425087471c06276a250cc9913c111b60d5815b074e31cc35b84350a5e28743a38a248727043416188bc865710641e88603050e43a20adc5a914060dec0868221050206ac0ad8393065611b437f8c11075e2ff2236cc13075e2ffa195c221002a0074195807a872706e437f8c1317da089c603432b87261c1411083cf0606046c22e832b0dfe3fe459743939842308c37f432b983e42445fc4303802a007452b42ff8856338a0dccc1103722faa0adc029002a15bc105410d850206ac0ad83930a6e0c0c08686a505fe0cac25e84c1086a2cbc37f432b89421a94236832b128217742e989f7139a27cc3a883d513da12c44f444a18d4a0b6c37f432b8d4a1b2419582150dfe0a1c5978ff9049911b61e68c150dfd0cae3528015004e24dc23689450be6233406e80c1065511b63a8894c86572fdc37f42ff8a6e043435287ed060e1bfa086c3030a6e0e4c0ad85a90bf206ac1e883cf079a12841958f05074617842ef8f2106f613b408683330e9e1d3450e8f090a0624a450680e70f5e27dc3488a30821b13b41e78a33149a290c4c387510aae0c9c3418a210ace3c242818835107624b45088f4d0f061a8c05c846d05fe04344fd42ff8172030417f88ed122601e40ed813088db121c25d846d13f50cae181832b1cae06aa250c303065606ac72b853702b60c0c1c9828103560f3c35383a30dba3c8421f8c11165e0ebc7ee8bfc866f0cdc2504303865624ec29b815b03560f344de83031a6227242ee83490ba61ce44d287ed219a26e44d8860709623a4c1ea89ac86070cac29b893b06f625bc30089b50d0626f41c9815b0b5217e40d583d1079a1a9c78283a30dba26e42e58f210aae18142b38835104a20f442f858105f60c0c30689c106921a1c3f688ff21022cba306c4ed079e1d2c79389b1090e140c4d687af13521a4422e45378656056c0d5853712ae31ca29bc32b0d9a06aa1c9c32b03560e4c49d853712a21d1c4a6453783560a041958393127614dc35289330d0e253439d82c112aa304488445379276253c3a6894c872709d4195815b03560e4c4ad853712ae438a29bc1ab0a6e25ac35384190dfe0c442e589630c421d342e989668a6f1cec4b143938656056c14081ab08320e4c30685370d4a1bfc3118c11181a0a4c618460d85020074353860d0dfe029c6088c0d05222fca306c4190d4e23dc37f86210626183459748f7874a172a1c9c32b02b60a040d5801d11ee255c47d80a713aa0e4c52c874f0e6e28947bd8a60872706ac1c987430e623dec52e49d5835627144e0872b0e8227247bd89b092af10642ec860291f743ac47d90c7052e38fa47dcd1d0526348246cce691c9a0a4469347758c6e3f3a306c3d1079a16642ea8d9f1e1210d2195c15b11220dd414081ab050e09d43068775180a385c709832b11ee38ac31b829312c51dd6306802702b622441ba8363082e0dcc0a78275050e0a041e687751822398c71f8db503d60cac47b8e7111b2360c69048d9809a0a5c4ea8957027a23ea195c341072a085451a832a8eeb1834013815b11220dd41b1841706e6053c1458275050e0d0414081ab0eea30346708daf11b20ef45228215146b0abc5b98a35149d29161e68e471b06347402688f717b2395247bc4190c42173c30148d9868200746f383cb0656055c1cb88f7014e060c68e47758c1a056c448837506c60d0414081ab0832105c1e7877507960c441cc86ef19951dd613a8419003a0ef43ba86030bb2173c751862103b208545d44775877a09d420c8a4f1b06440c30185d91269183613a8287050206ac354831b063e1a9c60990cd186618dc6038c0f0562360c3ba8bf482b706ac0ad8a4511b20e9c1a283410c1a296c4a848d9835631cc88886cd929a24ec3a389508c1b25341a089bc87271d0c3a48a2082b716a46148c2b0dfe2f842d482811cda06ac20c86cd0c063a8c639815b062e23641c9415b8b520a0473683cd1d1e105c00a801d004e0f2c1b781dd03b2077c145827501ae052c0508cf71ca235f46e38d2b02b627aa1c9c949083200a400e839507320e5c1c9893312aa3f2c05382650c1a34ba5f0c3d1079a0b8c2ca830b148a25440d5894d0d9a296e39f894e948b16a4501cc2918561bfa4cbcce30d8310ac73445ab8962140c23e45a98b52166c14081ab08320f441e68a5b117a190c3188c111ce216ac36586cd06160d14360859511fe187c4dc86dd0e8e29122d5c281035622f43218c110b36296c2d586ff18e51f1e52185b1145516ae2cd8281035622f432186311ce216bc52d85a907a20f342d5830b068216544cb8a428b5f10641e883cd19cd16ae1408c110356105c00a80270796340437f8ce31d460dbc1b183730f8e077c0a780d7076116a62d785a9221e06ac2cd85af0b5216b42be8281083216ac32185a52202270451986210682085446cc203049d16ae0d5859b14b616bc2d485ad0afa0a045178a4d137a16ac357834113b62f8437f83131406306446c8c1c97c306ac20c8a5104061cac81a824f14aa0c5c10a8be094b7106460b45ad94b616b452645a98b361b348888345137a16a449d45af8b3606ac20c910d0d96444488985af0b521d1c4a3860112a116be8898a2f129a18042d78a5113b61d242638a1ca22716742d1894ca21b4434887c59f0b3a2932886c3a70356))) (q (q (ReplayFast.packedGroup 6 0xfbe6128436866f16dc19b43ed897643821eac34312f10f0e01f904a818f112406340bb8f8a02ea1c9c16317650d5e1e883cd10fd0d3644c90d306e602f4444425b8fe621a211aca5512aa292451d898f0bf60ca40c7c1f70fd1052e1e783cd0a0612bc23e40c3874a4052053c3cf0d32118a040c1ab018602047208356810308d434380a7069a054c0408419002a1c1c48f846c814f029c11a834d02a600540138392814f0dec0d580c31c8208d435282db0d1a23fc061834d02a6029c0d584191392271439789b1123e096a061c235069a054c05381ab082e0f441e780270296030c4e2818f0d1a3d8c0a7825b13621d144de418f846a0d340a98015004e063c1c9c0df1ea6035a0c7c0a70296030c4b789c5046a0d340a983d1079e0e047b1868b135213a41f7414b846a020419c40c3846a0d340a98081035600540138393031e3d4c06f80c30e8e0f0c75a84e913ed030e1a68153002a0e4c0138235031e3d4c06f898b13fe030c6bc84e5144a052c250418f831e0d340a98393002a009c06b808103561d1c1e18d7f130602f447443c383561bcc1a68081097a26bc6fc827f075e3d620c7c34d02a60e4c00a802701ae029c478898b037a02f46a483810fea063c2504393846a0d340a981ab082e0f441e780270d1a3d8c0a7825b07861d1c3a48a1c867f3f2433a425b846a0cfc1a68153002a009c61790b301b219d47e48bda846b06ac12d80a718e5052e20b8027029e08d40a5425b87da0dec258834d02a6005401380df0d22029c04081ab079e1174383825b0dba0f541c989b0897b0d340a98417004e12840a7818f0fe912c61a68153002a11b41a68153082e009c1b5814e8943054c00a846c87db06ac1a680a713820fb40a983cf09421a4422e846306f6096a250c08103560d3405389c107da29346988f290d260dac0a98015004e037c0a98417002a009c0a7846d81262f6a1f7c0c31af10fb651083eb8ea21d3c52643d587aa28a439b8a2087ab1d3c39e8a5c878728943a88a5087271cd44e4434d869a0d5e05388a0869b06ac1a6874711790d361a688c4869f0f443448578869b0dfc44443398d0e1b74383432b8f6a35fa053c0a7010206ac20b8027078622f41b7837306c60dd40a7832b220e0ce40ef833917b6245477e88fd11963d6485b863f120e03046bf433997b624543a2890a865706ac00a802701ae037c0ef8f531d45029e45e837506de029a181c395211504362668434814f0dcc18181ab0656005401380a701be3d4c49840a7814e0d3408681ab002a007461b8371122a1d1448584cb02623c7c2a9432b869a02040d58015004e035c61b830306e2245447e88cb0e8a242c85b8907018235e43798d7e8607105c0138363029d029e0d58417002a009c1b9836f06c60dd40a780a707960d141a18efd01ae441c1b840a7883200a400e839507320e5c1328623014e23ec4b1896b0e5a25a215cc4291cdd08d628387f4821b08d488380810356105c1e88015004e0dbc1b9836306ea053c7518efd057202e406b80df0686077c7a583030c760b4c09e810d19ed0c0e0d58ea313062944526899d145e1cac19686a314aa1f8c1cc846f07960d5c7c688df12510ae68838bda84b7005401380d7097e037a11ac37321721a2c20b9107004e0d8c0a78015035a037c5ed8888837310ec0adc4c7087104f62d9825a821b37f40b28eb2810316a40408c29185606ac37f832b1e79038e81083ec81030204140841902b6180c2b6813d068a175c36780e306222cbc7d583ca81c710640ad86030ada04f404083450d9e175c352810d04420a040d5841711fe0dbc1b983630dde2f747d5830301c6274c76581b91ea6139a0dcc015004e0f3406b8b8509a233340f140e386de436424383450832105c1b983630dde2f740d781d9118a2264442888901c6223209ec41902b6180c2b6856f010204f414081ab079e3a8c11a81b9057210fc13a83388373020408682210502005400e831103720f2c0ef807a8673106418d831f181e3c2c61982b1052624d215cc41906c60dcc1b781ab1d46105c00a83cf004e1bbc1cc83cb035e077c0ec80d708c624c45268a51130623a4487892913ee1274071c0e3057108d620c808103560054013830f060e0d0c19c88ff06e60a2c1df891f01ae0dc477e415b86ea020604088a0827b106409e815b0c0508be11a82fb045d056e1408c1318221bfa09ec2811826304437f8281182216a47368c13079e10fc1e68e63010204f40ad89c503560f3c1e68c73137a0d3c3a2872d137226c44e483d50b5626b20adc281021a08842d48e6d07d637bc20c8417004e0a2c1b9836319c6053c3778db50732055c1e5890f068a30da09ec1ab010216a41408e6d02b604f41e7856d082e0f440148015003a009c4ed89e513a63d8c61b90b721b20a2c1b980d919c6182c0a783b0827b0a042d48e6d079e15b40d5841707a2005401385d7186e2934528872b14aa3d8c1b7899d05160dcc671890f029e2f5c6da8d6d02ae04f406b8def03aa24a20adc9a50bae31ca040c10d044216a414081ab074e056c1c98e6d010211b41f584a118e61d1c2eb89e087d70fa41f584391cc90fae1e68e6307de0fac64083031ccd128663985d713b511b60ad84190c0502060ad84190c0616a414083931cda15b40ad83a7021a08840d58015003a) (ReplayFast.packedGroup 6 0xcb60698215037210e42058387049e0d2410c843b118a020483f85410832180c218832d08222932218c431086722d42fd88bc88630f341e7847d1dae3bc48468ee288230cb451f859f145d0e1e21c840b047a034c10a8219118a020421d81b9083209b4208861f0eb207d40ff8203050e0e1a208d02305650e1e1c383b9947e26f45268a2f09ca260a1c3c32d047e17ec760432d8f8e16742d28a32847b10ec04080d3042a10e410c81b908320d041ca875d0c3e0ac411e840b04da093a160c371111108f613690da84330f441e6856684231eb46a740d38832034c31182c1118a232444a88bd1172020439687eb10fa21044308211116a039c3b388c10b4a353c1b7889881cf176411e40d381a60e64040871b04321d6446280e71141086635380d306220f441e7839901021c543378719118a0ee444a40d3918a0204069875d0eb610ec04087290d4e00740148015004e225445e88af1182123c339821905820cb445c84ed0e2618242d286b110ba219c41e8831042222d421880810e520f441e78c3b0a7219bc2718796843319cc45e80810e5210641e883cd0c0a188410c85950b3617542e786b1114a22d443284330bf62154322432d8ce6020439483d10e4e194c16088b90c121694358885d10ca20f442a8211116a080c81a85790bb617e445284330c890b061e883cd1329034e4628081037210640148015003a009c4508895117a0b0419680d301ce0d5c3ac8621117210ec45786091cee149c74140e7912a22f4160838701021ca420c83d1079a2304339833301ce188410c85950b3617542e786b31ed213a2073c3330ce602043948a0b113a14fc1d988b510021ea443088b90b4a1aca069c1b9114222f41608c1101021a9c1e88015079e007427687170e2623ac33783b90eb2141c281853d1182223445680fb05aa0ccc0d980e700fa229444480d30b7a1ebc454432d8372225445088bd0582304446280810d4e0f441e7832d0e2e1c4c33783b90a8a37ba1dcc8a1117a0b0404081b90052005400e80270ede22bc1ab868b117222a430484e31d010cb644a88a1117a0b041c38081003a06e420c8029002a009c19688f307721dbc45783570c4222e43048e771d06147474043b981021ca41e783cd0a961d6423e88c1115a19cc19983b91002218434e86b309264412196c1b91bdd03ee47586a7003a009c1e6840f08220cb409680790a0e140c07d45678baa1652196c3cd08761dbc2ee840e81ef120407b85128183030407242eb865a0bac626452f879e0f3407b848489e319fc339898689cb167c3e64413842a3d021fbc6970aed0d561e6835485c700a400a801d004e0b8a1aac07908250b8e45088af03862212169c6d9070a0d52168c8c1113a0ccc35983851ffa2172166c081079e0f3407b8481090a14f43b4423f946e26d451987cd12f508f610184ca84730f342728414837306e415d83d1118a0204394823d0b3608fc11c824905a20b5424386c3118219cc358886510d221541d583f709d20b8c2fc85790d2e0b4c166889911422254193878485c708f40dc82bb118a020411c824905a20b5436184870e52166c46086730d62219442a83f709d2173c45c88bd0c8e182417144e98b3622f4040872907a20f3445a85df0bf61664302864687ef06e411e8249118a0b4416a848701021ca42cd86c3118219cc358885d107a22f42ed85d5116a22e410882e3859a2252168c59b010222f439482bb085e10e42ed85dd0baa22d446088b90bf61924325889510a60b4443088a1066641f211ec081079a08f42748f72847b0f341e881b905c622e445e823d07ee16942ce88c1099622d21fbc1b9079a0f4417182cd117222f420c88950c424032167c5fb116906e615d8891118a06e416783c5918222f4180c3cd0efe16fc42e87ef041a154c03182d508720f1420a420d81021ca41e883cd0602083410784f1112a22e446489750c0a233a1e2c77f10d20eac43288550b7e19cc19a80810e5210bc21d84390df6192c2a086050bf622d42e688db0eba282c450853711390b3e040872905760b3c2cd88bd045e0b54217843b08721d943ac85d11142232429788b885ab0f3420883f7114908be2cd8891002a0074031807f0bae174445a88b90cf617ec11781f711320dbc1b388a1113a0cbc1c2853e845f1f2411742cf802a00741e682cf1ee6103c03f42cf9fce22644488029002a00741e688bd0872105403d8b9f0d1222d41058eda83730b3c16a88c1066206e47b94331802a007419842d5918a0b3c16a84870102224415d86ad0ce622f43b787670b7e151c2788f7300c61eaa198cffb00fd0b561e28080859f231404088910d8622f4460877f10ba1fbc2b382d50ece23243f582cf11290b564488081117a1b0c460877f10d20eac42f88e307a20f3c1e6875d11420b5429b8f05113a178c2f08f63099212ec34b888511520cc444c456791020202278c3d1079a083410788951e0a22e2220c487098612dc45488ad09c613c4220888d017241ea2aec3d10ce219ec33985791465155e00a801d1ea9154e19a82330c9e1dfa29bc32f070a435a297c6d707161572274c43b0872151c20a44e5a0fe104a268c18913f1132e1e890e8897b244c2df890e8963106c78743ef87de3d6a257c04f219512861e78b6e88db1a9441f42a18542423a224c3f5134d)) (q (ReplayFast.packedGroup 6 0x22e4194867f031d03d64a68a2f130628fc0fb867b041e08c2073c0e70cfe0ca40408a2b1432083c3ac8765046608d44da87cb0716200486b40ef9ee60cb404040e783ee17ec70d40d3818200a400a820b0d12007404080d301ce10e483f8239173e01ea073c015003a0f347b9807f0662103a069c081018200a400a820b003a175c361807f08720b52060c8c50182034c101843281a703042fc88c507a2034c32c85790865034e07380d321b6441c04083c7042a06e41a0824f072a03042fc841707a2005400e802701de15e42ed865100fa3f9409683250222425c0be82c081df231421980c081cf030446280ef01ce10ca077c23d165e0bec1e688c501021dbc07a80d30ece0e8c1e88f05018217e42ae82cd042a06e400e838103a603bc5d440f5918a02043b78767018217e42ae82cd047a1ca400a801d079a03d4186834705f603ec031824b00fa04e4207814b09760b3a07dc2cd01a62314040876707461dbc06085f90aba08540dc801d04a2166c10c80a10a0e03ec1c342fb81a603042fc81b905f503d606988c5018217e42ae82150372093c12682fb0b36231404080d30ece0e8c10a81b901ea086615780fb84ae086207ac081047e034c00a801d01ea103407d42cf859e1042166c0c10bf208f446280810e52034c10a81b90832105c1e88015079e00741e682db067607fc127824d05f60dbc031823f059a19bc17b86ef0e261c4405c891b074611f483583230142206c07a80ed0c5a177452688e9141a157407242cd918a03041bc85f903fe06e400a8093051a095c040836f01a60bec10a833b049e166c33886bb043108161e88c4481f708f404080d30ece1dbc1d180fb0a9d03be12b83548183034c4628081040a106419b860301ce1d9c1d183cd07a23c143b7823f01de08f4394821503720f3c00e82751752293c166871101820d5c278838105ba3d8c21f83250d2a25740318411118222644428889086202f4253435787a20f3c16d89d68183141c1e783690182093c597843e81830de427881d301021ca41e883cf061a0c1c1a381a7087e19bc09d895d0d2a018c060889d070a1be2060c8d512de27044d680c113510cde10280ef0102034c10a81b9003a0cdc186830906920cec3b3876f06ae2ea4283838783720bec146838102e605e40d34357840a0cdc0698257079a0f44462808106921d9c78280ef0aba06e417d8355917a230445c85a504310cde10280ef118a020439480d303720bec19b8257117a228444e86d905a61fe443a90030dee22d4073855c866f034c10a81b901de0934127823d187208140408015003a0a34049817b02f20cdc2ee86c300fa21dc18c8324866f020411f823d01a608540dc8015003a1d9c3b783a3055e2ea45278c9d1fb610342a742fb802a0da412f82d181260a3210cc0810e520b44450420581a608540dc80ef0682093c2cd88c501021ca4102895711820dbc44c836320a21b6444e4205842a0d0412791070b360204394828d06de0d8c12b8899113a19fc36c86f720a221bc460846f0eb62e3c46440ef81021ca41e883cd03ea03bc0738205117a230444c81a90b36169424f40ef918a020406983d1079a03bc10c83571e0a1d9a11fc6a50d4e1d9a10cc1f5117a228445a88b90cf63bfc41d8783216a07fc44c40ef8832180c11e81b901de39bc76386391d3d03be06980ef03ea23140408729042a0f441e68885116a19ec17d83571e0a086446088c9114a1b5c69c833681df08f420c8603187207d446280d3042a06e420b83d1003a0f341a3823f072a0c941aa80a11eba3c2c15188b5111a03bc45682fb1e0a145c46484f51d790bee33d88bd0c0a020420c8029002a0074013861f11721d6c3ae859d1dfe23044578569104a123c17d885f21b90d5661c8419144e1aa43538f0b1892236c45e4325842a106400e8ba9149e3c2c513423f847a020411f8325048a0cb636182d4864b007411e84190c0630e4069823f0d4a289c0508215037209b415785af056508fe11e84190c0630e404080d3042a06e41e8801d079a1d9c3538f050746289c0508ba9047e166c1aa85a0847f231404087670d4e08f420c860318720f441e781b901a60e8c83587110cde19c4450825701021ca412f82d0847b02040698215037200741e6843b0872153483f823d065a10542ee87670d4e0e8c11f834713fa0934513826d175108fe45e88c501a6085421c8219047a020483f83cd065a10542cd85db0bba0c941c381f503fe08fc33d80810e520ee44dc89c112de3bfc7c490e6877319ec4be83b914861fa44c343b98cf6020439486b30f9a21944bf88391dfd0e1e0fa81ff077217ec11f4325917a10e4040907f079a0cb420a85dd1182034c10a81b9065a093419288c50872020483f83cd082a177420c85db0c06157411e87670746166c21d8541085e1ca4359886510aa0e1c7a187270c0a0b3c322438790be20dc069821503720cb4126833b060e231421c808120fe0f3420a85dd0832176c301855d047a1d9c353872907a20f3c34d866f0daa400445a432d847a0f341e7843b118a02042a0907f08fa034c10a8439043210bc39481b900c6102c03c8387049e0c24192834906761d9c278832d196240d485285f90e4e181420888c10862407c32244318b4a28244bf89f301822392208ca4d141a23a44c180c113ed) (ReplayFast.packedGroup 6 0x4e0098f8485f317a417c432d8bca2462160c42705810ca671190111c990c9679d8183121908162bf8204860300dc3b942ef85de170217dc57d20250be626c821085d713642f7821085cf1cc459142c185820462171c2731c9d0b562fb821085a30a2c67942cf8062270a166cf0b1e6a0842160c28b0c6508160268204802b00544ec4265802a2772109c0150425092e00a8f3681f3005407c423d802a2e8a11cc01516fd08d600a9004846700543e74231802a2d0a117c01510f5086600a86de842b00543704211802a1082067c015019d080600a820080570054015420d82be366a105c4db06ca2e1a102c297135507de1448dfe838304146a441bb87321d5c79041b982d2401a0d8c3f30a3611a42288105094506ae0d881bb036e06cc59941a39cce39a42288d6c831f119c84e414f802a250c7e1872282972c5c2dc8b1e827b0ff47c740f586ce0992077c0df0986035a035c02d00d5039e7ec8de681a7108c75840c188523aaa040c4690101029e35584ce810301347d440299c1204046c640278cfe42d47b686f6804720547ce401d8ce60ccc69c86b2802b020400a837b0181005600a80c10eaa2324011801d0afa03d400a80c10eaa1ca41c580e70db622f444c88db0b4a0842011c01501821d7c460401d802a03043af88c1117a008c00e88b90052009c07a801501821d54464889911220e2c78140278d5203041e883cf0baa10e40134029802a03043aa80f50d521a4c1e883cf05b619bc371813d0daa1ca41e6802910ba1fbc46483910e1a0f7c44a402981821aa434983d1079e0b6c33780f506661ca435986b90cee121c7a188a8803b005406087550039008e00a80c10eaa166c00ec023117100560608015003a0dfc049401d81820f441e780a7003a1a9406981ab0876009e59788a2803b00a40138015003a22bc07788a105760304460874f0356052c44c82db0d26442c3b6414b81de2284460874f091e0304626886907561fec44e836d1112070417c40a7814e0dfc06040e781ce030209ec38b070a2682069c14b1161029e060813d0e0204f407780a705c607a40a780c1082e442c45888c9031e034c4558c02831f0f441e788a2827b04f4458414f8876300209ec14b035503d607788a0814f03bc06084170052005400e80271142222445781c1029606ac38180a71822410445e843b180230e45208641103a2f5c5fd40a78052009c00a801d115e04f40a581ab01de228444481c10182105c1e883cf1146442c35288ab11922304247838b01a60ed46208c031152047c05380f4829703bc4508751117904f607788a101821c0434383eb035503d600a83cf004e118c468845c81df0dd4060402387a20f34011859081cf0dac44e40d381a6039a071c39701d6068a069c4ed09de14bc45640c181820f441e780d301c603d40408729029604f4243814f1122231445e88a11ee60cbc2cd86c30ece1dbc460853d0d7221944348855075614dc44e8f6314161a5c30280ef0c8d053e09e80f50102030400a801d00fe01ec198818e827b04f40698fe70296038c06088c5117a08bc16a413d81c6030409e414b81a6052c2fc80ef040e08120a5c439087602042a0907f11e6038c06981b908320f4400a8def06f2024c7378603050e1a5c65d8e67079a398c6408e6b1ece338a09ec8c5078a224207ac36f01a5038e06980c106de03d2069c13d01021ca406980c101ea038c2cd8417004e230444c84a70172441c1e3837306c622240a78370827b038c45e80d31182231427880c11122226409e88850efe21a41d583010aae0cd439f80810b3606e41e883cd094e052c2f181f70ece22847828785112907de20b8027220e0dcc1b18889029e2f3a0a5c0c11122231446088bd0efe217c4bb885d1e9a02040148015003a009c264876f115e0f041e38440827b030444888c50b361dfc42e87ef041a154c43483ab10be238c19a873f1132129c1a681011fde2282096c1df1e3903ee33c82ea81c7034c06080e3027a00a400a820b01f6389a071c0d3018210641e88015079e009c1e6821501ea0204071812d02961aa42ca8591063a0c4c86787170e22028c883866f217e0dcc34a856303ee037c1b8412d842a04b4060837301e904b60608015003a04b403d807f01c60f340498219081e048c42588888433005404980c1042a1ca407a80d308320f441e6843b0eba43c487988c5117a230444c88c911b61b5c686842d20a1038e00a801d079a23cc0714215837239b445e821501a6230210ac0c10b7e22420fbc4bd11f1063e264876e829716b44a48a3f0b7e290a096c23908723dca07dc0c1112222640fb88b481df10cc46240e789e62232069c8c50832034c0778439025a180c21d85190d4a03040dc83d1079e0f3404087590eca03d460880fb029619bc33886bb0472018c0118591046a039c4a38949222617ec74240e7831e26e44b78b8d01cd063e36b80810e520cbc1c590d70ffa1ffc3f78837119e1bdc30385fb1455008e20c80150046007401383cd219e31f430f414b8372106420b80150dde0da41ad82d0825b175c26540fb81021ca44a6898314aa26f4194867f0dae0e2c1d988010ffe11c441b82e70dee07dc2fc834f145d03d644888bd05862282077c0c1002a00741e680ef00c601fc198840f0b36175c46285d101ea224444c88b50866))))) (q (q (q (ReplayFast.packedGroup 6 0x654469452b8492393228dceb31f663a2a27bc2190e0d08161f8820489df062c1b644e5899e0314268ccd7099f091c30985d309de18b4268842b1c460a5427284cf1922153411387751d71139675886051e0e3ae431b870b09c913462778cdd09a233cc6298cf51376181c860851b0f3e12541f48829086a13dc2a6860889a333cc783852b052a33d467e86370e16134467085330e1633b423484f7105620b4438827519f114ce84e855d1f6113be4cb85b3132e14cc2158229852a3acc71182290c6a3ecc74582c709de3ec2299ccf3052a337467b8cf50c6a146c299909d1f621004233857d20de1854304c70b19f914ce67b8635052a181467685330afe15345e990671771133e7118803099d174e7ee82468b6716cc2158eb30c1232422d9c48719ba33dc62985b3218114ce2f18cf719da33f411485d30afe14ca316c613132d182601683fb0c11124e2208f5d09251576233855c8c27184c21582810c57213475a4623885610b475a461385021832299c6af0a651836679860b885233e22d5c5170b5518267e6870e8c0f00c40248227143d17de0c48d5d18aa36da2f7cced1b2a33d22f4c2951e5a345485745e1831217822f1cced07e233da2f0c183199d177e2d98cf68bb3338c7d98cf68ba70fc47e042499f8218ac4b840379bf200dc67983c50492349c1428ea51c463fe48158e69099f3a2c64883f32181092601b8cf3078a3a941248c9102ea35e48158fdd1d16359475842498ef6102c12484cf0879173e62985cb87e633b22e4c295052e337a2e0cc5119ca32d46b28ce88b7b338c8608cdc85830b0432245b985823a5a2dbc2c11d4116d61608dbe8b5f0b0472d406d858238c201bcdf91d6600dc2da8c9107f63a9201bc3c50b6a33cc7598175006e01b46938c91217a39a201bc175006e16bc64d8d851a6615a473a45af8b6e3f8c6898d370b5e31722dbcd6f1cf216bc642403782ea105483780368b6b342c67945b399e20fec62945af809627c22d6c1750d3d16ae1608c8c8897021c01c8057080205ac225406d9f7237e44798eb3006f09ec6bc8e231a4e3a946488eb9006e0fec08280490c621abc036899a8b530b046fa45a785823a722d0c2c11c91167e14a89a280db08ac2b2806d0efa17222cec2c11d0d1666328865d0af23bea0e3c051014206847a08a4f038e0ac22c9ce2f1cb215ee114857a8b230194531458189b608422adc55b042115ee0f588e08aeb416420845038616140a2b4c22d0ad115be2b78107020a35522b7cd8f0202382a2b4c02f0e1d159e38584e08ac70aec7e682511585157e0de8a688abb15f430a4557820229e22a9c043070d152e018802f1ab11516018802f1ab50c0618088088a7f0c7482a453d8e261daa241cbe71fe10d7e375835e805300a4083848288f715d42fb447780ba11dc23a8410880b05fc78a435f8dda084210eccb908f610147d78057100a10341af821c80ab0c7c02a45398f46421a29bc2971ac514be015866903e5036651c844501b1149e1dc81188a3b0a4414a8e5e877b0efc1de832288970f8c7da844a83cb05b40f2445b85e6116a28bcd0b048d140e1c0828705ed13d608f817703d113ce08081071aed046608c8fba85f70bec27b41198232211a0b4c16903c5120e0828d52847708ec24143b7876e1d9a1b6c36d142912b640984ad01bd084e109824c895b12b406b44f1a18a3e72277c57d1b39057e277815f198113be5eb8d0702ba334a069c0d31d3513a683a871f0dce0842272cb230e4a2b42268c4d11fb1138614a80491f6d13463ec861282bf364c0af8d40857f2abc26890e5057d134657382bd15a1038e0ea80e2803b1d0c00e432782ae164a010c0210abd0b5e19382d6899f076c04144cb871639ca15fc2bf159511be2378af488630c0c2184185830a34a46fd81831b8906161be8d1b030a3462251c4a309961d1c3a68b2489972ba439f8aea899324fc39787411769130e431907918361d3c59344bd95362a4c3a48a8a89770d5473642e795ce0b9c5904433886612ec3a6873b164d12ee58f87371645128e5908b1f0e862b9a1abc38906ae39b2225c44b0055127e5638c951589124e5de8bbb177d123e49f85a7174111c61d2814e88df2bcc3958af688b7116c06d4441978a2f0c5ea8731178110ce5738ae90e662bb21aac3550297052c2df85b5163110c686782af0c4510be1d283a10c450d5e1ab842f0b7e2dea217cb810b6a2df2213cb2b16a612745ac4423978e40ba210c7630eba43c473d4419820201246924417874a3c82208d0bb0141103e3de87bb0f663c442bd440380ae100a206c03b070d0fae2bb860287bf14b426843d18426093a05dc03101750df60c4837c85d73f7c27c40bb844e1f5c80780bb0f390b3617582cc817702ec03343cf875e14c40e443cd8582387a1e3c2c11ae90ee61dc83c585823a621dcc42b05820a2c67743b5858239921d9c4690a3613e21d5c3e91e8d0e661f88d94872f40d41cb4055863a0c2c02a80b704290e5e5d684e10cae15da1cac37b0c050e4605880af09c10e2e44788bb0586227a1c3c08b015e00aa1b6ca4b13bd0d9658e85bf15e10d6e8789035066e1c8a1abcb6316be16c45b2435595862afc2d88ac4869f00640a4434d979233c219bc317131a1552199c12320922402198c16502c2364a197cb6d1e81) (q (ReplayFast.packedGroup 6 0x1e1c6e18f110462281c72645358bee14d44758eb88bef18ac2fb8eb88c5715045a588030c7a3aca2fdc48708be13c408182b905761dec7fc88eb06e618ec2fd852d08a242c457083af02e6372a2fdceb90b6b0ebc573453989e2040c15c82bb090e025422f83c50a5a058c22890b10b6a091c13981730b422cc4148909b16ce115c1cd814c89e313c475a82ff1d7913c615c84f1090e04c4081809508be21343158539034a061459b84511d62370c0aa8cc28a73040c29c84e51d6114e6017804902060bfc80d879d05d2019c14282271c4513c64268103090e117c29c877b1ff23e542788a7308a23a2c75883991d6513c624381031eee13c4758852d216205cc6e244f182060bfc2788e8a8a73025406983c5031214e22fbc63f14f513c62438095031211a455484f114e917666408e6b1cda385c083803107f636422b7c04119f5015e357846900ad153e2b28baa8573112c734844b057114e6243854f0a5a0f1c22f810308a22d242788b8a8a37316c79c444b84fe3f5c31184290895133e7cf89850836204429c8512894b08e430f447b8bf629e2230c1831e1910366be8d7b073235ca16fc46108f50a9e243856f020631b202bc3d9101a2084252404180ae0a9c0208df8854f0a9c1458057008218b2153c057008208a62158cd6840b0acc543405380a6103202bc057051608a202bc641052a08a42ec8057054e08140208605012a0b7c08185f70c8a3e542678eb50a363a2c317840b1f261f9c1d78eb88c8b040c30284cf192117de08182950452015c15382050082181404a862b0ef6054c26785f71d6118ae64882ff19250b7e02b832a845318ac16f8cf30b7a176402b82a7008226bc6488d79020617dc75886450a363acc1148fb1080218d42be8f9304e23ae472683af0a6a411c0e687c1109d19166bc8033081641b47c985191d720ebc0e68f790f7918ae16f82051cd10b7e02b82050082181404a82df052a18ac08184ce8c57015c87645d980ae0f1c0818205076a0a540208605012a0f14267c48708a2117c566821d14e50bfe22881630206349415bc0010206278a10ed09b056e0c64184813280af18ac145805681f30694550405785fe03e410e851b0c0a19142ec803b05fe03e410e8fb100ae15f45f18eb3070e18d468b8dc2843b18ac143864501f20bfc14a80410bb2102c10e86471d623e4c7458eb9075e133a323c0f905fe06246ae82eb8f3e20a48128e8a843b102c14a909d1006336c233851905d63ac47c98c211d7208741d78dc3120233422ecc0f9054e324207cc62b050e0bfc31586450a5a0a541028605090e191c01d86490856337467b85d90af633b46708fb10802427404685eb17c603e46a88f930c95192632382ff0c5619142968295012a102c327842b19ba38146768f2b0f361e7c79888291fb2338404685eb0ca633d47c9821119fa136c324465383124092327c40b052a427466d846708562fbc1758cf51f260874325ccfd0c93331c1d78fec85d706241758d5c8c8f0a9c8774645877218ae15385bd0c56181c64b462b885216f41538c910c0f05ec3bd45bd8b7a18aa2efc0351c4516f62148fa686bb02bc0b88359142e0d74190831b21410bfe17f828b0c810bfe1028e6905bf081417f42a78b7a010416f82a70b8f0a2c66b45bd80820b7c1538095090e18b401b42df85be0a2c2de828505bd16f62e382df0092081432086450512385a16fc2df054e08142de8ce313761e6c3ce8f3105d2297c002826d1e46338216fc2df0516177a16fc2df050a177a16fc2df0b8f041c30385c71c510b7e16f83fb07e60814731902b1cd91916302809504ee23ec69d8e3e8c83081473782052191177e1f982df054e018c24385df205633b231ccceb20563392319c4291b750b7e02082df0b5118b62148dfe89a310a41e242df820e081415383b50d3e181c14283cc854f01040628205020e0b7c21582a7052a39a216fc3fb07e61e9c2158e8b20563aca102c4d1040a10b416f44d1840a099c26881fb8f3220cc0fd4615811e059448046139bb624f46e845e3970e15046ee44d18bc6134410290f9040a10ac305cff91d65134626882050bc63ee487c45e38f4e0812295d02901b1134626882050a560fc4235452b84d6178c2958e8a8bc710ac10244d1840a3f54216820589a20a0c10244e588a2058c0b98b30840b1344102827d19b9081610284d1009209ac69f8ce089a309fc30643df8f46026a102c20504f633cc13e860a840b134413f82051ff2314a102c4d104fe13942258c5319ee184c6708fb919da178c10283df0c6233d44758cfc8c2709ac13f860a8ba711447c144d18896185434f444b84fe33ca020c44b08561344143804089a301040d7828b09a1133e31b87e68897121c02081af012a00dc0478287099d01062e981af012a121c225862d011e05d401b8633192e3af46bf810509de37244c880411c52181c13f8e6e8897184c7fc86330c5a184c0b58095090e06bc047803702ea174c302844b1d7a35fc6e488171d2118b63168fa70c6710a4316ceb5035e0254243842d006d184e04a8487035e184c7b745d38ba60a2c3164613811e184c01b462d9fba3eec2e98095090e06bc0478429006d1856141861388523eea2b1c0630ac5182620d8f16816b137405a45b3886a0ee22aec43b077114ce21c83b8832b) (ReplayFast.packedGroup 6 0x34605f8dcb075e227c06883ca8153008c2ae8079004602cc03a8487043a045401d82811f7a17940aa82b70c0609d414383750e0a0dec0b78183015222cc47a8927125616c411240a9a0c603f428c85e5012a128411c845d1b3e037c23280a90f620b042dd8eb28583060c1dc85e507d203842788355150618e20b7c16f08a608e40708cc90856373215bc02300ea02cc10e8115050205542f290f1066e08e400f8f3f0796114a0aac5e50a02141c10884b51b3d04567dc83b880eb008c140809500f201d40a981151e5e09d40408cf31b8623642e18eb0822b008c03a8299090e02cc01d811502aa061214cc5e506fe180a0c2c5e5050e0d6a0aac0230bca02cc03c84870e06180c14390a5072e0204108839919e6007c84f8eb101fa0c9a08ac3b90bca42747d88f510b1a1544381860306f20a1c8528f7d022a15da03ac09500f2069401183b90bf2010424380750b3641b479785510e521c0c0408cf31b86060c0ab8b5716b60b0442883ba80eb121c01180b302aa01d404a8079034a008c2f287030c060a1c1cb808104220e647af8cf282ab00ec1dc85e5213a3ec47a884ad0b1a154417982f10e060faa059c29900f205f40c280790082121c15b877b026202cc0aa8d80816702cc6c042b7890e061403c845f06e201042e78d808167040c05942a78d1e420a0d5c5cd0a650616011828b00f20dc40be80230bca121c04a8185043a0adc15c8131054e0af43f68761102a06ac29984530ba212920d5c1ab16560cac5a842bd8bca180c2eb8532854f008c03c817d06e20a9c0c242b99ff20ee215bc023090e01e40c2821d1f7a0dc40be82a78bca1574153888704210a9e243845f09fa3e1a10ec8eb077106162438023030a01d20c7c183031217842158dd4830b025403c81a5090e117c1b8817d0046179438182870c0608740c781310a66175c0c28426831f3cbc040818e843b025403c81a506e205f401185e5072e08440c288f484170ffc4e541f197be10c203cc023051601e40afc041039e15ba04dcf110ef2026c27d828f0e12367a03cc023051607c403c815f00460ee4105843907d209d4143842b19c233748088c528417008c2f2808b0422137426f8f0b047a121c04a8171142e0a042ae85510e060a1c73d843f0bb107c603c815f00460ee411e8487012a0e740404079804608f475880230bca0ee4045821100f2057c26e84df1e1608f42438095031205c450b8281087215742a88703050e39ec21f83ed18f2094454f8ab9085e031c8148abb091a299a03cc023047a3ac40af8079031200ec01183b9047a121c04a839d07ca393414882eb0135057e0f8821d090e082c098845f02be040c272415f83e2057c01183b9047a10320f8c21d090e082c0988023047a121c22f81f10ba610ac65e421d843a0a661458022843b121c011823d0bca022c108820b026235e410e81891d610876243845f02062994539814317922f34531420b804608f4145818f071a07c617f90ec831f3ac46bc8023077226bc08181890a4a260428d87bb0ef213e40c78e8a836b09fc734415f804608f4145802300f20a045d282ff085632d203cc023050239a203ac5510ab9008e01187dd0a5501ce20089ee80a702bc0b88f3f142e0d641ae90070cba07c445383a100a5008e23f82990572010403980790046364c6a0852d0306056420781c5054e3e5413982851b1235ac0da8d608047010414c810300ea01cc03c829905720aec2438095004608741398041090e117c2f78aa7159a060c1488db282ab058c0aa8dd880f30a64020858f0532010403c40b3890e117c2f78b3080f3057c0be85f080e70a6415c8041090e022c15b807304e605cc142858105be1dec153813100f235ac6b083f118d901e602085ef057602541598b311682058c28e40738532010429c80410532040c0398075890e117c2f78a7280e70a64020858f00820ae414c82b7090e025415d821d01660cc42f884db08be17bc0988ae1159a0af455c836900ea01e40398925209a21da059c3d5214e02cc10545f1890e117c2e7c5ef151d0ade14c82b90082121c15b827302e60a143bd82a70262173c6c984291b31173e15d8095056601042e7816305fe2cb41488e608b9f329c72f8e39009202ea15bc2990082173c1988103008217bc2f882b718c117c60208ef5085a34222f7c4511d6d0cc619881631a0d173e020858f9b2610ac660432b81fa070c1954539998210b46cc452b85320104763842d053215ba23fc041053216da221c3fb12c10206215808087e3012429c42998b7a1f7414c43e582e20d641f89006810333d40408cec873b10041f28cdb213a02bc0b88a171e7e110c1ce8323033a2e1a1cccdd51b9a0e646eb44798b9e17ba1f8c171015e17c4799842f0a550e7601d8fb1213a1aa42c7847908fe0c8c26e839c82df371c1f88dbc81c705bc057836f06c6035c07190428a73089c807903c8a6b29bc571848d15c113c65558a9f05862a92221c03b0222415c51c844286572ce45c481bd16a90a6614c832a881b35ec2068c650092041c80d8cc30f3a054c1748fc91ab2089c81e440d9ff23e5420643278a4a0c9a14cc2990206114429c84f1090e117c2fd813114e50a6614c8eb489e33f5c14cc53909e2040c15c848708be21342fd81310532040c648802f0a6a3a2c1f989591a22))) (q (q (ReplayFast.packedGroup 6 0x52408782bf20c210cc0708e94821f02547318c811cd628f47cc40c382d61574054816b077217943018211002e15340d58608815305ac1dc80171fba05ac2ae8057002e05dc0b583b9002e153402b85e5090e030c0ef80a906ea180a054c5e506063c2c08e9035214a2f7c867861f0ab202a2068c6910889030e0b583b90bca025400b80570186180c140854d021e078421784171b3e433c068410f82d60ee42f28095002e015c06186030502153408d816f04a2043c79083a3057e094425d410f802e05ac02b8281023605bc0eb80950186005c02b816b07721794301836b0372153421982511ce60d542788ddd03163bca061c487077215342f28f0b0a66061420a810f03c210bc08e9035214a030c867861f0b1a02a208ec0430ae2081c831410f8a66121c0c2841505020ee42a685e5021e04740eb8287206a42940c787f50e4606e42aa83970b1a318c2bb801f0022430a0c7c5e51e16367c867861f0b1a0a9c2bb86590d2e0a8c1cd8380830b0ee42a688ef030902a617783f701b5015e0b583b9002e3f740b58057015205b629980fd8bca17442eb90cd0aaa279c30140a982d614cc10780fd002e05ac02b8095015215740ee816b031e083c02b80fd07723fe424385e504160a040b386031e4215541d185d5057e10ac2e041678b9a176c304855504223c8415c40a9890e0ee42f2820b08be059c5ef83030cca053c23e808b17b602a20b3c4870fea0ee47fc85e502ce180c2b685cd0502188430485550466140c15741679e42105c11c40fd802e05ac02b84870bca02546cf90cf01fa0ee42f286031ff20a0412d40fd80ae05ac0d590cc80af05ac2f2818f041e05b40c2860302ce0a640dd8417002e14cc2ae81e107d2146407e842b00ad059e0b5818f041e121c7de816d0bca0614301828106ea367c867809504ea115c14384650532005c299855d03c20fa428c80fd06ae015c0b383551af9015e04a8ced19ee33f4702805719e905b60b5820f090e3ef41dc85e5043a3ee40da816d0c063c840dd850b07460d5415f8e6c82db121c0b5820f043a06d400b83b91f7225747de82b705221804143816d072e318c15cc4d309950ade5ef828720690a4630087f5050e0e0481a869705ee0c2439141b5836a05ac6cf82910bca0ee486780171f720874243809504b70a641ba827504b50a460b585e5036a187c153820f090e3ef40c7842b090e117c87e8bc91f2233f212dc457055e08e618c8309026a07820dac16b0bca180c30f858d012a083c2438fbd043a0a1c2bb8697219e367c00b8275073610c42328381084605b473983970716318a0c7c487041e05ac1dc85e5031e082c10e8ff91cd205bc745804d036a28b43c38cf31c463d1c87c418f841e05bc0b584871f7a08740c782511d6631e47348eb90d5e190c5d8418f82d60ee42f2816f041e3ee41ad8603043a121c7de8375031e3c841d183170612093c1aa82bf1cf9063e0b585e502de0ee41078fb906b6180c1ba853307d2121c7de818e843b0a040b5420f82d60ee44798016836b0fcc648418f81c210cc76941878bca187c2aa9030829340e416e814882df0a1c0b5c18f002e3f740b581b5030e16f400b817502f21dec107416b8b7a09cc2de818f002e05ac225818702de325c7378e531c5210e41f49010841f325c75e8d7f09de37220dac1871d69063e7dd81878852061a039c0390ef601cc0ed8f50830f061c0b785bd09a2005c0bc82730ef610e41f483291921061e0da85bc82df0a142de415f8aca08ac3e14157909a3f5208ac99f1c9d02fe4798cfc81030a4404040b38e2e150426740758b0e0ffc1f0861f1726142200bc017051601d2040c2c70fb61f7c78882e91eca2f4200bc01700f317146ff407580ea005c1144075802e37e2011c4511a91005e011828b02be008c2ae80230bca020404a807500f2180c14c80bf09fe187c867841d002e121c29984150b0602ca05fc5e502ae084203cc0230102179403c80bf09fe06ac30f40bf8046180401185e50422008c03c82bd0bca14cc2ed85cd111e187c45b88bb117e15ac461833510321a8410781870efe096c44d4079843a005e04080230bca025400b841d09fa13fc5ba861f0b1a01e430180b38e0a0a0408a4079804602041dc85410bca005c27f861f0b0e163428084d909ae107403a8f0b016601e429983dd017e1c14153866f008608ba05fc4871f7a179404a828104ea257421884a31ce6372c0c184f0802f020401183b90bca318c00b886d017e180c14c815785020dd40aa8452817f008c6318601004602041dc8541090e3ef400f80750502055405f895d111622ec45f88c3111e0e2c0c185bf0e7e0dcc2f1408180460a2c03a802300f2063c04085b307d211e40ab8c931b2a322a0abc107005a11846c88dc48103121c2a880230aba008c03a8095047214cc1f48079031e11e40b781a50bca1c0c30185db0b9a020430f86211b861c444c4828f0306055c2e1846109e2321a11cc2810045087603a8023090e1054299418f80460ee4815816f804615742438551012a01e40d28075004617942438703031e180c1438533072e222c84a407580460a2c01182b900e904562f28239059a367c18880d184ea0aba054c9051212122c48840758046157401185e500f201d410e811501520a6419b90f104720a0406881830ad5) (ReplayFast.packedGroup 6 0x14e1da80058d82212406284ed1092058408a814b0312023c14a8d5d0f361e44798805318ce0964215800501220ccc71140539aba1e6c3c880950856393413680530136022a0b0c42d1faa05842158e6904fa0584734826721f207ec0a541618856052c04090f90f4e43ec4dd87a1105a012485e8eb3080e058431b8fc51d71058614a8df30c2225cc110857d10e63ae208ac115006700cc040411d87fa271c23a8cdb0cc201d402f844f0d8e115203acd3507c500ce03a8032809b01ac7004033806604740624033829611ac02687a7006602042048fc502c210ac75c8fa51d6105863d380331fc20202019d0f908d605ac0088fe91a46207c080804d02c200cc87d842b1f4a317c2168eb90a32426475a40338f4e348c6b487a7006600441f48fa108563ac475290811d6505ae235842b02c239a42168eb513d609d472640d38b523574069416780d616da08ec11d0f4d057e0358eb6823b04747d58080829701ac0e7414980223aaa093c14b1f5a0d9208ec081080e0ff408e806316890476008811d0b56049c424814902be0fa420584011d123aa47e0880910223cc43d18f2d1cce09ac72589b704f238820afc4390b5505262d5812700d621240088eac824f16ac0088fff191d04762168f75002210b4755842d1092325a08dcef50c6e3bda005c78900e23cc40054009845a002400288e080130a4c31a822d058e23843ef800906a104661d786f681772a5c1bf8b20815305cc3bd406b80d6004408c80e080e70044678406b80e601ac03ac7a707fa14cc3114053824605c422d805280d701ac235807280d701cc08d80750bca02a487c811d017614cc1f4806b045a207a08ec28100e9046e03a829d077102ee36080728167212428b40a9816601d204dc08f12021854106408b812210ac2ef407580e63f54216807380e63ffc03a85ad00e7046c1dc80a90236171c08d828b023a046c1dc8ce319ea0624679852101361e1c3dd808b198e0564039907f19f9022e08e8ce302360ee403a8095011602ec6298cdd00920eac299411d8502046e30681198fba01d2061c409024643fa05dc0af008605c41789049207603bc25f843481673dac1dc408b824600ec1dc895f0bca3c2c04580af02e2084451c80d7142e182481c8559072902060088fe880eb01d405d823d0022030c6e08d7701020ee47ee8ea51bee13cc68880b32161030e03a83b9015202ee00880bb1fd2004405d8075051633c205dc07507723ffc05d80c3022b10ac6bc40c38176023c4d780c5010201d487d8101005a01247d080b318bd02ee03a80bb051632da05dc08100ea052414180c31bde01241448ddf017609cc6f340c3810201d414183b9018610640b380490512389405d82e2818700bc758811b1f420fa47e24081818601d404083b91ad2102408a8fdd18e9045603a83b9010235a4204853b1f2e322c11e8c71064a3192040c0810187004406180e19fd233c2061c28b00e9020603a83b91ffe01d41dc80c3010210241fe8c8a818701d41dc85e5009a02041f4840901c2324c63a8c910e122edc0c485211f4502ce28c83e90b6502a629d855c810314cc03ac0811f7635fc0088eab00ea3ffc6ff80b31d7a35a408e83e91d22428c05487868167106475a4081810204541e380111f7e35da040c42d010102a60618d69083602a2040c081022a3f74268408180ea00bc08a804900c6004409381190b7237dc0988e6709e63a940b180b31d5208b431e80670f0e1e3478887bf17d22d846e08eaf04623e4c72583e9010102ce0088e671bee02cc75786f3075e18fc5a38b3506ee2d3a059c0110b7215047c9880307d202cc74441278022046413f8cf0823304547df84d0822b1ed40b781151ffe046208ac075002204546fb8ea708323a9208ac42d00ea05b4093802f0092057c0b58e6b1bf63aec080822d0c7a019c3c3878d0f7e3ac40b18b611d7e151c7e28f9707d23a34040811482d701d40b6815f024e05ac01781851f89057e093802f0092061c67a8dfb1d7610e413d826902020fa4712815f1c9d061e093802f087206161f48fa10b8905b63da816d02df00443dc416d82da41c4268416d80ea049c017801102da37dc75390271f4105b67b5812682d710a408d41679bde1064735411b9cd23ac46fc811b1d71052667a8cd7083233ca093c0d30b5210641e2411d8a763e5a08dc1010312406c62a906880eb01d4087c127192d030e29d8511011b0fa46b4407580220464046807481530fa4516408d80221ee414e811880eb0a7475540738312413a02bc0731f290106647801180ae10ac020801119f60a2c0b540578022010475b401f8dfa14f200bc5ef1b2500460b5828b002205ac00b84870aba0ee42f285430a9a05b4365401182d60ee400b8fdd02d6157400b801102ee015a008c48702d6015c05480750772005c2a680c30a660a040088a41011a17947858095003e3d0c0f8818706f616242ea90d513260e0c44b88bb117e223c781889e803f004400f837b01bd030e054816b0772179430180170a9a01d4008801f00ae121c29985cd219a15543918f4302ee179430185330b9a433406f836f0502059a03ac16b0aba005c02b8177002e05ac02b80c30772153424385e50422034405486090a6617542e6828107d2160c10c83910a3201d47fc8f0b0e0a0dd41bd80db03ae)) (q (ReplayFast.packedGroup 6 0xd404e8075000600440268d5d052a1e843ce882d05d225b42be8057009200bc0808fa116ee019c1f48221045a030c0438873050a38ca061c2851c7502a6001815e80af015c01a8003190a35743cd8f31050a09cc63d89b718fd015e02f8035013a000c02b827301520a14061879b0f663cc43748da9136e36c2061c1890006357473a83f91c8502760018d78813301d414a8d3c812f000c734408d80060044752407580ea0a2c01a40758066000c030806b1cfe3bbc0468ca513761e6c7988fd900ea3972046c003029201ac777803500be00cc7f088491dce38440c48c6704e6397203ac2730069018613f8034809b01346ae405f80060f12019c03300a70a1401a404d8f4220b431b829512e500d6001800519e500ce7118003813a014c1458061013200d403a85470852017c42280d3012e26ec3ce880b000624f47604003813200d40018f971dad000e04c806b006a30b40018dc900663a42001c09701a601240268099006a1edc001808d1ead025e01a80991fc2325a02fc42900be3af2043c2851c4d01d6214807501a60184026805f00d63bdc08d83af010e32ac4dd87a10fc20b22043c0d300c20a5402f809900a600d425987e71da901d603080d3013200d429d8fe11ad242047cb83e9085201d46568fe3193d01d61f4804d01a602640358053006a01244dd879d0f3e0ba440587bf214601d4309815903061edc1e780031df224bc76c407587d214ec04380c308ce12a425b83d90786361a030c0e300ea00d404c80611fc201340738e730a62025c0ac81830852103c6448f151ae1025e029827300ea18cc071804d035e039c01a809900c214ec03a80531fc239cc29880d300d6021c04a858109b6030c0b98475190603e4289817f012e1e7c3df811501ee0e9c46b81c906160d140b185370925045627b8219215103de04c806b01ce018401a8053010e14ec061804d02e603e4739853101ee110207cc50d073e053207bc053006a0264030806b01ce14ec026807502e6038c7398531067e0e041cf90ab02c610a46b840e3809a039c01a809900c214ec0298fe11ce614c4069806b010e025401f817b04e60a1407b80f901863c040578cb301c614341b58367088212e406b40f998de368c4198dac81ef025404c806b009a039c01a80610a7601d40298273056605ec739853101a605642148e4516d1039e01a809901ce40b473140e780c200d404c88451fc2034c7c983e9190239b431482491c2e09b471f40619cd6017e02681890a4213b4069809900d600d4029809500c20a54073805f0a8e03dc567405f8fba017c07bc2730565017e0d78aa1034a431446b805f20f6157c56540e7809a01840698189052a13b403581af00a602543bd8273056605cc07c406180c238fc01a8095013201ac03082b3009a062429080d3052e2b3c2a38e730a3e209c4178f310f4621aa069c06b00a60a2c14d40c38b02136c25880810a1d026603a8098813b09fc029409988520522045c66509b2020407b850e810313643728210809b10a402680758516014a026c149009a3ffc01a404d885237fc0268def0506014a026c04d03ee014a030c27300a501360308c75009a26ec3cd8f3100a637fc13b80e71bbd0186214803500a6212403040538852014a019c4db0a760ff423a891700ea143c0ce803280a7014c0028cf880a701ac002805319ea01cc7df803480a700140088cf100a600d4002808b0a9224e46718099011602cc0408005013a343c62b870b0c6e138204ec635000a33f42b38c52813300d404580b301020014509902d04ea338467b8ced0892314a045c275000a022c2908cd68117020404a80530566014c00285c9006a01cc6718cd71aba06243cf88290a3e33f42a38ace8103001467d4053800a014c0358cfa80a700140088cf1018600d40028053210214ec6b48f9707d233b4002824919ed014e0028cf5000a014c045809920361e743cf880b1052020404e893d19d9027601a8547000a426467b40998092014c0618297006a001404c809d0f3a202c676893d19ae41c467b409980a60014676817f01860a5c01a8005013241c42a48fab19ee15fc49e860f101e33f441683c90c2e079c38484cd0ed902660028cd6811700d4002808b031202644248cd681330014629408b806a0014045895f18a5022e06182970116147c1ef882e80a7030c14b8035000a0ff48168fb91f5602646278c590312014a04cc035205a001402480990f3e20a466b8081800a062404040c384d600146704073800a01ca029c0530a3d022e0028cfc8103147c67e405380a620ba030c28b1bfd017e13981730409014e3d18dce806b10a47dd828b000a1a7a019c66300660472002c7a7000a05847df808080670ff4421806119b611d429d90930a1e0e94390805f18d2220a002c7a70856057c0198081000a10ac01a84091f72361406184731c5e011c69f842d1cb209ac7684035885602040358033006a35e42bf859b07a6257c84282551d7218c458d403588563acc002808100663c6c6bc4005810200d4002891d0a7643ea01ac14b010200cc28b83c7076a16a420182950b3a00d478940058856004475280050a2e16a40028033078e014c002851709da059c06980358f361e4401a8165078900d60b384030b3a27ac2d08035079a41cc2d385e904e23eea01ac0350121) (ReplayFast.packedGroup 6 0xfbc658840b08be0144027801d00f600343c0804115f21274585401d890e117c099834b068e013400e8b0d15762c2c583864d15ad0076243845f0c762bfc2458b1e801b0014028848700f629d43c0804080170014044808f0236121c06480a90262047405080a50032003c023828f0126054c1b4837f06f20dcc13f827305160a140a5800d14da29fc53786d900160944109859b069210e453e85db14f611ec00e400b800a121c22f8857005e174c5338eb50016089c734402f9afe00bc01881471aad00c65368a7f14d629bc53386f50de6089c074402f8a8a36146b38d5b0256273a005c005005e215c0188da71b5236841f98451001601a2018c00510ae10a47178c0b1c2a0fcc5328a7f14d629bc02f818103da0b5a006c0050192046c04780a9023a215c052828f014209fc0a58285051609cc0238d9b006200bc055814d1c22378c6f68a1503d600320a6c0c9029a10a46f0414d805e05346f48deb1bca0fcc50a82270f150536055802f03d61ddc4e740319a96351c6a28d4307e6089c01886d3139d052e1458487020e041401484291a99047608e80c90152041c0e0414989122cf208ec0c9090e04c422f843b14e6023c282811d04fe032424385050a82117c09881a3028e235c1a2804114e9051e53d8a6f0586299a08ec5410192121c098811d14fa107c21c411d8192121c098848b14e9023e064811b02fa0dc4047848708be2f24547408f81920314215808e80df0b0c0378cbe811f046c002808f090e032435a817d1af2040c0a3811d11ba067c5318f9d214e0d1c1c48e68828f00140278c4a823b35e408180c9011e05f435a84871895005e00b8ee0804737e40118df682370014087801909b6066c0a8410fa07e0012044c0890009042623488070ef20bec1eb4085880202a202fc0ab005e012c3b8808480671a1c3684005800a017c145803281f32f9410a8f4081ef06340f240f586be0d82073c0890421038e7448e63020e110a069c4011a0903267ee852681871a1c38340b78aca3b22054c10f051643e4629409d877e05dc4c982ed0d0a41dc06d80351e863d047bf8482812f1284665406d8e42068403640039f7e3ffc7b580030576025c33586670cb20c4c188830708760a7421c907f2032094c26387230796165480485e50e0e15cc2118ba7188d000e04b866b06263044001829f1e4a02747b58594813b304404b8003053e199c188862520fe1c8a04bc097087502661fe8b08812f151c18886670e4e30d482e85470a920c4418382bb0796019e0ad84328067019c019405f8856017a04ac5e50841023682c809f08220cbc0a0821b0055021e1d1814e80eb15d47a040739e321c9c036c3a3014901ae1978059034e0ac4052406788520012030c31f0cba189c0f9400380062fca02fc003195d015e17682a501e9015632b801305ea02da029c0f30a5e1202026cae115d2122c57140498a6a010457c8b0b15ae29d40848aa880830104580849714e50106246848b14f900d600c800f01ad00ce0018d2c8023004473480031922013c6934011992200441e2800500a20224019803d0bf20aec302892317ca00d42579059056201ec18f830b042a01040648093042d0106044805117ca248c18f830b042a12bc03f840900f604cc7a280550cca19a422682d4806b00cc13782168067000c31782bb0c0a00cc01a8d1f05660a4c5684035806600d475980410b5e15ec0364041806a3acc02880330bf20aec302892317ca0ac410f8fb10272164c2bf9037162900d601986050a4e102c2578921109900ce139884c802332440198eb5078a09d40028287057618140288be511ba022400880350422010481a8601087610e4590850107da1024393839715fe2c8c09d8f45028e19f42a88adf0e520e3a020c605057600d4491805117ca0ac410f84af16362b0c3018b1706f6168c8058ada806b248c0288be50562087c25785fd16362b0c58b85a31d6500ce1e28ff9192100464cd86350c16091a002cd27000700440198003006a017c0468041080e00146508fc718ee211465483af0a7601d40358ca7052a18bc16480990fce1f6c0bf8c9b0fe21452019c00300d63adc0198010808300d40018c9100d6000c75b804100063aca020d0bd002100d600183c5002202340598035000a01d403580031fc212cc7748e0d1d9e18bc14a85e90fce3b941d788451dd5001603580031d6e0044002803380ea2ddc0194037850a388a008c03504fe025a002c03504fe025c002801100e6181c0208011806a017c00280a9052a01d4317817500220df40018c91210a088471b40119fa6001602f809d00ea01ac0018049000a018401b854910923dc4008843d07d201346538c850b3e326a026c06b0006025c2b48eb68023018404b804d00d6000c75b8011006a01d4001862f16ee138438580c2809b017c0248005006e21242a480031272328a008c061009200d402f801100a60a140264053800a01ac00188451dd901360028003009a211403a80031cfa2ddc713404d809a21244228ca2809b2114707401180c20124002805f013a000c0298011015201346fc800310923242026c00500ea000c5bb83db1be23dc473a4037800601246fc4011800a01ac0018e191c7237844248f7118f638bc1fa8568800b01ac00180050022025401b8ee0809300d413f80970152)))) (q (q (ReplayFast.packedGroup 6 0x5fc0138029139e1f4c3e2854f1afa3acc754836d1b8d00a66ac8da51c420db471140279f92063421d4015802a394a010c121046201ea00ac2850fba009c02880390142024c6808173003a14fc10080210029009e75a87dd050a152c095801d009a2de422f8027005234040bc81910326003c0bf8149029e01ac07a828f044e07ac05b902b041a040407b815103fa0efc21d83810a321bc44e787d30faa1f1441181f909d602f46bf410196ba2e54080810502ba374a080cd8d1b2e11a46c340b781522ae2013c7dd009a117c5bc802702560a1405b902b00d202a47e68dff167603060eb843a816f1f7400e8d7f1d563af40d88e9080d7357c71a836d1b5501360138fff1bfd009e09587dd050a06bc12380271afe04040b18a6301da04bc1a38a851ed63f32013c7dd003a0a140b98027020235fa013c247025601ac013844f20fe3dac4e8808701523f3455f8a67009a0dcc25f84c5098501ae123812b00d60dcc1bf8a6f14fe0ebc2718a770a8e3b22035c1af048e03040768201025e016c184834b068e01ac7b580b702723b042ca813c804f04ac0d78a7306e60dfc1bc836901da2b845818ad515ba04bc1d786d9068e009c1138ab8848f06bc5bc845f026200a453940f980a2048407c424580a208d4116803d02c20282105c22d086d07f619d81ff02a103c618680f101d6005403d81fd0415090602380a3064507be2a9904903de31a211ecab915f6154457f83c104770b0c57041a7810a069a11cc10719ad08be185830902f501fe01e822f045601fa11ac051029d044e028803b0226053a119c051007602840a7816180fe289c03e40c7810a031a031c063082904be031812e826b018c09a413780c604da022c063008904c6031813082bf018c0b0415180c6057a054c06302a101f603e80a880ff01fc054407b80f602a2041c0830151044608880a8824304840544231848202a2117c245015101de03b80a8845b10240544123824602a2115c40b015102ce05980a8807300e4054403b807602a201ec03d0151014602880a8800b0014293413d827a04aa08ec4870239015e16d80568453158c09540ad815e02b2040c081040d046e352811a84431e94095421f842a3f42004c0090255087610a87d084331d4c19c41558192055203ec05100f901fe028807e80f7014403d42179ff202a210ac22d0255017602e83e682b3331c66b81591201084e1a0816c8313098c015407380e617d43738180815b0064056820081030204036418589fe141c0ca80a482d305340b441838836286c2f3412b830610ac095842905160612092c18103be17ac108411384ba00aa069c1250226062204eca99094e2a22046d0390301001604e800480d7034c03580048113034c0028089011901d60698075000901ce039800481eb022407a406d80da0012030c06100090846069832f0009026604c8004812f022404b420f81120be2071c0d301c5022e044808a81030224040411581120452106c23b0009015e02b800482ab034c0aa420b8112034c1e84207811213a2102ca23000908062088004825b034c09641fb81a6293a0fbc0d30fc9045e08b800483e3437c00241ed8112128200ac0890029079e044826483cb3d2400241e1854200120efc24b0009073e83280048393034c31d41c7855a00120d1c0d3034503b6076800483832c2400241bb97ca00120cfc19f000906e62c58004836b231c00241aba0ee00120d3cf8f0009069615580048343414c002419d940200120ccc1990009066e35f8004832f21e40024195811208d20c9c9bf0009064682f8004831f3c94002418d9f3600120c5c089045d062615280048147028c00241879296001202dc05b000906160698e6e8307034c734418181120842067c089019d05ee06982b0813f027c002416f855200120b6c0d3079505ae044820082cf034c146416581a6093a0b0c0d304a5057e069824c80a30144002415181a60942015c08900550296052800481430284002414f9e8200120a6c18d0009052e0c880048293064c002412b81a6338a02ec05d000904765cd8689173e04740958b97091a2e7209ec22d19b1047608e8b3e8257126c2488b94823b052459d411b869636e207cc005011203e202cc00501a60c7402c832e81ef001402d841281d3034c18583170795021e044800508e2021c05240e786420c6c0d340b7800a17b405b40d38502112a063c00501123e3c5848f2510ae031c2ad40539526014c53140c1800a11dc09e40b7975a039a047c30d18d501a642b800480bf2a342c88a8480a7070c545404f81ee0012023c00500b2065c0504031845237e2017c42b17e1007606482850516007447580310a763f84840827f0152094409c802f157e011c026cec5009a02dc71e404d8aca38b2023c139157a2afc298901c80630a2c00e800b018100be7e68e6d0456385a00ec01d001600bc6b48ea4805f101c752401d800a0a1400580c9003a034c7b080a90262381c6c58edf0272224c2ab401d800a002c00e83e91ad230f461f8ecd1dba06541fa80a8803b00bc0548e8b1d6609fc00e402f80163f84752401d91d603240258df91af218ec75c8e6914a60ebc11682ca801b032408d817c80170224002800b00a2023c0648f950072121c0cf877b050a09cc02781c70146014c475828b06f20dfc1b98005090e) (q (ReplayFast.packedGroup 6 0x2f6c01b80a506fe149c002854903d204345b540378a4e008c002854901921ca4043815e8047149c00280b30a920324001872903e20dcc1df837506c604bc0a48bdb00462dc43528117038e03dc0e781d500be101c075402381921a9c01140198192021a002c00506e604bc293803708be001400c812900aa0d34547800317b60794023805b0779015600c80c9006e04a422f800508563a947588d790a4601541d88363029101561b7805506863e0202ac0c90a4e3ac40f880030e5206740e381cf040e3adc0ec8f4e806f001400c872906de00dc026c43b0a4d00de0f881dd03b204b401a80a08047071c1034005800a00640648729010e108c00c80c90e52149c0438005025610e43c0802305ce2b1c1618aea80471ca4064808705ce1d1c3968aec800b149c00c812b0192000c39480230d4a21643f68ff3069204bc002843901fa0afc13a822e800b0c24185812b000a0dfc0d58bdb0711008e00c8729019202942194019825e013402a812b00da006401185b50061008e095863f00460ebc6ff40238a4e1ca4575872d01022bb200cc04d00da149c0118055006e04ac0cf8729029a09d40af84230a32291c0498137169a1b3c06d80190d1210e40a980a1133203040bf8105197e1e543df82e70c6e239c7004093948e09d414381b506160c241a580f50702024c00c80a10a02049200cc019001e427a049c6a5041e04ac001865501aa0334255901703e600ac04b8093013e186a036c0230e520dfc1bd806d10b21fb406d803506163d0c0688125018501b6394852700460154219801b86f60dac1bf819f00061a9c0a686dd00da1c1c051871d00361a44347832302ce036c1a38498806f149c39480810e52149c08a8051014208d40cf8003006e108c09181550ab9048e0b7803b02e6059c01081a4806f1ca42938115006e108a08ac03b00061a94091822b046500de02880a100761ca41bf837b02da130c2808037046a0604130811482e7194432d870682db1a1c42c906280ab008c02a87290aa2130c0af868710b2291c3f6837f06d60c3406d80350402111c22e416380a200ec089802b0436084202ac729010d008e02a872900460034043402380aa1ca4043818706e2008a052cfeb082e0292011c45f15162a3c0d183af00450156293845f0e5201541bf837b02c615440c3800b1aee0dc47c08a8b153a17cc39b8a9882c71ca40b181a300460ebc2618a8b15ca21640df8a6e82c7117c5828ae10e7a2bea02ac72900aa15440afc15f15da2bac3978ae482bf057c59487491625057e398873d16210156006818706e22a74545873115350136293872906e6012401f836f06ea0d141a1815d00aa057c02687290aa20374095849f198a089c2948dde82bf01340568b90825f0a2c00ac2730029013622f87290aa22dc466284e70a52008c0268d4c80ab1ca4293815d00920d141ba8373030e2ebc02a801d06e1015639483730a4e00fc1ba8049068a0d0c0ae8baf030e0dbc07481f70fba00d406d80dd0256127c113815f20c6035c34a8055025d057e3948373030e149c01f837500920d141a1815d175e1f7406e812b093e089c1b7803501d2010c097c12f198a026c66a853119e504be050814f0a020494097816682470ad41a5834900f501f6091803b00f9057604380818102061421d414d810206142ae4149829a0d3c0f2401b8342006c102413d861e0c6c0b641358b0a0702097c2610301041611c8cf08203086c1c3909a81d700e45428a9d042a3b1475d870b1d85037e075813681bb00ec03d40c18f0204ac0a38059009502f61a28048816f2a0453e872b14fd02ae7e6849e812710e42ee82be80d703ac025c34b026d01260f8816c8083000c0dd9033014100fe0f882128073009c1a389528053004477040038006307401c803f0052000c5c18659060e0b6c21d80410192074c2a681dd03b619b4367804880830c1c18a813714e6041c5fe4039807e00a40018b830cd61964189830700a2062c0508039007600f4006866d15f201ac7ce817d14e6050c092857915fa01041158aef092a012a020c659060e1b444b28041188501ae02880a1031600fc01480031706074c0e8843d00ee024a01fc00300d600fc028803b031500fe001806b17060c1c18a82db05c202ac09b80dd007e08da055c00300d605d411b404b940a33c2014c00317060b6c014804b1482036c00780c10141024e82e8aff04762ae2025c00317060c1c18a82db00d62a3c0258135009a2fda035cc21183a11445fb404b80a2062c01481e500722f6a014c30700060c5417082db170600a4099804b17ee013401181631841013656a80bd14e5012e183831505c20b6c5c1802902663e045fb40378bfe0602014c0db01be04dc01d402781ee057a00ac01509a23eec00ac0270052005421d8f6b0aa21f7400e40158052085c00a8f6b205623ac0258eb11d163a941678036802b009c2e28014809710a400a4029804e00a414287dd003a012c0958fcd01520134279845f0272008c80e8b98809b04c45334029804e0a143ee801d20fe00a4025c051007202840dd809301e24112014c1c90451009e7ff8015084a0a1400a802702ea0644064802900723402014c0291c3a35647108e250362388a014c4291d4a3ac46e18d791d163e2c055804b0601009e0ba81912056063c03480c7051e) (ReplayFast.packedGroup 6 0x4c13a8139046a05bc0f080510142003401d801d000601040b286d1034e01ec8338bcb1b71004e1368005001a0bc40fa87dd003a006c0d7802b19e2004c082801f004e00e45698a7101da012c09b8af3068e017c0d4403987f633da013c01f003a006c0d7800d0fba00ac009810519e20bc481580270b9629c2013c0050b3604ac00d81f5003a06bc01c401f800a007400d81af001a1f740158013020a04ac17881f5074e007c2cd8027007303b40258137048600bc0d4803395620b0c56d402f82562b141618b1e804f00142cd8a6b028e06a42ee8a7c803f007400d81af001a1f740158013020a00a40cd80a1003e412467b821514ce009c010c8eb011d007e00e819b0142004c031814f003600341788043005206bc1d380ed00d6037c11788eb040205c481d84ad00ba186430e818101a21d9a009c01d001a1f740158cf1074e00a417880430006006c0d78051046a01fc0108039005e06ec042803f19ee01140bd807503f6058c10d854100f6004c07980cf019604742a0801f024e00cc241404580a2028411a800301e2069201fc05103760904027402f80a200bc050403980a2028411a804300060584017cc27207623ac073402b801a0a1c3ee81568053001400687dd21e90076002907f1d7210ac002800d20fe1f7467e4017961e2b6400284a701f6166c0fa80a8801b0034097801b002e0074014802b005e00e47ea803f1d4a3ac413a82871ece01147458135037100fe215801c8073006c0d78017025e04ac01584f3026200744d783e900de29ea017c00b01c100ae01b8845001900a6216801d803604bc01b800d002e211400cccb719e606bc22f81310ba633c2006c12f0036005c01b907f035e26bc22f813109e629cc531834d001a00b400c8091005a1e4c3ca82e90f7e087410f80e31d4a35dc75380690a42101200ccea91afa11447594017825e007402880a102fe006c00c843908760fa4042822d0a3200a41a6802b002e006c2158ea5020635e200bc34d002e10ac0e2846b0bca3a9475881090f7500ae02d801a8053006c00c8439025608b422f8051014206bc57f82c3135e2ae454780f702fa050c0924019803200740288235037600dc1d38029005605bc507402b8072059a014c03902ce00a40768055003606bc099833d003a01440dd80a1215a04ec00182352112289c28c845f02de005c56a800504ae097c56e802b070a00fc1a9402b803606bc11e4017869a10ac00880168053006402a845f007208d400d81af005605f41b88a63151e2a640b3834d093a05bc2158028805700e40b3823504c2078411a816f008e006402a845f0072007402880a1006e000c1d3825d087202141158ff50b2e04e40c08073016a15840a287670056228c03b802f08d9006601c8051014208d401b801b035e0e9c33a816704c2014c3af8be7003205f2029c235006e0144050803900aa006c0d7800300ca059c13083a700ce05f41b8805280cf078411a816f0d4a0144050800303321b141a486bd0272020c04285970ac20232032d09b0235015601b822d1f8900fe4d987fa807b1c0434d4039806e00e40018547045a0914328865f08c6029a01cc26d003606bc00e807f007200f411a804f00aa00fc02dc1af135d015601b805101420e9c0a18141014600f402880a1046a000c1bf816b00f6046c0ca8766809f01440dd821103f6040403d403f800a117c54781a3003a014405081bb0006006c0d783a70712080c0ff816b04622a5440982411f3a1a0454886a514c63e040728a98807300f402880a101e2080200ec051006e006c0d783a7003a15040cf810f02fa0dc4029803908be04cc54783470712068a01cc541041500de0028035025e33f201ac00521ed006e002803521ee149c479801a806b04bc011c005003602fc293401b818a335c14580788033050c0c0400f861e0c7c0a840058e52003c00d801906ea006c394852703e20dbc002800f0a92008c08f816902ea032401b800302ee0efc0f180db08b600d40a58459029e434404c8485007241c485c40398a922dc426a8039007e085417e403f8992123a00dc023001e0014293854909e9003e00285270e52057402787290a4e003c0ae80050092101c0118037025600fc05e8375050e02aa007c0550a4e00140248407004600dc09580030e52003c1b981f101d204f401f836306ea02f40978c69006a006c08781ef10b63f3482d849e8037149c394815d175e127c10a8224801f015429380050092008c394812f00b6006c1bf8173001e03bc056853b0986130426680da801f00dc09584070006003c0218209029e059c0548fcd157e034c5338ab5150a06f480e405b8092149c39480050946131c0ae815e80ab149c0028049080e1ca40d6836f06f6128a024c4390a4d006e00d80a4806f08b403e4023806e1ca4043805b00aa04bc01180050a4e1ca42118373009200fc5d78343093e019c10a884b080e11bc03280b680cf08b4041405b80aa008c00285270e5202f402d815b02bd017e10a8ab680b71ca4043803780aa04bc01180050a4e1ca429d800d030e0dc401b8a9300920d144814055825e008c00285270e520dd41bf80550a76061c1b88a8b15261cf43a78a9d1532053410c40558e5200141ba80a5009f149c033843a806f149c29d84bc8047008c29380050a920324394812f009e))) (q (q (ReplayFast.packedGroup 5 0x23cc6fc80171d66085410f83fb0f1e1e1c3f0877904ea393400482c51d6e0a3c1968d9f032e3ac4384817f0a4a13ea00bd02b0a4d002e0028527001623cc87b400b885637e47528527005a3d9c4ac87890f223ac400581b5013632fa009cfd5002a33e2007c00301523f3455a40038006149a006c03b022203e2001c013003e000c054812b003a003400d81af074e003c0138024801f0014009801f000602a41d3812b057e08a47e68029001a02e4007802f094e16941aa8ac1054e0eda007c01f0026000c05483a7003604ac15f8fcd001a1f7400e81af001e059c12b825f156600840a380ed0095003e00f812b0026000c7e680a900360eb4014800d017217e4381843b158e1d6433f8ff715921e0c36b88750231000e002801f0052003405c859b002e003c13a870300560094253802f0d76000a015c01f002e04ac00e800d003606bc1d3802785da0de41c481b3037a13c406f8146800740ac00e802911d608341d3823f0872006c09582bf001a000c0d786c501fa175c02c8603026e060c0a381bd036e0e2427880d501110096019812a802f00142cd801b003e004c014800d017206bc07b81510d8a0bb41a38027094e29ac08381c3037a06dc00b809d004a2a8a013c01f002603dc0a88347001a0bb400d8029017206bc53e8107038606f40db801715322ab4012c54102e2023a007c013003e003c00d812b07520eb400687dd003a0e9c15f816704ae097c0138223044e0b0c56f82d9004a051c08380ff037a302405d83050fee0b4a012c005003e04ac01382c3074e006c15f826104ba166c00e800d017206bc07680570096009456d4027800a0e9c00d801f02560afc130825f04ba095c2cd801d001a02e40d78ab30042051c076805700962ac4012c4a7005d008600d812b0752003405c83a7037a0e241bc837f1562042c563400f801e166200fc21700a202840dd800d0076004c014801d003606bc00f8027004a05c4010802b00f5008602880a101ee00840b24027846a000c1768027007a037407b8164807b014405081bb00550096012801f00a202840dd800d007608d40098029003a000c00d81af20c60484013802b91d642b2013c03b00a2013c1c38061007d0096006803b0ca20bcc01280af02e2011c07c80d6804b00340148051014200ec00d81af01e223ac100401f80a20284006803b046a004c0148003074e09d40f08139003e194438082f317ce044c01280cd03ce1af401e401f802600a413a8139046a05bc028800d00760074001801b035e007c186830f02420bb411980dd20c6021412a81710ac208042a0803b046a0144001808b0cde02c40c481ec803f) (ReplayFast.packedGroup 3 0x1401b80250016009c010820d009a10ac0088ea51d163adc758800383be11a404a8002802700dc00f828b0061003e0bf800981420144002c005085200142fc842d002a33ca002c00f0012002c01a8004801f0a2c009400b80160132004c01300120a2c168802319e214b408381af0256006400b803919ee08843c687bf003600740a9815902fe401c1438363001d005e002802319e2008400b8cf519da0b3c1438cdc80470a2c0114027818e149a012c2170a4d00864758526803f23cc293400380062b8a00ec0030395006e00181cc800b001467e400b8a8e149a004c0050a4e000c009800b085604ac75c8ea51d16)) (q (ReplayFast.packedGroup 2 0xc0008fd4800704bc3068001806e0014012804d00160084013828b041a005467880010022340c67f80031a0d000601b800f0012001400f802500420a2c005801519e2004c02483e9004e2fc467a8cf719da0ecc4fa82e5104e00040038cfb00e21ecc1c981df027e32dc663803b015a050c00680d8802b) (ReplayFast.packedGroup 0 0x3085a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25732 : (runProg 6 (evenMask 217) (s25732,get4 s25732 0) p25732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h86 h94 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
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
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z921 86),Z4618,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1851,Z6318,Z1851,Z1851⟩,⟨(R u86 Z2797 86),(R (R Z7451 u34 34) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z191,Z3886,Z191,Z191⟩,⟨(R u94 (R u86 Z1136 86) 94),(R (R Z4750 u8 8) u72 72),(R u94 (R u86 Z1136 86) 94),(R u94 (R u86 Z1136 86) 94)⟩,⟨Z2220,(R (R Z6819 u34 34) u98 98),Z2220,Z2220⟩,⟨(R u57 Z2954 57),(R Z7676 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z576,Z4150,Z576,Z576⟩,⟨(R u27 Z1371 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2412,(R Z7010 u110 110),Z2412,Z2412⟩,(R u94 Z3197 94)⟩,⟨⟨Z725,(R Z4454 u120 120),Z725,Z725⟩,⟨(R u94 Z1549 94),(R Z5187 u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2616,(R (R Z7255 u34 34) u98 98),Z2616,Z2616⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z4664,Z989,Z989⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R Z6546 u34 34) u98 98) u110 110),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7524 u34 34) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4008 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1186,(R (R Z4770 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2243,(R Z6869 u110 110),Z2243,Z2243⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7746 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z605,Z4222,Z605,Z605⟩,⟨(R u91 Z1392 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2439,(R (R Z7108 u34 34) u98 98),Z2439,Z2439⟩,Z3259⟩,⟨⟨Z770,Z4512,Z770,Z770⟩,⟨(R u91 Z1596 91),Z5400,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2650,Z7307,Z2650,Z2650⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z4698,Z1029,Z1029⟩,⟨(R u57 Z2067 57),Z6636,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2875,Z7571,Z2875,Z2875⟩⟩,⟨⟨Z475,(R (R Z4040 u8 8) u72 72),Z475,Z475⟩,⟨Z1210,(R (R Z4794 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2263,Z6915,Z2263,Z2263⟩,⟨Z3094,(R (R Z7763 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z645,Z4280,Z645,Z645⟩,⟨(R u91 Z1425 91),Z4970,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2469,Z7186,Z2469,Z2469⟩,Z3276⟩,⟨⟨Z793,Z4544,Z793,Z793⟩,⟨(R u94 Z1645 94),Z5735,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2666,(R (R Z7355 u34 34) u98 98),Z2666,Z2666⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1072 86),Z4732,(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨(R Z2166 u110 110),Z6749,(R Z2166 u110 110),(R Z2166 u110 110)⟩,⟨(R u121 Z2938 121),Z7625,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z511,Z4098,Z511,Z511⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4850 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2325 u110 110),(R (R Z6961 u34 34) u98 98),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3137 121),(R Z7821 u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z682,(R Z4406 u120 120),Z682,Z682⟩,⟨Z1499,Z5083,Z1499,Z1499⟩,⟨Z2537,Z7213,Z2537,Z2537⟩,Z3303⟩,⟨⟨(R Z824 u72 72),Z4584,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1812 u103 103),(R Z5863 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2695 u120 120),(R Z7405 u110 110),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z928 86),Z4632,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1862,Z6375,Z1862,Z1862⟩,⟨Z2813,Z7471,Z2813,Z2813⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3980 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u86 Z1140 86),(R (R Z4755 u8 8) u72 72),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2224,Z6826,Z2224,Z2224⟩,⟨(R u121 Z2974 121),(R (R Z7734 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z588,Z4158,Z588,Z588⟩,⟨(R u91 Z1379 91),(R (R Z4878 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2420,Z7029,Z2420,Z2420⟩,Z3211⟩,⟨⟨Z733,Z4462,Z733,Z733⟩,⟨(R u27 Z1559 27),Z5261,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,Z7263,Z2627,Z2627⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4672,Z1002,Z1002⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6554 u34 34) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2860,(R (R Z7528 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z406,(R (R Z4016 u8 8) u72 72),Z406,Z406⟩,⟨Z1190,(R (R Z4776 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2251,(R Z6873 u110 110),Z2251,Z2251⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7750 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z609,(R Z4240 u120 120),Z609,Z609⟩,⟨(R u27 Z1396 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2445,(R (R Z7132 u34 34) u98 98),Z2445,Z2445⟩,Z3264⟩,⟨⟨Z774,Z4520,Z774,Z774⟩,⟨Z1614,(R Z5404 u120 120),Z1614,Z1614⟩,⟨Z2654,(R Z7314 u110 110),Z2654,Z2654⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3822,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z4708,Z1034,Z1034⟩,⟨(R u121 Z2102 121),Z6704,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2884,(R (R Z7589 u34 34) u98 98),Z2884,Z2884⟩⟩,⟨⟨Z486,(R (R Z4048 u8 8) u72 72),Z486,Z486⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4798 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2267,Z6923,Z2267,Z2267⟩,⟨Z3098,(R (R Z7767 u34 34) u98 98),Z3098,Z3098⟩⟩,⟨⟨Z665,Z4296,Z665,Z665⟩,⟨(R u91 Z1429 91),Z5022,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2479,(R (R Z7192 u34 34) u98 98),Z2479,Z2479⟩,Z3280⟩,⟨⟨(R Z801 u8 8),Z4552,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1652,Z5750,Z1652,Z1652⟩,⟨Z2673,(R (R Z7359 u34 34) u98 98),Z2673,Z2673⟩,Z3509⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3864,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 Z1124 86),(R (R Z4737 u8 8) u72 72),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2175,Z6759,Z2175,Z2175⟩,⟨(R u121 Z2942 121),(R (R (R Z7646 u34 34) u98 98) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4108 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1330 u30 30),(R (R Z4856 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2348,Z6977,Z2348,Z2348⟩,⟨(R u121 Z3144 121),(R Z7835 u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z698,Z4416,Z698,Z698⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5108,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2563,Z7223,Z2563,Z2563⟩,Z3313⟩,⟨⟨(R Z829 u72 72),Z4592,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1818,Z5963,Z1818,Z1818⟩,⟨(R u101 Z2734 101),Z7414,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4640,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1866 u98 98),(R (R Z6454 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7476 u110 110),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R (R Z3988 u8 8) u72 72),(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨Z1151,(R (R Z4760 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2230,(R (R (R Z6842 u34 34) u98 98) u110 110),Z2230,Z2230⟩,⟨(R u121 Z2978 121),(R (R Z7738 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z593,Z4178,Z593,Z593⟩,⟨(R u91 Z1383 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2430 u103 103),Z7038,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3239⟩,⟨⟨Z755,Z4470,Z755,Z755⟩,⟨(R u27 Z1571 27),(R Z5378 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2641,(R Z7279 u110 110),Z2641,Z2641⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1013,Z4682,Z1013,Z1013⟩,⟨(R u38 Z2025 38),(R (R Z6562 u34 34) u98 98),(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2864,(R Z7540 u110 110),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4024 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,(R (R Z4786 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2255,Z6901,Z2255,Z2255⟩,⟨Z3073,(R (R (R Z7754 u34 34) u98 98) u110 110),Z3073,Z3073⟩⟩,⟨⟨Z613,Z4250,Z613,Z613⟩,⟨(R u27 Z1400 27),Z4912,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2451,(R (R Z7136 u34 34) u98 98),Z2451,Z2451⟩,Z3268⟩,⟨⟨Z778,Z4528,Z778,Z778⟩,⟨(R Z1627 u30 30),(R Z5412 u120 120),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2658,(R Z7326 u110 110),Z2658,Z2658⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R Z4716 u120 120),Z1038,Z1038⟩,⟨Z2130,Z6719,Z2130,Z2130⟩,⟨(R u121 Z2930 121),(R (R Z7593 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,⟨Z1232,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1232,Z1232⟩,⟨Z2271,Z6928,Z2271,Z2271⟩,⟨Z3102,(R Z7784 u110 110),Z3102,Z3102⟩⟩,⟨⟨Z670,Z4308,Z670,Z670⟩,⟨Z1467,Z5062,Z1467,Z1467⟩,⟨(R Z2484 u110 110),Z7198,(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3284⟩,⟨⟨Z806,Z4562,Z806,Z806⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5783 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2681,Z7367,Z2681,Z2681⟩,Z3519⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3874,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1128 86),(R (R Z4741 u8 8) u72 72),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2197,(R (R Z6769 u34 34) u98 98),Z2197,Z2197⟩,⟨Z2946,(R (R Z7650 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1350 94),(R (R Z4863 u8 8) u72 72),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2389,(R (R Z6994 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3158,Z7843,Z3158,Z3158⟩⟩,⟨⟨(R u94 Z703 94),Z4430,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1538 94),(R Z5174 u120 120),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2585,Z7235,Z2585,Z2585⟩,Z3317⟩,⟨⟨(R u65 Z875 65),Z4602,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1826,(R (R Z6064 u34 34) u98 98),Z1826,Z1826⟩,⟨(R u101 Z2742 101),(R Z7428 u110 110),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4652,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R (R Z6538 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2845,(R Z7506 u110 110),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4000 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1177,(R (R Z4765 u8 8) u72 72),Z1177,Z1177⟩,⟨Z2235,(R (R Z6847 u34 34) u98 98),Z2235,Z2235⟩,⟨(R u121 Z2982 121),(R (R (R Z7742 u34 34) u98 98) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z600,Z4202,Z600,Z600⟩,⟨(R u91 Z1388 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R (R Z7058 u34 34) u98 98),Z2435,Z2435⟩,Z3246⟩,⟨⟨Z764,Z4486,Z764,Z764⟩,⟨(R u91 Z1586 91),Z5384,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,Z7290,Z2646,Z2646⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1022,Z4690,Z1022,Z1022⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6618,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2869,(R Z7555 u110 110),Z2869,Z2869⟩⟩,⟨⟨Z459,(R (R Z4032 u8 8) u72 72),Z459,Z459⟩,⟨Z1200,(R (R Z4790 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2259,Z6909,Z2259,Z2259⟩,⟨Z3077,(R (R (R Z7758 u34 34) u98 98) u110 110),Z3077,Z3077⟩⟩,⟨⟨Z617,Z4270,Z617,Z617⟩,⟨(R u91 Z1421 91),Z4930,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2456,Z7173,Z2456,Z2456⟩,Z3272⟩,⟨⟨Z784,Z4536,Z784,Z784⟩,⟨Z1631,(R Z5568 u120 120),Z1631,Z1631⟩,⟨Z2662,Z7338,Z2662,Z2662⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4724,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨Z2147,Z6730,Z2147,Z2147⟩,⟨(R u121 Z2934 121),(R Z7599 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z507,Z4086,Z507,Z507⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4831 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R Z6940 u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),Z7795,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z675,Z4378,Z675,Z675⟩,⟨(R u94 Z1481 94),Z5070,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2516 121),(R (R Z7205 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3296⟩,⟨⟨Z813,(R Z4574 u120 120),Z813,Z813⟩,⟨(R (R Z1787 u33 33) u39 39),Z5852,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2688,(R Z7386 u110 110),Z2688,Z2688⟩,Z3525⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,⟨(R u94 (R u86 Z1132 86) 94),(R (R Z4745 u8 8) u72 72),(R u94 (R u86 Z1132 86) 94),(R u94 (R u86 Z1132 86) 94)⟩,⟨Z2211,(R (R Z6796 u34 34) u98 98),Z2211,Z2211⟩,⟨(R u57 Z2950 57),(R Z7667 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4128,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),(R (R Z4868 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6998 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R Z3182 u30 30),Z7850,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u94 Z711 94),Z4446,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5178,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R Z2592 u98 98),(R (R (R Z7251 u34 34) u98 98) u110 110),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3323⟩,⟨⟨(R Z904 u22 22),Z4610,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1837,(R (R Z6196 u34 34) u98 98),Z1837,Z1837⟩,⟨Z2753,(R (R (R Z7447 u34 34) u98 98) u110 110),Z2753,Z2753⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z922 86),Z4622,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1853,Z6332,Z1853,Z1853⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7452 u34 34) u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3974 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u86 Z1137 86),(R (R Z4751 u8 8) u72 72),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2221,Z6820,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7680,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z578,Z4152,Z578,Z578⟩,⟨(R u27 Z1374 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2414,(R Z7022 u110 110),Z2414,Z2414⟩,(R u94 Z3199 94)⟩,⟨⟨Z726,(R Z4456 u120 120),Z726,Z726⟩,⟨Z1553,(R Z5189 u120 120),Z1553,Z1553⟩,⟨Z2621,(R (R Z7256 u34 34) u98 98),Z2621,Z2621⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,Z4666,Z995,Z995⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R (R Z6548 u34 34) u98 98) u110 110),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R (R Z7525 u34 34) u98 98) u110 110),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4010 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1187,(R (R Z4771 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2245,(R Z6870 u110 110),Z2245,Z2245⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7747 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z606,Z4226,Z606,Z606⟩,⟨(R u91 Z1393 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2441,Z7111,Z2441,Z2441⟩,Z3260⟩,⟨⟨Z771,Z4514,Z771,Z771⟩,⟨(R u91 Z1597 91),Z5401,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2651,Z7308,Z2651,Z2651⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z4700,Z1030,Z1030⟩,⟨(R u121 Z2093 121),Z6642,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2877,(R Z7572 u110 110),Z2877,Z2877⟩⟩,⟨⟨Z478,(R (R Z4042 u8 8) u72 72),Z478,Z478⟩,⟨Z1219,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1219,Z1219⟩,⟨Z2264,Z6917,Z2264,Z2264⟩,⟨Z3095,(R (R Z7764 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨Z648,Z4282,Z648,Z648⟩,⟨(R u91 Z1426 91),Z4988,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2470,Z7188,Z2470,Z2470⟩,Z3277⟩,⟨⟨Z796,Z4546,Z796,Z796⟩,⟨(R u94 Z1646 94),Z5736,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2667,(R (R (R Z7356 u34 34) u98 98) u110 110),Z2667,Z2667⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1081,(R (R Z4733 u8 8) u72 72),Z1081,Z1081⟩,⟨(R (R Z2168 u98 98) u110 110),Z6750,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u121 Z2939 121),(R (R Z7643 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4102,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,(R (R Z4851 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2341,(R (R Z6972 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u121 Z3138 121),Z7827,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z684,(R Z4408 u120 120),Z684,Z684⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5084 u120 120),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2541,Z7215,Z2541,Z2541⟩,Z3306⟩,⟨⟨(R Z825 u72 72),Z4586,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1813 u103 103),(R Z5869 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2698 u120 120),Z7408,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,(R Z4634 u120 120),Z933,Z933⟩,⟨Z1863,(R Z6379 u110 110),Z1863,Z1863⟩,⟨Z2815,Z7472,Z2815,Z2815⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z3982 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u94 (R u86 Z1141 86) 94),(R (R Z4757 u8 8) u72 72),(R u94 (R u86 Z1141 86) 94),(R u94 (R u86 Z1141 86) 94)⟩,⟨Z2226,(R (R Z6839 u34 34) u98 98),Z2226,Z2226⟩,⟨(R u121 Z2975 121),(R (R (R Z7735 u34 34) u98 98) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z589,Z4164,Z589,Z589⟩,⟨(R u91 Z1380 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2421,Z7030,Z2421,Z2421⟩,Z3219⟩,⟨⟨Z739,Z4464,Z739,Z739⟩,⟨(R u27 Z1560 27),Z5278,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,(R Z7272 u110 110),Z2630,Z2630⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3755,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z4676,Z1005,Z1005⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z6556 u34 34) u98 98),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2861,(R (R Z7529 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4018 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1193,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1193,Z1193⟩,⟨Z2252,Z6875,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7751 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z610,Z4242,Z610,Z610⟩,⟨(R u27 Z1397 27),Z4904,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2447,(R (R Z7133 u34 34) u98 98),Z2447,Z2447⟩,Z3265⟩,⟨⟨Z775,Z4522,Z775,Z775⟩,⟨Z1616,Z5405,Z1616,Z1616⟩,⟨Z2655,Z7317,Z2655,Z2655⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1035,(R Z4710 u120 120),Z1035,Z1035⟩,⟨(R u121 Z2106 121),Z6714,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2885,(R (R Z7590 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨Z489,Z4052,Z489,Z489⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4815 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2268,Z6924,Z2268,Z2268⟩,⟨Z3099,(R (R Z7768 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z666,(R Z4298 u120 120),Z666,Z666⟩,⟨(R u91 Z1430 91),(R Z5038 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2480,Z7193,Z2480,Z2480⟩,Z3281⟩,⟨⟨(R Z802 u8 8),Z4554,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1657,Z5774,Z1657,Z1657⟩,⟨Z2675,(R (R Z7361 u34 34) u98 98),Z2675,Z2675⟩,Z3510⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3866,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 Z1125 86),(R (R Z4738 u8 8) u72 72),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2179,Z6760,Z2179,Z2179⟩,⟨(R u121 Z2943 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4110,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1331,(R (R Z4857 u8 8) u72 72),Z1331,Z1331⟩,⟨(R Z2352 u45 45),Z6978,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z3149 121),(R Z7836 u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z699,Z4420,Z699,Z699⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5141,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2568,Z7225,Z2568,Z2568⟩,(R Z3314 u120 120)⟩,⟨⟨(R u1 Z836 1),Z4594,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1823,(R (R Z5990 u34 34) u98 98),Z1823,Z1823⟩,⟨(R u101 Z2736 101),(R Z7417 u110 110),(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4642,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1867 u98 98),(R (R Z6456 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7491 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3994 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1152,(R (R Z4761 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2231,(R (R Z6843 u34 34) u98 98),Z2231,Z2231⟩,⟨(R u121 Z2979 121),(R (R Z7739 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z595,Z4180,Z595,Z595⟩,⟨(R u91 Z1384 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2432 u103 103),(R Z7047 u110 110),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3240⟩,⟨⟨Z758,Z4474,Z758,Z758⟩,⟨(R u91 Z1580 91),Z5379,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2642,(R Z7281 u110 110),Z2642,Z2642⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1014,Z4684,Z1014,Z1014⟩,⟨Z2028,(R (R Z6564 u34 34) u98 98),Z2028,Z2028⟩,⟨Z2865,(R Z7546 u110 110),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4026 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1197,(R (R Z4787 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2256,Z6902,Z2256,Z2256⟩,⟨Z3074,(R (R (R Z7755 u34 34) u98 98) u110 110),Z3074,Z3074⟩⟩,⟨⟨Z614,Z4260,Z614,Z614⟩,⟨(R u27 Z1401 27),Z4914,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2453,(R Z7139 u110 110),Z2453,Z2453⟩,Z3269⟩,⟨⟨Z780,Z4530,Z780,Z780⟩,⟨(R Z1628 u30 30),Z5415,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2659,Z7330,Z2659,Z2659⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1040,(R Z4718 u120 120),Z1040,Z1040⟩,⟨(R Z2138 u34 34),(R (R Z6721 u34 34) u98 98),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u121 Z2931 121),(R (R Z7594 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z498,Z4078,Z498,Z498⟩,⟨(R u86 Z1238 86),(R (R Z4828 u8 8) u72 72),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2273,Z6930,Z2273,Z2273⟩,⟨Z3103,(R Z7786 u110 110),Z3103,Z3103⟩⟩,⟨⟨Z671,Z4310,Z671,Z671⟩,⟨(R Z1468 u30 30),Z5064,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2487 u110 110),Z7199,(R Z2487 u110 110),(R Z2487 u110 110)⟩,Z3291⟩,⟨⟨Z807,Z4564,Z807,Z807⟩,⟨Z1765,(R Z5843 u120 120),Z1765,Z1765⟩,⟨Z2682,Z7380,Z2682,Z2682⟩,Z3521⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u94 (R u86 Z1129 86) 94),(R (R Z4742 u8 8) u72 72),(R u94 (R u86 Z1129 86) 94),(R u94 (R u86 Z1129 86) 94)⟩,⟨Z2198,(R Z6773 u110 110),Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R (R Z7651 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4118,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1352 94),(R (R Z4865 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2392,(R (R (R Z6995 u34 34) u98 98) u110 110),Z2392,Z2392⟩,⟨Z3172,Z7845,Z3172,Z3172⟩⟩,⟨⟨(R u94 Z705 94),Z4434,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5175,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2588 u98 98),(R (R Z7248 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3319⟩,⟨⟨Z878,Z4604,Z878,Z878⟩,⟨Z1827,(R (R Z6130 u34 34) u98 98),Z1827,Z1827⟩,⟨(R u101 Z2745 101),(R (R Z7444 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R Z4658 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),(R (R Z6540 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2847,Z7509,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4002 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1180,(R (R Z4766 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2236,(R Z6850 u110 110),Z2236,Z2236⟩,⟨Z2998,(R (R Z7743 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z602,Z4210,Z602,Z602⟩,⟨(R u91 Z1389 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2436,(R (R Z7072 u34 34) u98 98),Z2436,Z2436⟩,Z3247⟩,⟨⟨Z765,(R Z4498 u120 120),Z765,Z765⟩,⟨(R u91 Z1590 91),Z5387,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2647,(R (R Z7297 u34 34) u98 98),Z2647,Z2647⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6622,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2870,(R Z7556 u110 110),Z2870,Z2870⟩⟩,⟨⟨Z462,(R (R (R Z4034 u8 8) u72 72) u120 120),Z462,Z462⟩,⟨Z1201,(R (R Z4791 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2260,(R Z6911 u110 110),Z2260,Z2260⟩,⟨Z3089,(R (R Z7759 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨Z618,Z4272,Z618,Z618⟩,⟨(R u91 Z1422 91),Z4943,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2466,(R (R Z7178 u34 34) u98 98),Z2466,Z2466⟩,Z3273⟩,⟨⟨Z787,(R Z4538 u120 120),Z787,Z787⟩,⟨(R Z1632 u30 30),Z5569,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2663,Z7340,Z2663,Z2663⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4726,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨Z2159,Z6731,Z2159,Z2159⟩,⟨(R u121 Z2935 121),(R Z7606 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),Z6942,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R Z7818 u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z676,Z4380,Z676,Z676⟩,⟨(R u94 Z1482 94),Z5071,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u121 Z2525 121),(R Z7209 u110 110),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3297⟩,⟨⟨Z816,(R Z4576 u120 120),Z816,Z816⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5853 u120 120),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2689,Z7392,Z2689,Z2689⟩,Z3545⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3882,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u86 Z1133 86),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2214,(R Z6800 u110 110),Z2214,Z2214⟩,⟨(R u57 Z2951 57),Z7671,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z560,Z4136,Z560,Z560⟩,⟨(R u27 Z1364 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6999 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u94 Z714 94),Z4448,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5179 u120 120),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2593 u98 98),(R (R Z7252 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3325⟩,⟨⟨(R Z906 u22 22),Z4612,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1838,Z6202,Z1838,Z1838⟩,⟨Z2764,(R (R Z7448 u34 34) u98 98),Z2764,Z2764⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z4626,Z924,Z924⟩,⟨Z1854,(R (R Z6362 u34 34) u98 98),Z1854,Z1854⟩,⟨Z2806,Z7457,Z2806,Z2806⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3976 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 (R u86 Z1138 86) 94),(R (R Z4752 u8 8) u72 72),(R u94 (R u86 Z1138 86) 94),(R u94 (R u86 Z1138 86) 94)⟩,⟨Z2222,(R Z6823 u110 110),Z2222,Z2222⟩,⟨(R u57 Z2956 57),Z7682,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z580,Z4154,Z580,Z580⟩,⟨(R u27 Z1377 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,(R Z7023 u110 110),Z2415,Z2415⟩,(R u94 Z3202 94)⟩,⟨⟨Z728,Z4458,Z728,Z728⟩,⟨(R u27 Z1554 27),Z5190,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2623,(R Z7259 u110 110),Z2623,Z2623⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4668,Z999,Z999⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z6550 u34 34) u98 98),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7526 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4012 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1188,(R (R Z4773 u8 8) u72 72),Z1188,Z1188⟩,⟨Z2248,(R Z6871 u110 110),Z2248,Z2248⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7748 u34 34) u98 98) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z607,Z4234,Z607,Z607⟩,⟨Z1394,(R (R Z4901 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2442,Z7113,Z2442,Z2442⟩,Z3262⟩,⟨⟨Z772,Z4516,Z772,Z772⟩,⟨(R u91 Z1598 91),Z5402,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2652,(R (R Z7310 u34 34) u98 98),Z2652,Z2652⟩,Z3413⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3818,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1031,Z4704,Z1031,Z1031⟩,⟨(R u121 Z2096 121),(R Z6660 u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2880,Z7575,Z2880,Z2880⟩⟩,⟨⟨Z480,(R (R Z4044 u8 8) u72 72),Z480,Z480⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4796 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2265,Z6920,Z2265,Z2265⟩,⟨Z3096,(R (R Z7765 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z657,Z4288,Z657,Z657⟩,⟨(R u91 Z1427 91),Z5005,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2471,Z7189,Z2471,Z2471⟩,Z3278⟩,⟨⟨(R Z799 u8 8),Z4548,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1647 94),Z5737,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2670,(R (R Z7357 u34 34) u98 98),Z2670,Z2670⟩,Z3491⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨Z1094,(R (R Z4734 u8 8) u72 72),Z1094,Z1094⟩,⟨(R (R Z2169 u98 98) u110 110),(R (R Z6754 u34 34) u98 98),(R (R Z2169 u98 98) u110 110),(R (R Z2169 u98 98) u110 110)⟩,⟨(R u121 Z2940 121),(R (R Z7644 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4104,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1321,(R (R Z4852 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2342,Z6973,Z2342,Z2342⟩,⟨(R u121 Z3142 121),(R Z7833 u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z686,Z4410,Z686,Z686⟩,⟨(R u94 Z1529 94),Z5085,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2554,(R (R Z7217 u34 34) u98 98),Z2554,Z2554⟩,Z3309⟩,⟨⟨(R Z827 u72 72),Z4588,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1814 u103 103),(R Z5870 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2729 101),Z7411,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3647,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z941 27),(R Z4636 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1864,(R (R Z6410 u34 34) u98 98),Z1864,Z1864⟩,⟨Z2824,(R Z7474 u110 110),Z2824,Z2824⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z3984 u8 8) u72 72),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u86 Z1144 86),(R (R Z4758 u8 8) u72 72),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2227,(R (R Z6840 u34 34) u98 98),Z2227,Z2227⟩,⟨(R u121 Z2976 121),(R (R Z7736 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z590,Z4172,Z590,Z590⟩,⟨(R u91 Z1381 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,Z7032,Z2427,Z2427⟩,Z3233⟩,⟨⟨Z752,Z4466,Z752,Z752⟩,⟨(R u27 Z1565 27),Z5367,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2632,Z7275,Z2632,Z2632⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z4678 u120 120),Z1008,Z1008⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z6558 u34 34) u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2862,(R (R Z7530 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1194,(R (R Z4781 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2253,Z6878,Z2253,Z2253⟩,⟨Z3052,(R (R Z7752 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z611,Z4244,Z611,Z611⟩,⟨(R u27 Z1398 27),Z4907,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2448,(R (R Z7134 u34 34) u98 98),Z2448,Z2448⟩,Z3266⟩,⟨⟨Z776,Z4524,Z776,Z776⟩,⟨Z1623,(R Z5408 u120 120),Z1623,Z1623⟩,⟨Z2656,Z7320,Z2656,Z2656⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1036,(R Z4712 u120 120),Z1036,Z1036⟩,⟨(R u121 Z2109 121),Z6715,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),(R (R (R Z7591 u34 34) u98 98) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z492,Z4060,Z492,Z492⟩,⟨(R u86 Z1228 86),(R (R Z4817 u8 8) u72 72),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2269,(R Z6926 u110 110),Z2269,Z2269⟩,⟨Z3100,(R Z7776 u110 110),Z3100,Z3100⟩⟩,⟨⟨Z668,(R Z4300 u120 120),Z668,Z668⟩,⟨Z1447,(R Z5043 u120 120),Z1447,Z1447⟩,⟨Z2481,(R Z7196 u110 110),Z2481,Z2481⟩,Z3282⟩,⟨⟨(R Z803 u8 8),Z4556,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5775 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2676,(R Z7364 u110 110),Z2676,Z2676⟩,Z3512⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨(R u94 (R u86 Z1126 86) 94),(R (R Z4739 u8 8) u72 72),(R u94 (R u86 Z1126 86) 94),(R u94 (R u86 Z1126 86) 94)⟩,⟨Z2193,Z6762,Z2193,Z2193⟩,⟨(R u121 Z2944 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4112,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1345 94),(R (R Z4858 u8 8) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2382,(R (R Z6992 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u121 Z3150 121),(R Z7838 u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4426,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1536 94),Z5145,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2578,(R (R Z7228 u34 34) u98 98),Z2578,Z2578⟩,(R Z3315 u120 120)⟩,⟨⟨(R u1 Z842 1),Z4596,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1824,(R (R Z5992 u34 34) u98 98),Z1824,Z1824⟩,⟨(R u101 Z2738 101),Z7420,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4646,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1868 u98 98),(R (R Z6534 u34 34) u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2831 u39 39),(R Z7495 u110 110),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z300,(R (R Z3996 u8 8) u72 72),Z300,Z300⟩,⟨Z1158,(R (R Z4762 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2232,(R (R Z6844 u34 34) u98 98),Z2232,Z2232⟩,⟨(R u121 Z2980 121),(R (R Z7740 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z596,Z4184,Z596,Z596⟩,⟨(R u91 Z1385 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),Z7049,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3241⟩,⟨⟨Z759,Z4478,Z759,Z759⟩,⟨(R u91 Z1584 91),Z5382,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2644,Z7283,Z2644,Z2644⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1015,Z4686,Z1015,Z1015⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z6566 u34 34) u98 98),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2866,Z7549,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4028 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1198,(R (R Z4788 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2257,Z6905,Z2257,Z2257⟩,⟨Z3075,(R (R (R Z7756 u34 34) u98 98) u110 110),Z3075,Z3075⟩⟩,⟨⟨Z615,Z4262,Z615,Z615⟩,⟨(R u27 Z1403 27),(R Z4917 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2454,Z7141,Z2454,Z2454⟩,Z3270⟩,⟨⟨Z781,Z4532,Z781,Z781⟩,⟨(R Z1629 u30 30),Z5416,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2660,(R (R Z7333 u34 34) u98 98),Z2660,Z2660⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1041,(R Z4720 u120 120),Z1041,Z1041⟩,⟨Z2140,(R Z6725 u110 110),Z2140,Z2140⟩,⟨(R u121 Z2932 121),(R (R Z7595 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z503,Z4080,Z503,Z503⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4829 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2274,Z6932,Z2274,Z2274⟩,⟨Z3105,Z7788,Z3105,Z3105⟩⟩,⟨⟨Z672,Z4312,Z672,Z672⟩,⟨(R Z1469 u30 30),Z5066,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2488,Z7200,Z2488,Z2488⟩,Z3293⟩,⟨⟨Z809,Z4566,Z809,Z809⟩,⟨Z1773,Z5850,Z1773,Z1773⟩,⟨Z2683,(R Z7383 u110 110),Z2683,Z2683⟩,Z3522⟩⟩,⟨⟨⟨Z181,Z3879,Z181,Z181⟩,⟨(R u94 (R u86 Z1130 86) 94),(R (R Z4743 u8 8) u72 72),(R u94 (R u86 Z1130 86) 94),(R u94 (R u86 Z1130 86) 94)⟩,⟨Z2201,(R (R Z6783 u34 34) u98 98),Z2201,Z2201⟩,⟨(R u57 Z2948 57),(R Z7654 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4122,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1353,(R (R Z4866 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2401,(R (R Z6996 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3175,Z7846,Z3175,Z3175⟩⟩,⟨⟨Z708,Z4438,Z708,Z708⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5176,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2590 u98 98),(R (R Z7249 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3320⟩,⟨⟨Z883,(R Z4606 u120 120),Z883,Z883⟩,⟨Z1828,(R (R Z6132 u34 34) u98 98),Z1828,Z1828⟩,⟨(R u101 Z2746 101),(R (R Z7445 u34 34) u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R Z4660 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),(R (R Z6542 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2850,(R (R Z7522 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4004 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1182,(R (R Z4767 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2239,Z6852,Z2239,Z2239⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7744 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z603,Z4214,Z603,Z603⟩,⟨(R u91 Z1390 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2437,(R (R Z7097 u34 34) u98 98),Z2437,Z2437⟩,Z3257⟩,⟨⟨Z766,(R Z4500 u120 120),Z766,Z766⟩,⟨(R u91 Z1591 91),Z5390,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2648,(R Z7301 u110 110),Z2648,Z2648⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,(R Z4694 u120 120),Z1027,Z1027⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z6630 u110 110),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2872,Z7565,Z2872,Z2872⟩⟩,⟨⟨Z471,(R (R (R Z4036 u8 8) u72 72) u120 120),Z471,Z471⟩,⟨Z1206,(R (R Z4792 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2261,Z6912,Z2261,Z2261⟩,⟨Z3091,(R (R Z7760 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z621,Z4274,Z621,Z621⟩,⟨(R u91 Z1423 91),Z4944,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2467,(R Z7182 u110 110),Z2467,Z2467⟩,Z3274⟩,⟨⟨Z789,(R Z4540 u120 120),Z789,Z789⟩,⟨(R u94 Z1635 94),Z5570,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2664,(R (R Z7353 u34 34) u98 98),Z2664,Z2664⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1069 86),Z4728,(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨(R (R Z2164 u98 98) u110 110),(R Z6742 u110 110),(R (R Z2164 u98 98) u110 110),(R (R Z2164 u98 98) u110 110)⟩,⟨(R u121 Z2936 121),(R Z7620 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z509,Z4090,Z509,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4840 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z6949 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R Z7819 u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z678,Z4386,Z678,Z678⟩,⟨(R u94 Z1483 94),Z5079,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2529 121),Z7211,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3300⟩,⟨⟨Z819,Z4578,Z819,Z819⟩,⟨Z1801,Z5854,Z1801,Z1801⟩,⟨Z2693,Z7394,Z2693,Z2693⟩,Z3546⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3883,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u86 Z1134 86),(R (R Z4748 u8 8) u72 72),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2217,Z6802,Z2217,Z2217⟩,⟨(R u57 Z2952 57),(R Z7674 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,⟨(R u27 Z1365 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2409,(R (R Z7000 u34 34) u98 98),Z2409,Z2409⟩,(R u94 Z3188 94)⟩,⟨⟨(R Z719 u110 110),Z4450,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u94 Z1545 94),Z5180,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2594,(R (R Z7253 u34 34) u98 98),Z2594,Z2594⟩,Z3326⟩,⟨⟨(R u86 Z910 86),Z4614,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨Z1849,(R (R Z6310 u34 34) u98 98),Z1849,Z1849⟩,⟨(R u86 Z2786 86),(R (R Z7449 u34 34) u98 98),(R u86 Z2786 86),(R u86 Z2786 86)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z927 86),Z4630,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1861,(R (R Z6364 u34 34) u98 98),Z1861,Z1861⟩,⟨Z2811,(R Z7468 u110 110),Z2811,Z2811⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3978 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u94 (R u86 Z1139 86) 94),(R (R Z4754 u8 8) u72 72),(R u94 (R u86 Z1139 86) 94),(R u94 (R u86 Z1139 86) 94)⟩,⟨Z2223,Z6824,Z2223,Z2223⟩,⟨(R u121 Z2973 121),(R (R Z7733 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z583,Z4156,Z583,Z583⟩,⟨(R u91 Z1378 91),(R (R Z4877 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,(R Z7025 u110 110),Z2418,Z2418⟩,(R Z3205 u110 110)⟩,⟨⟨Z729,Z4460,Z729,Z729⟩,⟨(R u27 Z1558 27),Z5191,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,Z7262,Z2626,Z2626⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4670,Z1001,Z1001⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z6552 u34 34) u98 98),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R Z2858 u103 103),(R (R Z7527 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4014 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1189,(R (R Z4775 u8 8) u72 72),Z1189,Z1189⟩,⟨Z2250,(R Z6872 u110 110),Z2250,Z2250⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7749 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z608,(R Z4238 u120 120),Z608,Z608⟩,⟨(R u27 Z1395 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2444,(R (R (R Z7131 u34 34) u98 98) u110 110),Z2444,Z2444⟩,Z3263⟩,⟨⟨Z773,Z4518,Z773,Z773⟩,⟨Z1606,Z5403,Z1606,Z1606⟩,⟨Z2653,Z7311,Z2653,Z2653⟩,Z3415⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1032,Z4706,Z1032,Z1032⟩,⟨(R u121 Z2100 121),Z6698,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2881,(R (R Z7588 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z481,(R (R Z4046 u8 8) u72 72),Z481,Z481⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4797 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2266,(R (R Z6922 u34 34) u98 98),Z2266,Z2266⟩,⟨Z3097,(R (R Z7766 u34 34) u98 98),Z3097,Z3097⟩⟩,⟨⟨Z660,Z4292,Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z5008 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2478,Z7190,Z2478,Z2478⟩,Z3279⟩,⟨⟨Z800,Z4550,Z800,Z800⟩,⟨(R u94 Z1648 94),(R Z5747 u120 120),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2672,(R (R Z7358 u34 34) u98 98),Z2672,Z2672⟩,Z3495⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3863,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u94 (R u86 Z1123 86) 94),(R (R Z4735 u8 8) u72 72),(R u94 (R u86 Z1123 86) 94),(R u94 (R u86 Z1123 86) 94)⟩,⟨Z2170,(R Z6758 u110 110),Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R (R Z7645 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4106 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1329 u30 30),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2345,(R Z6976 u110 110),Z2345,Z2345⟩,⟨(R u121 Z3143 121),(R Z7834 u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z689,Z4412,Z689,Z689⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5106,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R Z2562 u34 34),(R Z7221 u110 110),(R Z2562 u34 34),(R Z2562 u34 34)⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z828 u72 72),Z4590,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1817 u103 103),(R Z5871 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2732 101),(R (R Z7413 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4638,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1865 u98 98),(R (R Z6412 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z7475 u110 110),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z247,(R (R Z3986 u8 8) u72 72),Z247,Z247⟩,⟨Z1148,(R (R Z4759 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2229,(R (R Z6841 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u121 Z2977 121),(R (R Z7737 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z592,(R Z4176 u120 120),Z592,Z592⟩,⟨(R u91 Z1382 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2429 u103 103),Z7033,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3234⟩,⟨⟨Z754,Z4468,Z754,Z754⟩,⟨(R u27 Z1566 27),Z5376,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,Z7276,Z2639,Z2639⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1012,(R Z4680 u120 120),Z1012,Z1012⟩,⟨Z2011,(R (R Z6560 u34 34) u98 98),Z2011,Z2011⟩,⟨Z2863,(R Z7533 u110 110),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4022 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1195,(R (R Z4785 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2254,(R (R Z6891 u34 34) u98 98),Z2254,Z2254⟩,⟨Z3069,(R (R Z7753 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨Z612,Z4246,Z612,Z612⟩,⟨(R u27 Z1399 27),Z4910,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2449,(R (R Z7135 u34 34) u98 98),Z2449,Z2449⟩,Z3267⟩,⟨⟨Z777,Z4526,Z777,Z777⟩,⟨Z1626,Z5409,Z1626,Z1626⟩,⟨Z2657,(R (R Z7322 u34 34) u98 98),Z2657,Z2657⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R Z4714 u120 120),Z1037,Z1037⟩,⟨Z2112,Z6716,Z2112,Z2112⟩,⟨(R u57 Z2929 57),(R (R Z7592 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,⟨(R u86 Z1229 86),(R (R Z4819 u8 8) u72 72),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2270,Z6927,Z2270,Z2270⟩,⟨Z3101,(R Z7782 u110 110),Z3101,Z3101⟩⟩,⟨⟨Z669,Z4304,Z669,Z669⟩,⟨Z1461,(R Z5052 u120 120),Z1461,Z1461⟩,⟨(R Z2483 u110 110),Z7197,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3283⟩,⟨⟨Z804,Z4558,Z804,Z804⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5776,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2677,Z7366,Z2677,Z2677⟩,Z3517⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3873,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 Z1127 86),(R (R Z4740 u8 8) u72 72),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2194,Z6767,Z2194,Z2194⟩,⟨(R u121 Z2945 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4114,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1347,(R (R Z4859 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2388,(R (R Z6993 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3155,(R Z7840 u110 110),Z3155,Z3155⟩⟩,⟨⟨Z702,Z4428,Z702,Z702⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5147,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2580,(R Z7232 u110 110),Z2580,Z2580⟩,(R Z3316 u120 120)⟩,⟨⟨(R u65 Z859 65),Z4598,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1825,(R (R Z6062 u34 34) u98 98),Z1825,Z1825⟩,⟨(R u101 Z2740 101),(R (R Z7424 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4650,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1898 101),(R (R Z6536 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2832 u39 39) u53 53),(R (R Z7502 u34 34) u98 98),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z3998 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1164,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1164,Z1164⟩,⟨Z2233,(R (R Z6845 u34 34) u98 98),Z2233,Z2233⟩,⟨(R u121 Z2981 121),(R (R Z7741 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z598,Z4190,Z598,Z598⟩,⟨(R u91 Z1387 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),Z7056,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3245⟩,⟨⟨Z761,Z4482,Z761,Z761⟩,⟨(R u91 Z1585 91),Z5383,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2645,Z7284,Z2645,Z2645⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1021,Z4688,Z1021,Z1021⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6568 u34 34) u98 98),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2868,(R Z7553 u110 110),Z2868,Z2868⟩⟩,⟨⟨Z455,(R (R Z4030 u8 8) u72 72),Z455,Z455⟩,⟨Z1199,(R (R Z4789 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2258,(R (R Z6907 u34 34) u98 98),Z2258,Z2258⟩,⟨Z3076,(R (R (R Z7757 u34 34) u98 98) u110 110),Z3076,Z3076⟩⟩,⟨⟨Z616,Z4264,Z616,Z616⟩,⟨(R u27 Z1404 27),Z4928,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R Z7152 u110 110),Z2455,Z2455⟩,Z3271⟩,⟨⟨Z783,Z4534,Z783,Z783⟩,⟨(R Z1630 u30 30),Z5417,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2661,(R Z7337 u110 110),Z2661,Z2661⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z4722,Z1042,Z1042⟩,⟨(R Z2141 u34 34),Z6727,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u121 Z2933 121),(R (R Z7596 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4830 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z6936 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z7791,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z673,Z4376,Z673,Z673⟩,⟨(R Z1470 u30 30),(R Z5069 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2490 57),Z7203,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3294⟩,⟨⟨Z810,Z4570,Z810,Z810⟩,⟨(R (R Z1786 u33 33) u39 39),Z5851,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2687,(R Z7384 u110 110),Z2687,Z2687⟩,Z3524⟩⟩,⟨⟨⟨Z183,Z3880,Z183,Z183⟩,⟨(R u86 Z1131 86),(R (R Z4744 u8 8) u72 72),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2205,(R Z6787 u110 110),Z2205,Z2205⟩,⟨(R u57 Z2949 57),Z7665,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4124,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1357,(R (R Z4867 u8 8) u72 72),Z1357,Z1357⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z6997 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R Z3180 u30 30),Z7847,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u94 Z709 94),Z4442,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1542 94),Z5177,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2591 u98 98),(R (R Z7250 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3321⟩,⟨⟨Z898,(R Z4608 u120 120),Z898,Z898⟩,⟨Z1836,(R (R Z6194 u34 34) u98 98),Z1836,Z1836⟩,⟨Z2748,(R (R Z7446 u34 34) u98 98),Z2748,Z2748⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4662,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),(R (R Z6544 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7523 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z343,(R (R Z4006 u8 8) u72 72),Z343,Z343⟩,⟨Z1184,(R (R Z4768 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2242,Z6853,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7745 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z604,Z4218,Z604,Z604⟩,⟨(R u91 Z1391 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2438,(R Z7101 u110 110),Z2438,Z2438⟩,Z3258⟩,⟨⟨Z768,Z4502,Z768,Z768⟩,⟨(R u91 Z1592 91),Z5394,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,Z7303,Z2649,Z2649⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1028,(R Z4696 u120 120),Z1028,Z1028⟩,⟨Z2064,(R Z6632 u110 110),Z2064,Z2064⟩,⟨Z2874,(R (R Z7568 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨Z472,(R (R Z4038 u8 8) u72 72),Z472,Z472⟩,⟨Z1208,(R (R Z4793 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2262,Z6913,Z2262,Z2262⟩,⟨Z3092,(R (R Z7762 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4278,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1424 91),Z4945,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2468,Z7184,Z2468,Z2468⟩,Z3275⟩,⟨⟨Z790,Z4542,Z790,Z790⟩,⟨(R u94 Z1644 94),Z5571,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2665,(R (R Z7354 u34 34) u98 98),Z2665,Z2665⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1070 86),Z4730,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨(R (R Z2165 u98 98) u110 110),Z6748,(R (R Z2165 u98 98) u110 110),(R (R Z2165 u98 98) u110 110)⟩,⟨(R u121 Z2937 121),(R Z7621 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z510,Z4094,Z510,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),Z6959,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R Z7820 u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z680,Z4390,Z680,Z680⟩,⟨Z1487,Z5082,Z1487,Z1487⟩,⟨(R u121 Z2532 121),Z7212,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3302⟩,⟨⟨Z822,Z4582,Z822,Z822⟩,⟨Z1811,(R Z5857 u120 120),Z1811,Z1811⟩,⟨(R Z2694 u120 120),(R (R Z7401 u34 34) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3547⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3884,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u94 (R u86 Z1135 86) 94),(R (R Z4749 u8 8) u72 72),(R u94 (R u86 Z1135 86) 94),(R u94 (R u86 Z1135 86) 94)⟩,⟨Z2219,(R Z6812 u110 110),Z2219,Z2219⟩,⟨(R u57 Z2953 57),(R Z7675 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z570,Z4146,Z570,Z570⟩,⟨(R u27 Z1369 27),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2411,(R Z7003 u110 110),Z2411,Z2411⟩,(R u94 Z3193 94)⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5183 u120 120),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2600,(R (R Z7254 u34 34) u98 98),Z2600,Z2600⟩,Z3331⟩,⟨⟨(R u86 Z920 86),Z4616,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1850,(R (R Z6312 u34 34) u98 98),Z1850,Z1850⟩,⟨(R u86 Z2788 86),(R (R Z7450 u34 34) u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25732 ok25732)

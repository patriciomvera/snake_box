import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s43209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 1818718) (lf 57349)) (node (lf 122608365592719) (lf 963877533110681628) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 8412580075608140677150) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424664186958) (lf 96766553096206) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 9740205152083657170950) (lf 3408153) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125906229502117) (lf 1117002671837872200) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 6493893499862860808200) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 8707655917696434176020) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7822122132367603810436) (lf 3227975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 59926403915789) (lf 136350046027806) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 9445615746041636225032) (lf 14295916691) (lf 14295916691)) (node (lf 61030076833839) (lf 8781532969282489057306) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 8486511163792654336024) (lf 1482805) (lf 1482805)) (node (lf 1008923978503880856) (lf 8191147079233580695564) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2039929) (lf 120957285662756) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597575) (lf 141304358969585) (lf 8707863109667572662340) (lf 1597575)) (node (lf 10625756950164884652056) (lf 1008913530189774888) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664705568800) (lf 1080989266438029356) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6510338141) (lf 107761669537806) (lf 6510338141) (lf 6510338141))) (node (node (lf 1206980094170578948) (lf 3457315) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745435815) (lf 1026943873429831776) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 81372987424776) (lf 1695949) (lf 1695949)) (node (lf 130857387704518) (lf 8117459186528457113620) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 14429642899) (lf 3473749) (lf 14429642899) (lf 14429642899)) (node (lf 61027123601455) (lf 109962840309806) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330785989) (lf 129751499767816) (lf 121510330785989) (lf 121510330785989)) (node (lf 8855513644349823500462) (lf 8781713113267584204826) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10478164982626875818004) (lf 3359103) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564857) (lf 6862963500321660567580) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 8191246158425383026700) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 120957285662756) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 9463472261) (lf 9482770504547611443392) (lf 129755660517446) (lf 9463472261)) (node (lf 1008911880453079192) (lf 878307492533633076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 9150611991234194735176) (lf 581699) (lf 581699)) (node (lf 141302345490593) (lf 140747018862606) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 113261375897743) (lf 3326257) (lf 113261375897743) (lf 113261375897743)) (node (lf 31339370061833) (lf 136355549569144) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480269) (lf 8117288043145546956808) (lf 15906480269) (lf 15906480269)) (node (lf 16040943843) (lf 8781713109969049321492) (lf 16040943843) (lf 16040943843))) (node (node (lf 10330428896601853558792) (lf 3293535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11745419407) (lf 125357211287616) (lf 11745419407) (lf 11745419407)) (node (lf 1540282755446358038) (lf 6493920523659648335884) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1007699) (lf 130852622024736) (lf 1007699) (lf 1007699))) (node (node (lf 990878240020267148) (lf 13423370312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120639529) (lf 8412553052910864777244) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 9445804899425009385484) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768237) (lf 8117450194722365145136) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 8781713150650979549278) (lf 2617368583)) (node (lf 55528894308389) (lf 900827140743299136) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 5682227753418909384712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 8707583860102396117012) (lf 15504007331) (lf 15504007331))) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 828759099802157192) (lf 116558702215196) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16040845519) (lf 8191147077034557440008) (lf 16040845519) (lf 16040845519)) (node (lf 132507057823949) (lf 7231916395095520575514) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805780617) (lf 3539303) (lf 10805780617) (lf 10805780617)) (node (lf 1369129474381414440) (lf 16107880534) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950551) (lf 8117288045344570212364) (lf 16711950551) (lf 16711950551)) (node (lf 8389566549) (lf 9445732852826087604256) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550765582) (lf 878304192119652376) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1414197357364863002) (lf 9371954881531346681884) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 139103053717661) (lf 87970459942926) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093889002893577273406) (lf 129754184122416) (lf 14093889002893577273406) (lf 14093889002893577273406))))) (node (node (node (node (lf 90119) (lf 70927023611969) (lf 1949806) (lf 90119)) (node (lf 8191210140627843104910) (lf 1116999920441557020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 1144046257351671838) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862871) (lf 96766553096206) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 110512261111941) (lf 3195163) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526040113757855906) (lf 1008922877850550356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899512329) (lf 8117206978352254140424) (lf 4899512329) (lf 4899512329)) (node (lf 1099008066820260004) (lf 120956211920916) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11611185293) (lf 102265856147496) (lf 11611185293) (lf 11611185293)) (node (lf 8043744303020015894674) (lf 8707754990291166740488) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503516619794991923246) (lf 108861986488346) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 981886983952621714) (lf 3424633) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973625493) (lf 1135039057694261272) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867118911640) (lf 108861046964236) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 206716776947768) (lf 130852890460196) (lf 206716776947768) (lf 206716776947768)))) (node (node (node (lf 873787397950718084) (lf 141304224751857) (lf 130855037943876) (lf 873787397950718084)) (node (lf 88521357631641) (lf 1135014319756378152) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744801) (lf 8412616113201252728878) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510338081) (lf 8117459183229922230286) (lf 6510338081) (lf 6510338081))) (node (node (lf 94568470126724) (lf 3375401) (lf 94568470126724) (lf 94568470126724)) (node (lf 15503515811) (lf 131956429316192) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 6493947543058389352456) (lf 1695939) (lf 1695939)) (node (lf 1071983720075411622) (lf 9445624759837960749076) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11142112670088899641358) (lf 16107552814) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832803989) (lf 5903597691702104670220) (lf 14832803989) (lf 14832803989)) (node (lf 141303419363565) (lf 8191093047033168429088) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506840682651) (lf 3473791) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564823) (lf 9150359765465805717532) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 9445624755439914237964) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 8707863092075386617892) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 122060555403356) (lf 10000375941)) (node (lf 11208532131) (lf 1008913530995081268) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 1144046261109768278) (lf 1859779) (lf 1859779)) (node (lf 17248821409) (lf 6051225691885624573972) (lf 17248821409) (lf 17248821409))) (node (node (lf 5570207763) (lf 3506485) (lf 5570207763) (lf 5570207763)) (node (lf 97318121824421) (lf 1144050657881211000) (lf 97318121824421) (lf 97318121824421)) (node (lf 778319) (lf 9445453616455050592264) (lf 778319) (lf 778319)) (node (lf 2056427) (lf 8117288053041151606810) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 3440993) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452239) (lf 139650862661696) (lf 16040452239) (lf 16040452239)) (node (lf 14430134471) (lf 8117234002149041668108) (lf 14430134471) (lf 14430134471)) (node (lf 2007267) (lf 107762877497376) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 15033983072) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 8265096193911231774748) (lf 12416622745) (lf 12416622745)) (node (lf 12839366271999406669852) (lf 7231790287708884205582) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 8781532981377116962864) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 140753461313646) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 1026927930309902400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687883271) (lf 7231754255613330292744) (lf 56630687883271) (lf 56630687883271)) (node (lf 59930162520101) (lf 7231862348601457147924) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 83417800140907063963435012) (lf 3440961) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550774947) (lf 16107405340) (lf 12550774947) (lf 12550774947)) (node (lf 6510207049) (lf 107761266884616) (lf 6510207049) (lf 6510207049)) (node (lf 132507057627309) (lf 8781442897289941483546) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 138553498501216) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868569) (lf 6493992581253686394892) (lf 16711868569) (lf 16711868569)) (node (lf 7852433461) (lf 8781713116566119088160) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326811) (lf 1008913529116033048) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 1117024659453181980) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811278492) (lf 87970459942926) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358887647) (lf 120959433146436) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 548883) (lf 70926620958785) (lf 108864805060676) (lf 548883)) (node (lf 18144022470681) (lf 1008913529518686238) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 1144046258022760488) (lf 17114325151) (lf 17114325151)) (node (lf 140202699579551) (lf 108861181181966) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 900812293645844612) (lf 3490077) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512009) (lf 9445372551661757775880) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 130851816718356) (lf 1892455) (lf 1892455))) (node (node (lf 5838675991) (lf 3178833) (lf 5838675991) (lf 5838675991)) (node (lf 130304007577765) (lf 125355600674856) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995510293) (lf 120955406614536) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 8707854079378573721626) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129505521691) (lf 3539321) (lf 51129505521691) (lf 51129505521691)) (node (lf 134152768102548) (lf 8264852999531353325596) (lf 134152768102548) (lf 134152768102548)) (node (lf 8255152219) (lf 130851279847436) (lf 8255152219) (lf 8255152219)) (node (lf 140754200461496) (lf 107763145932836) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 2483101701) (lf 141304224555201) (lf 8191345269503022563398) (lf 2483101701)) (node (lf 123708011454623) (lf 1026927928967725100) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 1144046258828066868) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010313249) (lf 120955809267726) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 918828892453707908) (lf 3408175) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486285992611741450374) (lf 1035953271707844708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 8117261021547782684680) (lf 1925315) (lf 1925315)) (node (lf 8255283307) (lf 8781641052375011262484) (lf 8255283307) (lf 8255283307))) (node (node (lf 18143619768329) (lf 3490139) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 7305550241306580729868) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753663541484) (lf 8117360113933724549152) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 88521223348365) (lf 13087506460) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543157) (lf 7822203199355556839452) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 8781641047976964751372) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 140748495257636) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 129757136912476) (lf 13221666949)) (node (lf 1859747) (lf 1135014320561684532) (lf 1859747) (lf 1859747)) (node (lf 11953868501719538221060) (lf 1144046261780856928) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181475939) (lf 7305604288900155785236) (lf 7181475939) (lf 7181475939))) (node (node (lf 10403094675) (lf 3424567) (lf 10403094675) (lf 10403094675)) (node (lf 97318121808009) (lf 86871887822876) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 7305649318299359805448) (lf 7449731143) (lf 7449731143)) (node (lf 68726792429613) (lf 90170288537626) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893321) (lf 3391845) (lf 10268893321) (lf 10268893321)) (node (lf 1450033) (lf 16107765832) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 6051225687487578062860) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 8191345248612301635616) (lf 1859795) (lf 1859795))) (node (node (lf 52231030448159) (lf 1966147) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711688377) (lf 9298113862040845713436) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 8707529813608332689422) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 8707755012281399296048) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13355835527) (lf 3293455) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499043) (lf 1135014321366990912) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 76974940848136) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 90169885884436) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 99516071190675) (lf 3178821) (lf 99516071190675) (lf 99516071190675)) (node (lf 128654538801314) (lf 92369580261406) (lf 128654538801314) (lf 128654538801314)) (node (lf 22549364814) (lf 1114120) (lf 22549364814) (lf 22549364814)) (node (lf 9298240007368016167116) (lf 1261594) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590957988797898440714) (lf 3211631) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132504104607917) (lf 16108011622) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711852233) (lf 8117306059743079727116) (lf 16711852233) (lf 16711852233)) (node (lf 16712114357) (lf 8117360116132747804708) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326799) (lf 1135014318682636312) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 9372062967922403770396) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701915) (lf 90169483231246) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 140750642741316) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 120959433146436) (lf 1335429)) (node (lf 35736342732825) (lf 878300894658461736) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953509409) (lf 9371909854331165917228) (lf 35737953509409) (lf 35737953509409)) (node (lf 9371954918371161129118) (lf 130851414065166) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 106507) (lf 3211553) (lf 106507) (lf 106507)) (node (lf 6912548903) (lf 131955758227542) (lf 6912548903) (lf 6912548903)) (node (lf 876623) (lf 7231790284410349322248) (lf 876623) (lf 876623)) (node (lf 1612349146651181094) (lf 107762072190996) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 10671562903) (lf 3293521) (lf 10671562903) (lf 10671562903)) (node (lf 1433647) (lf 139649252048936) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 122054918258696) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140203773452463) (lf 8781650062872800903194) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 3391869) (lf 18143888187405) (lf 18143888187405)) (node (lf 466967) (lf 9371657643955939688476) (lf 466967) (lf 466967)) (node (lf 6376087579) (lf 107761535320076) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 108862657576996) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 9482770506747171700960) (lf 122059079008326) (lf 4630618117)) (node (lf 864779649745649816) (lf 1026927929101942830) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1153027620231053472) (lf 1117024661869101120) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490653) (lf 8781650056275731136526) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 9961593105864873598986) (lf 3522863) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26940786663433) (lf 1144039662764933220) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480325) (lf 8781343808202534502408) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 9445732846229017837588) (lf 16040960235) (lf 16040960235))) (node (node (lf 31338296188937) (lf 3342685) (lf 31338296188937) (lf 31338296188937)) (node (lf 131403519221927) (lf 139650460008506) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 8781289767206029213708) (lf 1761367) (lf 1761367)) (node (lf 140753663525040) (lf 108862389141536) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 720662262378037388) (lf 13087653934) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362543145) (lf 9150368772665060474908) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057755) (lf 9445732841830971326476) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 1441840) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 9445804943405474496604) (lf 1006706695)) (node (lf 55528357404707) (lf 963877535123947578) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377215173) (lf 1144050660901109880) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 87970862596116) (lf 15504023779) (lf 15504023779))) (node (node (lf 945840594210685075) (lf 3359035) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 828759099802173604) (lf 98966515908636) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731087) (lf 8781388844198808289288) (lf 7449731087) (lf 7449731087)) (node (lf 1639378441399468076) (lf 8191093043734633545754) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 101715094446217) (lf 3408231) (lf 101715094446217) (lf 101715094446217)) (node (lf 11215908654132681343016) (lf 123159530176596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150857) (lf 84671790792716) (lf 14430150857) (lf 14430150857)) (node (lf 8121131109) (lf 9445723845626832846880) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915343) (lf 17047249022) (lf 52228882915343) (lf 52228882915343)) (node (lf 9150449853405299277976) (lf 8412724189696705167388) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 8117261024846317568014) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 8707854091473201627184) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 1008916280780783688) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 5460875831733246869512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681093) (lf 7305703368091958116372) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 99516071190661) (lf 3293509) (lf 99516071190661) (lf 99516071190661)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 8191237149027105013768) (lf 6107619411) (lf 6107619411)) (node (lf 9298226494919463764140) (lf 8117450182627737239578) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080961229026328744) (lf 138555109113976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101141145) (lf 96766418878476) (lf 15101141145) (lf 15101141145)) (node (lf 16443547861) (lf 8781442902787499622436) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 878300893853155356) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 8264916051025648255006) (lf 4228243487) (lf 4228243487)) (node (lf 69825498701855) (lf 8191093037137563779086) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153061708313116862) (lf 130855172161606) (lf 1153061708313116862) (lf 1153061708313116862)))))) (node (node (node (node (node (lf 90117) (lf 70927023841345) (lf 129757271130206) (lf 90117)) (node (lf 7010483411371519295630) (lf 1008913529384468508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575583) (lf 1080969474288910366) (lf 12953575583) (lf 12953575583)) (node (lf 105784551419033653416149022) (lf 7231916388498450808846) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9740205152083657170948) (lf 3490073) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125905692565637) (lf 1135017070347386952) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 78074452492296) (lf 4899528773) (lf 4899528773)) (node (lf 130307497435301) (lf 8781442893991406600212) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230220957885309074) (lf 3342663) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879686309) (lf 138549069316126) (lf 11879686309) (lf 11879686309)) (node (lf 14698602707) (lf 8117459179931387346952) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324271) (lf 9445615755937240875034) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387172460663054372) (lf 1080987066072563736) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1117015867253227672) (lf 96766418878476) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 206716776947828) (lf 122056797306916) (lf 206716776947828) (lf 206716776947828)))) (node (node (node (lf 1335443) (lf 141304358969537) (lf 8781650085962545086532) (lf 1335443)) (node (lf 10625756967207516225564) (lf 1026927928699289640) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268019740704) (lf 1117024660526923820) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329693) (lf 8707745986390446866446) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1206988890263601156) (lf 3522851) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766215) (lf 1035951072684589152) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 8707529810309797806088) (lf 1679555) (lf 1679555)) (node (lf 130857387704486) (lf 108861583835156) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10671546503) (lf 3490133) (lf 10671546503) (lf 10671546503)) (node (lf 61026184060943) (lf 116559910174766) (lf 61026184060943) (lf 61026184060943)) (node (lf 117112149942421) (lf 130851011411976) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762365821102) (lf 9445804907121590779930) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10478164982626875817996) (lf 3383707) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1515687) (lf 7822194192156302082076) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 108861046964236) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 8707854084876131860516) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 9482761497348356702400) (lf 130855172161606) (lf 10000343173)) (node (lf 1008911880453062808) (lf 900827139937992756) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1614019) (lf 1135039060915486792) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 8781713106670514438158) (lf 17248821469) (lf 17248821469))) (node (node (lf 927837191354310790) (lf 3375413) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 10920724719606218145828) (lf 138554572824700) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1062970472097415308) (lf 87970057289736) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846282987) (lf 9445804903823055896596) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330428900450345598984) (lf 3318163) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452263) (lf 16107700288) (lf 16040452263) (lf 16040452263)) (node (lf 1540278906820018198) (lf 81373255860236) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 811091) (lf 7305793446681575456800) (lf 811091) (lf 811091))) (node (node (lf 990879889489035404) (lf 14228676692) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8120639513) (lf 9150422815860589019164) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 5682263785514463297550) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768221) (lf 8191237171017337569328) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4764852231) (lf 3260685) (lf 9445804944504986124382) (lf 4764852231)) (node (lf 55528088969221) (lf 954870336271843392) (lf 55528088969221) (lf 55528088969221)) (node (lf 8412670172895966150788) (lf 5903588682303826657288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 8781370836397368541204) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745468579) (lf 117658213859356) (lf 11745468579) (lf 11745468579)) (node (lf 14966972559) (lf 96766150443016) (lf 14966972559) (lf 14966972559)) (node (lf 132507057823917) (lf 8117360110635189665818) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12416458905) (lf 3441003) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526761) (lf 139652339056726) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101255833) (lf 8191075021639542636556) (lf 15101255833) (lf 15101255833)) (node (lf 8389566517) (lf 129753110380576) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615255) (lf 878307490654584856) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 1080989265364287516) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344076) (lf 7231844330904412749838) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358985967) (lf 130853695766576) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 155655) (lf 70926889590881) (lf 2097280) (lf 155655)) (node (lf 8191210140627843072142) (lf 1144021518205829148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 7379472340983537303592) (lf 17114325179) (lf 17114325179)) (node (lf 123710025097375) (lf 8707655914397899292686) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 110512261243017) (lf 3244315) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 1026937276360065108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1477220814650114056) (lf 8190993954647226564616) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1062975421309026468) (lf 122055723565076) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 8781541966586139164680) (lf 1744981) (lf 1744981)) (node (lf 13503584176538449985582) (lf 8707755000186771390490) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 134702322458773) (lf 1144046256949018648) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 120955675049996) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 7305793448880598712356) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1089541) (lf 141304224751809) (lf 140750642741316) (lf 1089541)) (node (lf 106113677910173) (lf 878300894926897196) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 8412616116499787612212) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010329633) (lf 108861181181966) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 112160656171140) (lf 3408169) (lf 112160656171140) (lf 112160656171140)) (node (lf 11745419399) (lf 1117015865977405536) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 84671522357256) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 8191345242015231868948) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3473751) (lf 1253401) (lf 1253401)) (node (lf 11142328850567662002214) (lf 109963242962996) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443416773) (lf 6051171644292049518604) (lf 16443416773) (lf 16443416773)) (node (lf 132507192107185) (lf 90170691190816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86322065875085) (lf 3506559) (lf 86322065875085) (lf 86322065875085)) (node (lf 1368215) (lf 9297933718055750565916) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 8191345237617185357836) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 8781650068370359042084) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 8707863122861712195676) (lf 11074117765)) (node (lf 1351843) (lf 1026927929504596020) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1080989269927690336) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 6493947549655459119124) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5570256915) (lf 3522869) (lf 5570256915) (lf 5570256915)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 909391) (lf 6493992579054663139336) (lf 909391) (lf 909391)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3490145) (lf 10268893333) (lf 10268893333)) (node (lf 131403384938639) (lf 117661166649416) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038151) (lf 8191020978444014092300) (lf 14967038151) (lf 14967038151)) (node (lf 2007251) (lf 8781532972581023940640) (lf 2007251) (lf 2007251))) (node (node (lf 18144022421519) (lf 15302418532) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622837) (lf 8412670146501176623132) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 7305577264003856629774) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 8117459201921619902512) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552483) (lf 1035935129564659776) (lf 95119098552483) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 7305541231908302716936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 55531981545509) (lf 7305649324896429572116) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 83418980732527781374738436) (lf 3473729) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15772115117) (lf 136349911810076) (lf 15772115117) (lf 15772115117)) (node (lf 184724396556360) (lf 108860778528776) (lf 184724396556360) (lf 184724396556360)) (node (lf 139104127590605) (lf 107762474844186) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607919) (lf 139653010145376) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101239497) (lf 90169349013516) (lf 15101239497) (lf 15101239497)) (node (lf 16980582645) (lf 96768029491236) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357582479) (lf 1026927927625547800) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 1135039057962696732) (lf 4362592315) (lf 4362592315)) (node (lf 9298154428528259072156) (lf 8707583856803861233678) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358887615) (lf 1605700) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14167680482238421270592) (lf 8781541999571487998020) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 1026927928028200990) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194702) (lf 120955809267726) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7379454317793297612932) (lf 3440927) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 6051198663690790535176) (lf 13490495625) (lf 13490495625)) (node (lf 61029808365639) (lf 7305793440084505690132) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5838659603) (lf 3211601) (lf 5838659603) (lf 5838659603)) (node (lf 130304007577741) (lf 126455112319016) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879364) (lf 8707854069482969071624) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203907735727) (lf 8781641055673546145818) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15944730714125) (lf 3187075) (lf 15944730714125) (lf 15944730714125)) (node (lf 1098979476296204436) (lf 8412426952121298173980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6241869851) (lf 7305793435686459179020) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 8707745998485074772004) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 141303956250849) (lf 120959567364166) (lf 4630585349)) (node (lf 106113677893785) (lf 878307492130979886) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194036617376) (lf 9150539925943575281722) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8657838113) (lf 8707854072781503954958) (lf 8657838113) (lf 8657838113))) (node (node (lf 1171471) (lf 3440943) (lf 1171471) (lf 1171471)) (node (lf 1384489) (lf 131956697751652) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 8191047997842755108872) (lf 1925339) (lf 1925339)) (node (lf 7449960547) (lf 122055723565076) (lf 7449960547) (lf 7449960547))) (node (node (lf 18143619751945) (lf 3178845) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702671) (lf 16107651130) (lf 11879702671) (lf 11879702671)) (node (lf 134705007206549) (lf 8117206980551277395980) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507124990128) (lf 8191147090228696973344) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 121506840682645) (lf 13087522846) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825639465) (lf 7895990175650529263644) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 9445723834631716569100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8781713118765142343716) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 130856648556636) (lf 13221798021)) (node (lf 1351717) (lf 1144021519816441908) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1135039062794535012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778806307) (lf 8117261028144852451348) (lf 6778806307) (lf 6778806307))) (node (node (lf 14161191059) (lf 3473719) (lf 14161191059) (lf 14161191059)) (node (lf 101716168319113) (lf 92369446043676) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 8117306057544056471560) (lf 5302181903) (lf 5302181903)) (node (lf 1639378441399517284) (lf 7231862351899992031258) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 88520954912905) (lf 3457381) (lf 88520954912905) (lf 88520954912905)) (node (lf 26941189365801) (lf 136352864600136) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211661586583) (lf 84671790792716) (lf 118211661586583) (lf 118211661586583)) (node (lf 137455329886418) (lf 120957017227296) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 17044242358287) (lf 1966275) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416524441) (lf 8265105201110486532124) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 8781316789903305113614) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606910172) (lf 8781541988576371720240) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355901063) (lf 3326223) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436579) (lf 1144021520621748288) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007083520135) (lf 8707493781512778776584) (lf 127007083520135) (lf 127007083520135)) (node (lf 64328208785445) (lf 8707601874500905631764) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 128655344124076) (lf 102265185058846) (lf 128655344124076) (lf 128655344124076)) (node (lf 22549364808) (lf 130851011411976) (lf 22549364808) (lf 22549364808)) (node (lf 9298240007368016167084) (lf 129752707727386) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607913) (lf 16644964472) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295834777) (lf 8191093036038052151308) (lf 14295834777) (lf 14295834777)) (node (lf 16980549861) (lf 8191147092427720228900) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365609119) (lf 1144021517937393688) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 9372080982320913285148) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034719) (lf 7231862345302922264590) (lf 53332690034719) (lf 53332690034719)) (node (lf 1153061709118554334) (lf 120959567364166) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 1597573) (lf 141304359002353) (lf 8781641078763290329156) (lf 1597573)) (node (lf 53328528777241) (lf 878307491728326696) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862534689) (lf 8412724198492798189612) (lf 70922862534689) (lf 70922862534689)) (node (lf 9371954918370892693662) (lf 7305793436785970806798) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 122891) (lf 3277089) (lf 122891) (lf 122891)) (node (lf 6912532515) (lf 1117010368419266646) (lf 6912532515) (lf 6912532515)) (node (lf 647179) (lf 7305577260705321746440) (lf 647179) (lf 647179)) (node (lf 1612345298024710182) (lf 8707745989688981749780) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 10268893319) (lf 3342673) (lf 10268893319) (lf 10268893319)) (node (lf 26941189316623) (lf 109962706092076) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832804051) (lf 8707863076682223829000) (lf 14832804051) (lf 14832804051)) (node (lf 140203773255855) (lf 129752707727386) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129505521685) (lf 3416479) (lf 51129505521685) (lf 51129505521685)) (node (lf 516119) (lf 7822176177757792567324) (lf 516119) (lf 516119)) (node (lf 6107586587) (lf 8781532961585907662860) (lf 6107586587) (lf 6107586587)) (node (lf 8523833435) (lf 8707755005684329529380) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 2483200005) (lf 9482770506747171700928) (lf 8707863110767084290118) (lf 2483200005)) (node (lf 1008894837821505688) (lf 131954482987054) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602264933327044768) (lf 1135039060378615872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025212065) (lf 9445732842930482954254) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 95668115988614) (lf 3178801) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339370061861) (lf 131956831969382) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758931085) (lf 6051252706886319079432) (lf 13758931085) (lf 13758931085)) (node (lf 15906726115) (lf 129752305074196) (lf 15906726115) (lf 15906726115))) (node (node (lf 84626873552489231146975240) (lf 3162463) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105015240155279) (lf 109964048269376) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641470535) (lf 9445372553860781031436) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 120957017227296) (lf 1007733) (lf 1007733))) (node (node (lf 8117288054694580748428) (lf 13087703092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543129) (lf 9297942725255005323292) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605909) (lf 129751768203276) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227553884) (lf 129754184122416) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 129757271130206) (lf 2617319431)) (node (lf 55528894275619) (lf 131954483085370) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167502018) (lf 1144052859924365436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772459235) (lf 7231844334202947633172) (lf 15772459235) (lf 15772459235))) (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (node (lf 792726454291169416) (lf 102265050841116) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972615) (lf 96766150443016) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091627) (lf 90170288537626) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268876937) (lf 3424615) (lf 10268876937) (lf 10268876937)) (node (lf 1369121227842879528) (lf 16107864148) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711868629) (lf 6051252709085342334988) (lf 16711868629) (lf 16711868629)) (node (lf 8121131093) (lf 122056528871456) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882882575) (lf 878287699444989976) (lf 52228882882575) (lf 52228882882575)) (node (lf 1531963) (lf 1080987066340999196) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 8191048001141289992206) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 8781641067768174051376) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9740061028098481635332) (lf 3227925) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 1026930679290298440) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 5682236760618164142088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681061) (lf 8117360107336654782484) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117110136316053) (lf 3342661) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941055082509) (lf 123155906297886) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 107761266884616) (lf 6107586579) (lf 6107586579)) (node (lf 9298240007367613317292) (lf 8191237158922709663770) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080969475564880044) (lf 139654620758136) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711950489) (lf 7231916387398939181068) (lf 16711950489) (lf 16711950489)) (node (lf 16443547829) (lf 9445525689442251440164) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076303) (lf 878307490923020316) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 9371720695450234617886) (lf 8523341871) (lf 8523341871)) (node (lf 52232909938719) (lf 90169483231246) (lf 52232909938719) (lf 52232909938719)) (node (lf 1148555359906676926) (lf 1802332) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 155653) (lf 70927023808609) (lf 130856782774366) (lf 155653)) (node (lf 8191075032088930599054) (lf 1026927927893983260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 9150539910550412492830) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424664121374) (lf 7305703364793423233038) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 110511187370119) (lf 3522841) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229436549) (lf 1144024269602144328) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 7231763262812585050120) (lf 40136939708425) (lf 40136939708425)) (node (lf 134705543946405) (lf 107762072190996) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7822230218758660702340) (lf 3490121) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686285) (lf 139648580960286) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 8191246156226359771144) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 8117459189826991996954) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983952629915) (lf 3375481) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1387172460663054356) (lf 9150593950447406153752) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1117010369560772760) (lf 8707655913298387664908) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693423836756607032) (lf 1343524) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 1597587) (lf 141304358904033) (lf 9445732872617296904260) (lf 1597587)) (node (lf 10625756967207516225560) (lf 131954482937896) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691323553) (lf 1135039059036438572) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 8781532962685419290638) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1206988891270258698) (lf 3227941) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503532199) (lf 131956428505099) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 8781316786604770230280) (lf 1794253) (lf 1794253)) (node (lf 127008761233574) (lf 8707754996888236507156) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804037) (lf 140746616209416) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762097385646) (lf 90170691190816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521223397525) (lf 3408255) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515671) (lf 8264916049926136627228) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 8707754992490189996044) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 8781641061171104284708) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 140750776959046) (lf 11074084997)) (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 1144046260170244168) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 9445804900524521013262) (lf 15101304993) (lf 15101304993))) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 10920724715757726105608) (lf 139654084452478) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695823) (lf 8707583853505326350344) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 87971265249306) (lf 1958123) (lf 1958123))) (node (node (lf 10330428900450345582600) (lf 3342687) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819226767) (lf 136352327729216) (lf 12819226767) (lf 12819226767)) (node (lf 1540282755446259734) (lf 7231790286609372577804) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 1666398940121808978) (lf 8117450185926272122912) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 9371783744745506291740) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 6051198666989325418510) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 107763951239216) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 130857722298476) (lf 9597689991)) (node (lf 55528894341157) (lf 963877535526600768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 6493884492663606050824) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3375425) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550791341) (lf 123155772080156) (lf 12550791341) (lf 12550791341)) (node (lf 16040714383) (lf 8707655911099364409352) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091597) (lf 8191147086930162090010) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12416393353) (lf 3178861) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783085) (lf 16107962464) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868617) (lf 87970325725196) (lf 16711868617) (lf 16711868617)) (node (lf 7852564565) (lf 130852622024736) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615247) (lf 900827138058944536) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 9150611967044938924060) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 8117288046444081840142) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304358985951) (lf 140749300564016) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 286727) (lf 70926889590849) (lf 8117459212916736180292) (lf 286727)) (node (lf 8191210140077751713934) (lf 878307491057238046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7822257249148155150376) (lf 12819226783) (lf 12819226783)) (node (lf 140202833862815) (lf 8781442890692871716878) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 756688309476966532) (lf 3277083) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526037914533249156) (lf 1035944475614822484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 78074452492296) (lf 13490512069) (lf 13490512069)) (node (lf 1099004218327990436) (lf 1212436) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1677910035) (lf 3293515) (lf 1677910035) (lf 1677910035)) (node (lf 15906218125) (lf 116559507521576) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 9445624753240890982408) (lf 51132995625029) (lf 51132995625029)) (node (lf 13503584176538181550126) (lf 8781541976481743814682) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143888236565) (lf 3473785) (lf 18143888236565) (lf 18143888236565)) (node (lf 101167217803412) (lf 6420178592157042720796) (lf 101167217803412) (lf 101167217803412)) (node (lf 6376104027) (lf 1146892) (lf 6376104027) (lf 6376104027)) (node (lf 16712114361) (lf 8117450188125295378468) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 872488965) (lf 141304224686305) (lf 8781713136357328388164) (lf 872488965)) (node (lf 106113677910169) (lf 878307491996762156) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 1080981570393391156) (lf 141300197695665) (lf 141300197695665)) (node (lf 8657838173) (lf 8781541969884674048014) (lf 8657838173) (lf 8657838173))) (node (node (lf 112161729912964) (lf 3457321) (lf 112161729912964) (lf 112161729912964)) (node (lf 15503581351) (lf 1135030264486920288) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 7231817306008113594376) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 120956211920916) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143619768341) (lf 3490135) (lf 18143619768341) (lf 18143619768341)) (node (lf 91277957943850287122137102) (lf 16107601972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 78074720927756) (lf 14295802005) (lf 14295802005)) (node (lf 141303419363505) (lf 8781388857392947822624) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506572230805) (lf 3309953) (lf 121506572230805) (lf 121506572230805)) (node (lf 104465954029718) (lf 9371720694350722990108) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967070875) (lf 120955675049996) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 129753378816036) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 8781650099156684619868) (lf 13221601413)) (node (lf 15235063971) (lf 131954483036212) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1117024664016584800) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 84672327663636) (lf 1859683) (lf 1859683))) (node (node (lf 10109185061857406386195) (lf 3359031) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 97318121824393) (lf 95667712540696) (lf 97318121824393) (lf 97318121824393)) (node (lf 647183) (lf 90169080578056) (lf 647183) (lf 647183)) (node (lf 68726792478821) (lf 8707583863400931000346) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (node (lf 131404458745999) (lf 123158724870216) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 81373255860236) (lf 14967038103) (lf 14967038103)) (node (lf 2056419) (lf 9445615759235775758368) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121423) (lf 15436636262) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526441) (lf 1080980469271134236) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 8117234003248553295886) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 8191246178216592326704) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063587) (lf 131954483134528) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 8117197971152999383048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328745918533) (lf 8117306064141126238228) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 83418980840614172431630340) (lf 3522881) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550791331) (lf 138548935098396) (lf 12550791331) (lf 12550791331)) (node (lf 184724396556360) (lf 120955406614536) (lf 184724396556360) (lf 184724396556360)) (node (lf 139104127590573) (lf 108861986488346) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590831888008332066826) (lf 3342701) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751766697) (lf 16107995236) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950549) (lf 7231862344203410636812) (lf 16711950549) (lf 16711950549)) (node (lf 16712114405) (lf 7231916400593078714404) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326807) (lf 131954482806808) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 1144046257217454108) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976408625308) (lf 8781370833098833657870) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358756543) (lf 129755526299716) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1106053) (lf 14167680482238152835136) (lf 9445624786226239815748) (lf 1106053)) (node (lf 53328528793625) (lf 1144021518340046878) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356162593) (lf 8412616112101741101100) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265145767599913156766) (lf 122055320911886) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 900812294652502150) (lf 3490079) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2751782947) (lf 1008923977362178134) (lf 2751782947) (lf 2751782947)) (node (lf 110514207752328) (lf 6493920521460625080328) (lf 110514207752328) (lf 110514207752328)) (node (lf 61029808136231) (lf 8117450179329202356244) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5838725143) (lf 3244369) (lf 5838725143) (lf 5838725143)) (node (lf 130303739076749) (lf 16107503656) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200348022960848916) (lf 8781641045777941495816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 131407411994799) (lf 122056126218266) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51129237069845) (lf 3219847) (lf 51129237069845) (lf 51129237069845)) (node (lf 134152566636692) (lf 9150296715071022415900) (lf 134152566636692) (lf 134152566636692)) (node (lf 6376087635) (lf 8117450174931155845132) (lf 6376087635) (lf 6376087635)) (node (lf 8523849851) (lf 8781532974780047196196) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409392645) (lf 141303956250817) (lf 8707854103567829532742) (lf 1409392645)) (node (lf 123708011454621) (lf 954870335063883822) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119024) (lf 8412616123096857378880) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12987084341976450695200) (lf 8781641049076476379150) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9961593097067773902854) (lf 3457327) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26940786663461) (lf 1117018065000661092) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398220994) (lf 84671522357256) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8255299691) (lf 8707863083279293595668) (lf 8255299691) (lf 8255299691))) (node (node (lf 31338296188949) (lf 3195229) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (node (lf 134704470204565) (lf 8190993956846249820172) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837104) (lf 96767761055776) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506840682637) (lf 13087604776) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825639449) (lf 8264925057125391384604) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 122055186694156) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 107763951239216) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 140752253354076) (lf 7231862348606289805445)) (node (lf 24741763391523) (lf 878307492936286266) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953940565910645915652) (lf 1144046262049292388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181492323) (lf 84672327663636) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403111059) (lf 3506487) (lf 10403111059) (lf 10403111059)) (node (lf 101716705222793) (lf 94568469331996) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449862223) (lf 8191093033839028895752) (lf 7449862223) (lf 7449862223)) (node (lf 1639370194860933164) (lf 7305649328194964455450) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 101715631349909) (lf 3539301) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416622121) (lf 138551887888456) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917328870719638) (lf 7305604284502109274124) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 8707854082677108604960) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915351) (lf 16644595832) (lf 52228882915351) (lf 52228882915351)) (node (lf 16711622825) (lf 9150548916650155622428) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 6051225688587089690638) (lf 121510733455517) (lf 121510733455517)) (node (lf 1139548161054703836) (lf 8191345257408394657840) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13356032135) (lf 3358995) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 954873085252239432) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 8781280757807751200776) (lf 127008023044231) (lf 127008023044231)) (node (lf 13134604257418382426148) (lf 8781388850795878055956) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 99516339658901) (lf 3227973) (lf 99516339658901) (lf 99516339658901)) (node (lf 128655344107682) (lf 109961766567966) (lf 128655344107682) (lf 128655344107682)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 130852219371546) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 16913399932) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711852185) (lf 90169349013516) (lf 16711852185) (lf 16711852185)) (node (lf 16980549845) (lf 96768029491236) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421577519247) (lf 878294296783290396) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 7822176178857304195102) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701911) (lf 7305649321597894688782) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061709118554302) (lf 1622086) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 9445723865418042146884) (lf 1204359)) (node (lf 53330676293661) (lf 900827139132686376) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862469153) (lf 1080987067414741036) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371950412022486253726) (lf 8117450176030667472910) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 221195) (lf 3326241) (lf 221195) (lf 221195)) (node (lf 6912598055) (lf 1135024766928781398) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 8117233999950018412552) (lf 876635) (lf 876635)) (node (lf 131407143526599) (lf 8781532965983954173972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14429659287) (lf 3375445) (lf 14429659287) (lf 14429659287)) (node (lf 61026184060967) (lf 125355869110316) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916741) (lf 8781650052977196253192) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017742) (lf 130852219371546) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129505521677) (lf 3441021) (lf 51129505521677) (lf 51129505521677)) (node (lf 319511) (lf 8264898035527627112476) (lf 319511) (lf 319511)) (node (lf 8255135771) (lf 9445615748240659480588) (lf 8255135771) (lf 8255135771)) (node (lf 8523833403) (lf 8781541981979301953572) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630683653) (lf 9482770506747171569856) (lf 8781650087062056714310) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 1116999921649516590) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027619828400288) (lf 1144046259633373248) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 17248821471) (lf 129751902421006) (lf 17248821471) (lf 17248821471))) (node (node (lf 113260302033030) (lf 3211569) (lf 113260302033030) (lf 113260302033030)) (node (lf 26940786647049) (lf 1117019164512288870) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611405) (lf 87970057289736) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 130851816718356) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330320810210796666888) (lf 3211615) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 131404458762415) (lf 116561118134336) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641372183) (lf 5682263784414951669772) (lf 52232641372183) (lf 52232641372183)) (node (lf 958547) (lf 1310752) (lf 958547) (lf 958547))) (node (node (lf 990879889489084564) (lf 13087752250) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120705081) (lf 9371729701549977747484) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 130851279847436) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020088513050675347548) (lf 130853695766576) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764803079) (lf 3178765) (lf 130856782774366) (lf 4764803079)) (node (lf 29140078370853) (lf 1116999922454822970) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 5239505895649074839560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 8117288049742616723476) (lf 15369789603) (lf 15369789603))) (node (node (lf 15944596496403) (lf 3440955) (lf 15944596496403) (lf 15944596496403)) (node (lf 828755251310133384) (lf 105563585773596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714439) (lf 7231916385199915925512) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639781) (lf 8707601877799440515098) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12416393365) (lf 3457383) (lf 12416393365) (lf 12416393365)) (node (lf 1369129474381430828) (lf 138552693194836) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150809) (lf 87970325725196) (lf 14430150809) (lf 14430150809)) (node (lf 8121131061) (lf 8707863089876363362336) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431759) (lf 878296495538143256) (lf 52231030431759) (lf 52231030431759)) (node (lf 172631513350203) (lf 9150593952646429409308) (lf 172631513350203) (lf 172631513350203)) (node (lf 139103322218701) (lf 84671925010446) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093889002893577404510) (lf 122057602613296) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 9740205143286557491204) (lf 3326229) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125905424130181) (lf 1035937878545055816) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466154191170060422) (lf 5903597689503081414664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909316706469) (lf 8191147083631627206676) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117110136348821) (lf 3162439) (lf 117110136348821) (lf 117110136348821)) (node (lf 59926672416805) (lf 125354929586206) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 8707745983091911983112) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 107762474844186) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 3473779) (lf 120409073901723) (lf 120409073901723)) (node (lf 1080969475564880040) (lf 139654889193596) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711753881) (lf 7305703363693911605260) (lf 16711753881) (lf 16711753881)) (node (lf 16443416757) (lf 107763145932836) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592731) (lf 900827138327379996) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 7379562407478526738462) (lf 8523341855) (lf 8523341855)) (node (lf 69825364451359) (lf 8707601871202370748430) (lf 69825364451359) (lf 69825364451359)) (node (lf 2105473) (lf 129757136912476) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 548869) (lf 70927023808577) (lf 1933420) (lf 548869)) (node (lf 8191210140627843104918) (lf 1035935127148740636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 1080989265498505246) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424395685918) (lf 8117360104038119899150) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 110512261111943) (lf 3162395) (lf 110512261111943) (lf 110512261111943)) (node (lf 6641602578041397330052) (lf 963886881576763476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528713) (lf 7305550239107557474312) (lf 4899528713) (lf 4899528713)) (node (lf 1099008066820260036) (lf 108861583835156) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906250925) (lf 94569274638376) (lf 15906250925) (lf 15906250925)) (node (lf 14698569875) (lf 108860778528776) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538450182222) (lf 8191246166121964421146) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 981886983818403986) (lf 3408249) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363716797751741415444) (lf 9371954879332323426328) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1117015867253129368) (lf 107761535320076) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 206716307144760) (lf 129753378816036) (lf 206716307144760) (lf 206716307144760)))) (node (node (node (lf 1597603) (lf 141304358904001) (lf 129755526299716) (lf 1597603)) (node (lf 10625756967207516209176) (lf 1116999921246863400) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744817) (lf 1144046258291195948) (lf 141300197744817) (lf 141300197744817)) (node (lf 8657838175) (lf 9445615749340171108366) (lf 8657838175) (lf 8657838175))) (node (node (lf 9887652997285959254020) (lf 3309861) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419427) (lf 131956428505155) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 6051225685288554807304) (lf 1925325) (lf 1925325)) (node (lf 130857387475110) (lf 8781541973183208931348) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 14429642887) (lf 3408215) (lf 14429642887) (lf 14429642887)) (node (lf 61027123585039) (lf 125356003328046) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443482325) (lf 8781713103371979554824) (lf 16443482325) (lf 16443482325)) (node (lf 9372022478413690945710) (lf 8117306070738196004896) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223397517) (lf 3441023) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564839) (lf 1080958479038251036) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 8781541968785162420236) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 122056797306916) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 8781713137456840015942) (lf 13221568645)) (node (lf 1306097770557636643) (lf 963877534721294388) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 1728707) (lf 1144046260975550548) (lf 1728707) (lf 1728707)) (node (lf 141302345474209) (lf 5903651739295679725588) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 10920724719606218145800) (lf 1135043458626453624) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 647239) (lf 8781370829800298774536) (lf 647239) (lf 647239)) (node (lf 1925347) (lf 7231844337501482516506) (lf 1925347) (lf 1925347))) (node (node (lf 88520954929301) (lf 3375457) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 138551351017536) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 7305577262904345001996) (lf 14967038163) (lf 14967038163)) (node (lf 2056437) (lf 8191237162221244547104) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 15033171979) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 1080973872201269276) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 81373390077966) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 8707746005082144538672) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 140753327095916) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 76974940848136) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162520133) (lf 90169885884436) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 46732801187861) (lf 3408193) (lf 46732801187861) (lf 46732801187861)) (node (lf 15772016813) (lf 125354795368476) (lf 15772016813) (lf 15772016813)) (node (lf 1071978770998018190) (lf 8781442887394336833544) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091565) (lf 96767358402586) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6789122479188201341064) (lf 3195245) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430052505) (lf 9445453618654073847820) (lf 14430052505) (lf 14430052505)) (node (lf 7852564533) (lf 140748226822176) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282395) (lf 954870333587488792) (lf 105014166282395) (lf 105014166282395)) (node (lf 137451705688218) (lf 9371972895929856196636) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298167940976811344028) (lf 8191075022739054264334) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304358985919) (lf 108864805060676) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 548871) (lf 70926889394241) (lf 8191246189211708604484) (lf 548871)) (node (lf 1318945) (lf 954870333990141982) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8412616109902717845544) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 107761669537806) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 900803497552822404) (lf 3326235) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8412526040113556504708) (lf 131955624009812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 8707502788712033533960) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099008066820014244) (lf 129752305074196) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 2080579607) (lf 3342667) (lf 2080579607) (lf 2080579607)) (node (lf 97318390243469) (lf 123156577386536) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327672045637) (lf 8191345235418162102280) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735783) (lf 120956614574106) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143888236557) (lf 3506553) (lf 18143888236557) (lf 18143888236557)) (node (lf 134152768102564) (lf 7895918118056491204636) (lf 134152768102564) (lf 134152768102564)) (node (lf 6241869907) (lf 129751768203276) (lf 6241869907) (lf 6241869907)) (node (lf 17249018041) (lf 8191237164420267802660) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1409359877) (lf 141304224686273) (lf 9445804930211334963268) (lf 1409359877)) (node (lf 123705863954585) (lf 900814488306286603) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 1080987067951611956) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321697) (lf 8191345238716696985614) (lf 6510321697) (lf 6510321697))) (node (node (lf 112161730035853) (lf 3506473) (lf 112161730035853) (lf 112161730035853)) (node (lf 15503515783) (lf 1144037463741677664) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 7305604282303086018568) (lf 1794243) (lf 1794243)) (node (lf 7315742819) (lf 8707854076080038838292) (lf 7315742819) (lf 7315742819))) (node (node (lf 13745439023113) (lf 3539287) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206597) (lf 7231763265011608305676) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347121) (lf 7231916398394055458848) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506572230797) (lf 13087473688) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 6862972507520915324956) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 8707854071681992327180) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 130852890460196) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 9445732885811436437596) (lf 11074183301)) (node (lf 1368227) (lf 1116999922052169780) (lf 1368227) (lf 1368227)) (node (lf 55531042021381) (lf 1135039062526099552) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 7231817312605183361044) (lf 6913040483) (lf 6913040483))) (node (node (lf 10134659219) (lf 3408183) (lf 10134659219) (lf 10134659219)) (node (lf 101716705222821) (lf 16107372568) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989319) (lf 7231862342004387381256) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478765) (lf 6493992588950267789338) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805780631) (lf 3375461) (lf 10805780631) (lf 10805780631)) (node (lf 8781505959783715618958) (lf 125357748158536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 9445399575458545303564) (lf 14430036119) (lf 14430036119)) (node (lf 2056403) (lf 108862389141536) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 1966091) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 81373390077966) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609606975724) (lf 108863462883376) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11208351879) (lf 3260687) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130211) (lf 1116999922857476160) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 8190984947447971807240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 64328745918501) (lf 8191093040436098662420) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 83418980840616371454885892) (lf 3547567) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102266259734690) (lf 139648446742556) (lf 102266259734690) (lf 102266259734690)) (node (lf 22549217352) (lf 122054918258696) (lf 22549217352) (lf 22549217352)) (node (lf 139104127393965) (lf 120956614574106) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85232590957989897477251082) (lf 3162479) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132503030833321) (lf 138553766936676) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101239449) (lf 7305649320498383061004) (lf 15101239449) (lf 15101239449)) (node (lf 16712114389) (lf 7305703376888051138596) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282383) (lf 1116999920173121560) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 9298275991627431346204) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 6493992582353198022670) (lf 1826911) (lf 1826911)) (node (lf 140204578824415) (lf 130855037943876) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204357) (lf 14167680481138641207360) (lf 8191345268403510935620) (lf 1204357)) (node (lf 53330676293663) (lf 878296496611885096) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862583857) (lf 8265105209906579554348) (lf 70922862583857) (lf 70922862583857)) (node (lf 9371954918371161194654) (lf 1163278) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 900812294652502148) (lf 3178785) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3154452519) (lf 1026938375871692886) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 81372987424776) (lf 745551) (lf 745551)) (node (lf 1612349146651181126) (lf 8191237155624174780436) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 10268893331) (lf 3260753) (lf 10268893331) (lf 10268893331)) (node (lf 1062946280693858444) (lf 138549740404776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509879316) (lf 9445723832432693313544) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773485231) (lf 8707863086577828479002) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237069837) (lf 3375485) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 9297870667660967264284) (lf 516153) (lf 516153)) (node (lf 8255168603) (lf 8191237151226128269324) (lf 8255168603) (lf 8255168603)) (node (lf 8389615707) (lf 8117459195324550135844) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 141303419248833) (lf 8781641079862801956934) (lf 2483134469)) (node (lf 123708011454617) (lf 1008913530592428078) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231119008) (lf 1080987068756918336) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321437) (lf 122055320911886) (lf 15101321437) (lf 15101321437))) (node (node (lf 9961593105863866925062) (lf 3506479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 22542605918217) (lf 1135032463510175844) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738501) (lf 8707556831907562078216) (lf 14832738501) (lf 14832738501)) (node (lf 13355992209000642732130) (lf 8781650059574266019860) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 31337759285257) (lf 3277149) (lf 31337759285257) (lf 31337759285257)) (node (lf 97318524477583) (lf 138550948364346) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002017000365523092) (lf 78074720927756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663541424) (lf 107762877497376) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 121506572181645) (lf 13087637548) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639541) (lf 8412499009715336232988) (lf 8120639541) (lf 8120639541)) (node (lf 53332555817045) (lf 8781650055176219508748) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619436) (lf 122057602613296) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1105927) (lf 3211529) (lf 8781713149551467921500) (lf 1105927)) (node (lf 55528088969251) (lf 900827140340645946) (lf 55528088969251) (lf 55528088969251)) (node (lf 112713432342661) (lf 1135043461646352504) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024035) (lf 8781343814799604269076) (lf 6913024035) (lf 6913024035))) (node (node (lf 14161240211) (lf 3522871) (lf 14161240211) (lf 14161240211)) (node (lf 6789194545579406164104) (lf 95667980976156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6375989263) (lf 90169080578056) (lf 6375989263) (lf 6375989263)) (node (lf 1639378441399517228) (lf 8117306067439661121562) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10805780629) (lf 3359079) (lf 10805780629) (lf 10805780629)) (node (lf 35737416605737) (lf 139651399532616) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255893) (lf 8191048000041778364428) (lf 15101255893) (lf 15101255893)) (node (lf 8389599349) (lf 8781641058972081029152) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636696870927) (lf 16913031292) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622809) (lf 9371909845535072895004) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 84671925010446) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 120958090969136) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1122313) (lf 3391763) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 963880284506996808) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489772093634) (lf 9445363544462503018504) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13134604253569890156580) (lf 7231916391796985692180) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 117108525703317) (lf 3260741) (lf 117108525703317) (lf 117108525703317)) (node (lf 128655344124066) (lf 116558836432926) (lf 128655344124066) (lf 128655344124066)) (node (lf 6107603027) (lf 8117450172732132589576) (lf 6107603027) (lf 6107603027)) (node (lf 9298240007368015970476) (lf 7305793443383040573466) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827497320616) (lf 17047617662) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950537) (lf 8781388846397831544844) (lf 16711950537) (lf 16711950537)) (node (lf 16980549813) (lf 8707655926492527198244) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076311) (lf 878297595318222876) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 7895981169550786134046) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001951) (lf 8117306060842591354894) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061709118423230) (lf 129755660517446) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 1335431) (lf 141304359002305) (lf 122058944790596) (lf 1335431)) (node (lf 53330676293657) (lf 954870334661230632) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238511067168) (lf 9371954890327439704108) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1843297) (lf 8191237152325639897102) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3391779) (lf 1155085) (lf 1155085)) (node (lf 11342766243) (lf 1144031966183538774) (lf 11342766243) (lf 11342766243)) (node (lf 12175328519692063621130) (lf 8191020976244990836744) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 131407143297191) (lf 9445615752638705991700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671546515) (lf 3391829) (lf 10671546515) (lf 10671546515)) (node (lf 34637904994319) (lf 16107536428) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916693) (lf 9445732839631948070920) (lf 14295916693) (lf 14295916693)) (node (lf 9372026984762366017710) (lf 140747824168986) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129237020685) (lf 3539325) (lf 51129237020685) (lf 51129237020685)) (node (lf 1396149973103722518) (lf 9297915703657241051164) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 104576584825608357357961242) (lf 8117459182130410602508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 8191345250811324891172) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630814725) (lf 9482770506746634698944) (lf 9445732873716808532038) (lf 4630814725)) (node (lf 1008911880453079196) (lf 1135014320159031342) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 565315) (lf 1080989268317077576) (lf 565315) (lf 565315)) (node (lf 15101321377) (lf 130851414065166) (lf 15101321377) (lf 15101321377))) (node (node (lf 113261375774854) (lf 3309873) (lf 113261375774854) (lf 113261375774854)) (node (lf 31338833158153) (lf 1135033563021803622) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832738445) (lf 7231844327605877866504) (lf 14832738445) (lf 14832738445)) (node (lf 1941739) (lf 140747421515796) (lf 1941739) (lf 1941739))) (node (node (lf 10330428900450345598996) (lf 3277151) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 131403519221903) (lf 123158187999296) (lf 131403519221903) (lf 131403519221903)) (node (lf 1540282755446358086) (lf 6051198665889813790732) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 1007715) (lf 129753110380576) (lf 1007715) (lf 1007715))) (node (node (lf 990879889489084556) (lf 13087801408) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825541145) (lf 8264979100320919928860) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 140746884644876) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025498824900700) (lf 7305793455477668479024) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1543626759) (lf 3195149) (lf 140752387571806) (lf 1543626759)) (node (lf 55528357437477) (lf 1144021520219095098) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 5460866824533992112136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 87970862596116) (lf 15772475619) (lf 15772475619))) (node (node (lf 46730922074131) (lf 3506491) (lf 46730922074131) (lf 46730922074131)) (node (lf 828759099802173576) (lf 109961632350236) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893165199) (lf 8117360100739585015816) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091621) (lf 8781388854094412939290) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3506535) (lf 101715631349897) (lf 101715631349897)) (node (lf 1369129474381430824) (lf 123159664394326) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101255881) (lf 7231844329804901122060) (lf 15101255881) (lf 15101255881)) (node (lf 8389566565) (lf 8781650066171335786528) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550798358) (lf 878300893584719896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1414197357364863002) (lf 9298167905236374257692) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 139103322218653) (lf 6051252710184853962766) (lf 139103322218653) (lf 139103322218653)) (node (lf 14093889002893577404478) (lf 8781650074967428808752) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 9740205152082650513412) (lf 3375385) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517413499013) (lf 131954818703432) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 6051171642093026263048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079493) (lf 96766955749396) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 6641530511650192507012) (lf 3211591) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 59926672416781) (lf 16107421726) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 8781532959386884407304) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324327) (lf 8707745992987516633114) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120409073868947) (lf 3506547) (lf 120409073868947) (lf 120409073868947)) (node (lf 1080969475564863656) (lf 8412616101106624823320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1117015867253227720) (lf 8117360102938608271372) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9298276040562678857908) (lf 108862657576996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218043535) (lf 954870333855924252) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 7822284265248361283614) (lf 12953575611) (lf 12953575611)) (node (lf 69825364418591) (lf 8781388847497343172622) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 130856648556636) (lf 70927023841401) (lf 70927023841401)))))))
set_option maxRecDepth 524288 in
private def p43209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12dc71a47ed813e132c266861f094a128c25085b50c5e130c2a5848d0c2611dc23c87e90fda0abc03880731bda0eb40b191f38f1e161a8f8c24b051547768f480a288f7131c26484e9099613348ee847b207201c471b51ef82ae47b6296810088f711ec81c51e182ae14b40688e1580a2040223dc4a30942123423d90051c2a12848f051eb885210bc1d651e9a1161b5a8f3c3470e454796209883ca3c710243d851e1817e1c445a851df8692030a8eec4c9203d474e095821f01260acc1b050138f661b5a806c8430e2620f27a1c4c909d2132c25c900d1e86404c8ee9022a02740347a184b909d2474c80991dd8e522d42806c4bd0972131c26484cd0c3e129425091d923b6407470e900d0c66473c7a251db898e133430f84a5094218b43178e27202a473c7a651d9a04a18b480b4f438972131c26484cb099a12847a18e1f2046403c8ebc07123ab0d2405f48bf928622fa7a1c4bd0972131c266861f094e129425091d320261ca43f486190e3a11c470d900d03e218bc7a15013898e132c2a59012a3a712f425c84cb099a187c25284a10c2a184c3f491d1a036389431781f11e95473e2a581f10c29473648d893909da125c2e4517f807245fa8e5c0172393130405851c780a212dc298845ca16f12f485b51c5813200d40cc80a0a38707ac0f783aca3830a6483551bf8c5e13ca8dec035014e422c36a496b928625aa8ddc4bb0161186e02984608c2f186c2558616a37312b42598614a36f102c89251b58f4e1f3a8d9c047092611828d8c3d505bd46be07a91ad87920e428d5c07d10d321a44c98854a353055c12151a7874a0e84106490f921e127a8d2c8f31225468e01c91a18146467e27689a190ce238c48d48599306216246dc8db13414676435919b932a259a893d127070910ee2028827087546660b583dea32f0e941d08202a32b268c4d0519387aa1e428c8c59903b205b28c7c23508714636063816ca31745f4051518990d623ce4ca88f2a30f031c8c2c0a1230705b48c0d08f10b945fe050845122fb219c47188faa2f724044c1886ca2f324ec4c9891091db23b4477899ea2ef056c047517581ca0e1246cc9a311b145ce7e784831f8945c61e382dea2df0a94352516d822a13d42a1516b84120e128b4c6090fee0ea42aa516782c2023a8b2c54b0c29458e0b0823ca2c3146c3a9513b876e44ea8afc15701fd45762078720a2b70f342028373086945663ad9083229f1e1c492c8db124942668a7828a91970b0c1cf90991151214642888caa2af1e843f951559336247a8a3d1470281454e1e291518eee0e428a7c6df0fa523361cf8787119a236e4d18984909b213446d83dca28b0f048a248ad92ee22b28a6c3c50869452e37387d291d323a44c4c98b131145263b987d0a28f213c4c75145858e450e3c39141915a25dc4c6513f878a0e4289ec3c10eba097489dc787070608264628986840b08141d482089133088442f8995113144e672681971d1144de3bb87d0a26b24ac4aec97712b944ce3b6912907461e42898c77107961e424bcc99b1101214e42989790e8944be884887ea25b2314440512b87460e843fa874d0d4544a632c86a4a24f239c462c99b118944963d687f6a247214c466839e92af268c4ab512180f2328288fc13f223b0e7c84c887ea2371dac3c84e47833a391a88cc7a10ea5445e20787f906720eb288ac1610125220e0cb818f1cb9213e4278882a2271eb43a9511182b6024a887c957134621fa886c25f0585442e4ab89a3115144264d18924a20f1e843fa51058d7e4402881c64502ae06cc121510184960bc287fc24905611f5e2d381828fa71f5c3a387d2a1fb1dcc3ea90fb8e9a1a2287cc7750fa923961f684230d1f0e7c84c88e48d170aa433086a2887b1a2c3a4868e887310f41d08438a1ef30e462b880318b143d60f490f381a2060a878c1b521df013405550ed880a1fda875c3d305bd43a60d890e7809202aa872c42d084e0eb2871c54b08f1438618a84c1009602b24b4c96911eb260c47a50df879a0b7c86ec3a70869436e25f8049036e02aa83cc04d20f14366196839f1166262c46850d7888a11ea86ac04d097602b2869c3cd07a60902868c30f015922d64bb88b4a19f047c84042e1854a1a9a16dc2db07460b82866c2ad2197196435150c9806e0bec05190c786b6217c4ca88bca18b02f405f8091011e049420683d32101430e19a87209097028c430884b11ea114a860c863217f25cc49b50bd887e19c401f8452a17713fc3a950b985520a9c39050b78d7e12d285ac6b9096942ce1288752a1630c3437a48f991f2229e4a188a6a15f16a43a950ad86464292855c5ad0969229601b88a50147026405150a9807e0af424290a780ba01fa852c09b016d428e19980bea1430f4c16c509f8a821d14493909d933625ea47ec99311f9426e1cf88c32133268c466509785a2024284ac063016d424e42e9091932621a20a6c14d0759423e4c98886a11b22244ca886aa11725ac4a18864914b099c4308983114942261cc839b0841421e2df87610f71252e4a6894aa10b0fac1ee508389ea1502840c2a5075941fe20587ad07cd41f627280c2a0f709bc13e8028a0f312ec22f50778e3241d615686a8a0e70a9435150718aaa04742c4506f876209941c1506d80e611fa835c64f0d3109ae13582770051) (q (ReplayFast.packedGroup 6 0x4b7e3ed870a9a03139468052dd808e12dc22185250926117296dc4bf25954b060a992c0a5b310ac96352d7809e0a2a05bc0630136110442b886b11fe01f403f80b5016e11ac08883f9052e4b1296ac039060219c442552d38f4e0bd2968c09b10ae21ac03e80b50256071411d52c780ce4b1a967c425067a0df2966c4bf036a4b2e18280aea593011416891f0a573026495c52c780d20eb2960d2c102014b1679c807d077e232a459c39f11a2262c459832aa58713842d0863b0c294b0600e808ca217442c16152bf92d21b5295ec4bf036a4aee02080aaa56b120c01c92b509dd4ae601692b890b7238c42d52b9a56a4aca878c4b721e14ade0d487d6a56b244c42f80a0a567121c27752b18c4e400204bc62709e1025604a8015012d4abe3b987cea55b110c25b852500a61172955c6c5066a0bc284ec05d1e710a461cf8745213a233a144c29100320a22954c06f069602fa953c3c701fd4a960fa83aca547168c3a952a1a0fe493246bc39f11de235a444c99511114a4e18491dea4771b1c91d4ec58b5a07ec9494d5d9d8a35746a981911b153b16762818f033a3bba762cf3b032e3b1294fc85710bf265442f529d888e12d294dc44300a6117a94cc41d20153fc67f487b51fe14a5e83f82f6a52b299c539880514dd24de49b897311ed4a4e0c19291803a02f2947c7ab0fed13a601684e8a51b3aec2889026a5170b9c25a5289868a0eb2943c06500860232942c7eb069a1c8a941c40907cd4a061a4907c8d871d3436186a50e4d2cfe5a48b3f100a2d1293fc6310b9549f636282f0a4f71b243a95279898e3fd293bc1b124eb055c11d527386124352938c30924df092c17a495b9316256a936c6c505e5230647188c0a4d708fc11d83cf086949a627e8752a41718dc90552678f1e20f2932c3170692498e36291fe92f725ec3a25261809206ac0688106a4bf007c145525d86921b149224ba7906e2e9a44ac94d1129496e2e49259926a244a92ac1fb205d259e4b389951225487641f921d0e45020e25b92548103020c0008080a4af04ac1205255888649542f1422790c6226c11352558a5e1484924487b930621ea929c9891291221e443899311e124a64c58928912f221c4c98896a4a30f5c1d6524f80ca02fa926c349241947ee3f491faa49701940208090913b238c44e5249896a491e36186c10ea5491617b801f0185490e22180470926117a81ec389075925e626584c92079247e4bc891e9e9b07a47a652418b561b0c25a523f8256040291ec5ad030948ee12882f6a3ef19048fb52398fe2186291bc7490e9a1f5291ac7e90e45484e0259212a46712d4918c4490ea548be362922aa45b16849034f9b8d8a3e6c915c309220148a612582eea44f092c143518d834e46340555225879e10ca911c389020948868f58240a31b12940c1449b8936125c8c6521f82a6023a90ec3192437104c1ae521989660bda902c24b2409219e4718866a42f04ac03e52158a4a1792909c3090161226e4b9889aa42301948ea520f87b6474636282f723a20bca49ac995126948363628722a41714a42f252099e86005405e52078d8a12d2902c309050d47ee31e8618a3eb168430c46398b421fa431c8618a3bf0d243629100a3b71dd43e751cf81a21f5a8c3c065017946160168e44a2571b1417b502f81a23d362d681829e8712fc0da80aa9e0700b40514ec7917e2462722c49923b9389e2538341049e0bc23f6c24b00511e363c7912a89d3028442e885f13262654443885702da002c03f447b88f61e3472291fb09d2132c266861f094a128c25087ed240a47d23f6c47b0f1a47ec03884a30942481a3c6ce4523f63d0c26484cb099a126c24b87ed0c661e3470f902300e212848ea4d01867e02fa3c6c61f1a021e340388e0e9a031294250854b0c2a34040f88f45097e357a680ce1d097e34ba3c6c61f013e130c3c684a50942152c30a81f11c411e3625284a30942378c7a5854b21c61854309847f092207140ff820103f61fbc34e869f197e0eb4763802d1a021d4c293878d0b06057472d8193230d340625284a30a36142406280d31cb6064c8c247ed9c8a47ec3f684c90996133424d84970c3e129425184a1203a389c8179025097e01c46ce91cf1e9a152c87186150c2611fc24881c503fe08040fd87ef0d3a1a7c68083ad1e0600b40c7920301423a7c42e852902ba264c2c188870f1a05b43a980c50a11473e03884a103e2477a722d1fb0fda132427484cb099a16d4316862f1c8a476c8ec4e458c3e391403891cf094612847b09207891a438a8e7c61f20be129425091ce9c8b129425184a11c8a38ec902c54b091a184c23b870f16a147ee3f684c723f618b482251fb898e3f9c26384b71fe53ce6016807e8fdb11ec3f69205096e131c26584cd0c3e12942508ff31ff2384431787e923f63ce2901c18f240548163f684c71fcd480e8e280c7230522364b9888ca3a3092c18b47ed8fda4742900c72d0e4547fe12582f6a3a311ec265861f094a12848e884b7097e366c3f491fd8a96184a8e8c47b0a9611ec26584cd0c3e129425184a10c2a184c3f491d1097634e4246807108f1474626584cd23a147ee0f88618a3ef1fa430c47ed88f63d0c26584cd0c3e1fb48fb51f980d6123c86b51f7894a128c250854b0c261fa48fa807121c6123481451f59c4a) (ReplayFast.packedGroup 6 0x1d94a00c959126219d294ec7cd0f8a4a8c94e8752a7ff07949a253fda54617a42f287c522c14fee0c99376a7f34a7c05053f7a53e3c0a9fac19f0a2226629f9c8f310b24e6e9cd8f02a7e322144aa53ef83b202d29f6c0530d064b929f5c4c100824fa618680aca7cf13948c353d388be11749e984b4a7cb16ac3a953e390be029a9c2c04727094f868b2808ca7bf1f1c3a953dd897a4f6e3e586f0a7b312e42478683261d4f5e023816127094f562888450a7a716ac33c93aaa7a30f1c1c853cf862643529e6c1c5082609029e5c7b30de14f26029868308c54f1e4218841278b1e843fd53c388161eb43fd53c18cea23564a888d4a77f128425686f4a77b257445153bb817a01b41d653b98a5a118a9dbc6b90e561bd29a5c4d92695127e446849ea76b4bfc22853b3891a41e29d8c04500ca0b449d7c16101194eb61999104a75714742958752a753164c0b853a78b1a17220a6c15f02994e961f387470e9a1e9c9d1c68d0df14e8643380a0a73f23f4478539d8a9e04a29cdc039090a42749ccc25f08a54e5e023848f00d64e1422f845d012219e4839855d08f94e5618c9104a727101c1f3539182f216bc2d890b305e94e3e25c867f0df21dd4231538d808e14b49b1538b8eea1f429c4c6f90bc2118a9c3c04b061e02a29a9c03d26a54e16247806b011d4e0e3f48612a703031c0ca816ca6ff1ebc941537d875a4dee08f812300514de684880b4a6ef031c0b65375874e0b629b9c7b50db14dc6182936d003202a2366c6cd0b994dbe00e808ea6db0c1495550ab89c242aa9b5c3a107ce48ea9b4c52d08b94d9e18c90a4a6cb1de43445363892611729b0c2d901194d7e3da86d6a6bb157423c488b8a9611da424c2f105e609141ed8849111605c292bc41324ad4d6e97f8452a6b31284055535782c202529a8c04b26a14d56963808ca6a71b544b4932aa6a30c24054534f860a02a2877c4bb21dd4d3618290d4a69701648565349886209029a3c94312b14d160d290f2a68718fc30a53418e4e185c348853908dd4cfe26f80710632030a99ec24900514cee0cf8035014d4ce60288462a66f1a743315335834a4ae2999c01905e14cc633e86850ea54cbe2d68976a65b076c46b532b8a221152994c76d0cb21a22993c7e9107d4c060279300a64b25d43845323808e01ac24780908023423c2c9816d0022233a990c593018e05c298ec04526394c7e34887d90e0d4c76168808ca5b3109496c531b805a028298cc4b700a214c423153178b32262a98ac0590169055617f8f02828f051c0aa83aca627137423c5311867e1394060425b84b62112986c05921494bce25682f0a3af137c8eb52d591da1ee2962c4df00e2030a95cc0d102014a162d185a50cfa1d4a926c0a3247300048525203848e228a8fbc323212946f60ec89632323002c05a51838d5a0c8c385517f8c7616842708618a2cb0b3416a83aca277137c03880bc935b136c4d650e3896e4c3a862c06b088a4bca762c4e524b926b62d09164934700b4962499b80ca43124ccc09922fd265604e9202932702648de484b8072212a4c5c0352305260e26392b89303131c959497f8eba44ea4bec303261925ee21f92d492f31394942497789c247da4b7c4e12471258e04e91909107064c441495389b6438a228c43f08a1115621f845488a710fc229446f888211ba0b8c09d02e105be04e816e88db1104236416d813a05b205cc09b017102d604d80b488d7110423540a181320282052c0990149029e04c80a6929b139492648ef89c63b12471c4c712f118e6270863890ef23bc43b48e191de238245cc8ef1171221647788849143262c450488f91c6223a43ec8e310f921ce471887291a726544694013932a004a2cfc94d0b3d24b64a6892c924725344914905929a2412448c94d1121091e4bb824692a325dc4a94943933625ea43ac99b10e9211e4cd88469277266c4cc493193362542066c9a3019924364a189ac9093260c424490193062402467c993119d21164c988449217264c4b74909932624ea3a2c9810e89241e4bf874491ab25f43a246b792c61ada2cfc9310b3d127e485849e91a7242424f48d1921a127a467c907093d0e7e46a839e9147234c1cf48a191a20e7a44fc8cf073d091e450824690ef228c1234875913e091a066c8750199211e43b80cc8027211c00948499092004a422c84500254256269809b21294c3e023845ea367110c8d9461b8886186a8adc82722b511fe222847e88ef111423b506d888a41b2284c4470a111176221845ca0df1d9c837447d888a11f223cc44508f1198e224866288b7110c22d44638886118a230c44308c1117e221845ea5f7110c97d52a989ca4aa28e3c443238d44161859104a0f3110c83c530d8666079406084ad22014c2e28585e492e701c426f90a2927f25cc49f51838132064c0639183014d4c2601182e9030d4c1e1819100a60b01ac0a98043260712440475301875a05541c480fea5ff23cc42b52fd86060a2a97dc053096e14bc3428462a5f3191490a52f789ba12d2951c5a525454bd6222848d238d4bce02287eca5e312443228161012a08ec977c2d5059a079c976c1e30759485625b9214a5d7136c8b252e9894212ac2f252e7866e0eb24bac94312e94b9625b92e38886149423152e186060ccc12582ef220212b436492830181))) (q (ReplayFast.packedGroup 6 0x22ae49888aaab2f12cc2f2559580da4392ac9c049036e02c2a38c02f28e1564628d85272881563e2d6958d835643caac5d5891342559aac4c02d2b0f06740505585aaca13b2ac1c1b528c156062d38186aaff058c0a783aca70713849c1557da6f2215287ac1a521e955ee1228012a87f1bec37a87a3287d14be27181f1017914862f186bd0d7614bc2908752aaf300b40178d42aaef10c41bf557592d61b52ab9d379122155c631781c7099a55ac276556f90e6246aab6c8cf122155ae4889091262955a60e380b4aacf18bc276556590b6246a44fc013108f211c44f55638fd2185aab0c50929d9557e02e93f9805a4fe2aaec7cb0bc5556e341831108c650c437a490192022452a13c6b90e560cfc27292a9284e1bd2aacc9a10141555e92c85ceaaab24642775553805a422e36a908b014555464d080a2aa9f164c469554d83e24c42aa5d311067e470c21582cf06e9552601a80a2aa8f0d6c05c88bba12222ea924c4452491551600e8092aa8716b410555418d721c8a8c4c03309a6121498a918908a554663bd9518aa7f15e490a553d85a60b2c135953b819e0eb2992c15d0201234699288d0aa73127c0b855378f661be2a9ac7a707cd23e617e88f8aa4b13049f448f98d5a5494a6a426791f2099aa99c02901e60a3aa96c3052a594e7e9cf8452aa634b9ca97c1ff017954b619980ad017e129c00f82f0aa5723cc22955298cb21d4aa72c5ab29c9549e2d585a929d954964b588d0aa47235c4c85521807e19c422a551f80c6134c05a551b8a9e11e291fc03308a248fc03e45918b22163c019848508d601f4088951aa47f142c91f551d8c3e1622a8dc45108a611ac236850f0c9e427a905c5a1036e482aa8cc281071d536e29694daaa2f461c206924eaa2b138c1009186aa27180c29c8478a49313749245511864602e24cdc4df00d6435c4cd8478aa1f01ac222849112a5535e02094d6a15b1364856550d897e06bc055550b8a224f5449b93a6aa130edc3c2550782ca4a22a82c1c502d9540e32f847ea9ff53fc07555018bd217943ba87a30ea553fe005807ca9fb031ca5454fb8f5a102c3fa54f980b200f4a3892ff27a953de2048186a7ab00f49ea54f589c607ec8c354f3862602b2a78c1c5044153be2d885af29db19e433f8752a9d724d49d354e9a74e520ca73c8731271539636484b4a9c725d4438449b80b2126aa70c02f00b251c442b88551112424424d54df838e4c52a6ec52529b7123422e54d9860a02c2a6bc305015953563389478a9a7123c8e354c980ca4b9c8b294c8a9a3010c29893190202041c3bd8159071d533e31b85e2a99b12f437a54cb83ea07e48b283ad2993056494354c780ca428aa58c047088612e4987845d0cf250c4a5893aaa98b05940a883aca987217c8e254c18b4212f431b85e50bd2149c28d92338f8a510491954bf8ee61a22a5ec5a1216d52ee26a88cea5cf02f497380be81d3008c062828d070203a2a0bc24b282d52e60ad94b780ca4c72944c341251152d60ff820107594b9e20692e6a96701140329096a74f18949d354b18b6212d2a57c1ad295b03440c354ab90ae217c98d427384e600a2a54c1c90b3205b2a53c6430bc54fe60cc93f928e1488e0ae9222a94b1a2c23f54a380da01bc1d654a180a612942d885af2662118a952c1f92549527e4918906a93b13d42a0851722aa249aa4dc05126d312e49b4549991ae24bc2a090830b1e172244bc8970441525e998930ea92b05649635493803e0a32a48d12311520b1aa47d2472155052e0ae814b075950662229418a91b071405a548ba906088444d886ea223010c88852b9835a4ae2a44c045011d521e03a83aca907135ca41449b838e126c05a5485818e03aaa41c1cf01695206068804328ff14a40ad81008a8f151c284547d80c6134c0e3818f28f702d484980a0a8f31ab436a52fd84964bf2a3bc3e5031114ce25e87cd0a6617aaa3ac6b921555076a0e8752a8e7016403e5445a88a0282a38c13300f951be36290aaa8db0bc417a946b854251a6203834e8c47188c2e354638982518aa33c04d061a46eaa32c4c1062a012c0585463861a02c2a30c4c1062602baa2fd17d2655517617d80a284b7094433140ef84b603baa2dc5390a161612a2cc1d91315515e19782f0a8ab135c0ec80b8a8a703fc3be8100a8a31e9c941544f83e2138c8c3544d89ca4aa48e19186a89701948eac4e523a951262948102a88f058498e5445a2fa114aa21c86b10be028aa20c6bd287f1aec3a95429897a50a2a1ec0ff02021df41c7543b818e064c4b1543984a21a32a1bc28705161a041c854358e5e1f2c37b543388da0c643488720a8631af435d93aaa85f4a8c3a986bd096950b6469893ca857110c25c84b4a8531bd437c87cb0e6d509e8948720a84b152428454238b620f940c35421856601fa8f6c05123d9507e18386f4a53712e494d53ef89ae4fbaa0ec0d30a11506e011828aa8331ae497b529b8d064a6a9fbc2fb057a4fdc84e52d7a5ae0e428bdd091272a4252084c46d22f64252081c109002e040aa0bc30b051550562d285a707cd504e781929f1e71504635f830705e1503e00688a4a81b058c12153fd897a1a0433d93fca8171f143a9540983ca030a22cc4b90cf219fc22c92a30bd61b7425a54078b5e1d4aa02c3492209500e32782990d32) (q (ReplayFast.packedGroup 6 0x5a9608f8028ad335a7c2e9823b2d325a8e2d385a1095e5a2c1068123023e59841718028ad43169c2d084a5095e10a421880ab041a048c08f802904960b8c18b96612d2659f2b4fc23b0b4e12cc9bf82f504a25a6a2e9c5a7047612cc00c85d326fe0bd2b4ec4831d4559b66ba86711b75174eb3685d30476169c00c84b326fe44ac38c825b2d374a8cb4cc7c90a4e179ab36c5a10476169c00c9697041a5a4c951865909560494836866505f2168c2d284b32d361c8418c96990f960c34a7685e70a1600ac2c582431046161c24a80432cd95a661419698ad370a0cb4d45d3896612ac2e982832d264a8c32c871d2d371ca4b4cc43d048610c48788316ad271f243bc85e68ba70be411d85a10b4e0064b4b820d024a005425984ab2d261c8c19a96990ba6090c4158582ad3312cc25587230632179c41f8839082615c423c80950a4a5a6458a8b5100f22b3ab4ccce319f6341c2419554ad2f1034204912aad2b0fec89149a58f2a576c3dc893b13495a4e00c823b0b4e12cc9bf912b04861c44417825b2d23179c29392a2ad1f17d4841568da32a251ab45c40d2cc15a2626680b8a0db1a748365687899a13bab42d1a509dd5a0e01e8450ad0313bc01e9606acd33b84b3480c71ced59fe17f82fd1ad559f625984a50e521bc2a84c75d2a1159ee46c8996acdb59e422a88f111f6424443380a32cda42546d156799dfa38846cc901f28b23a62b3bc03923161142b3ac4c709dd59ce018967180b201fab37c251254559b669b95491b9d59ae02780fe909710fc425555586ba49e445f9554acd33f0cb328e02904712cc2558823106a1c72b33d09121295996a2a9663a11a258ab30d23b2545597e38c8711107154ee027953b020159769638092acb7005c00a812888e315542388588acb316942d384a5095e12ac1a492e124ba4dfc8e8912b00323d0a92ec23d2bc24972b2bc50b2ca5595635684cb119d4de602c937910b9594e27986d50902199423056518fd24802b27c1c50a72181ab26c2ff0dad592e0e28614ac9301c44a956478082023ab22c19f2c16590e86085c8ac83583c241963f922623cc9ea563d922e13c2b1dc58d0992234ab1cc43102c2090ab1bc55b08f158d6430885f11ea244c22884ed0a16187c2f35633899a4c522f6c06308d9179e2f384a50bd953860c694e0ac63063c17f80a4ac1b217c848960d014158be0918119011d58b63d395ccac5700e4ac35629811e024415094c4ac4f0104a7956258fb61812b11c3d305b947a68f480a6ac43018c235561f8b5a07a430a561d808e123c4cd53818b264e02447c88f1271586e2289619926e1722b0bc15300861094215943d258e033c9f056158982439ab09c9a109e158460168059261a02d479c807d07f2043c1a982971345583e2419566ac1b000405a560b806a067c050560980ba11aab03d1a508a121e601c80a08d9b1b3422a449b8266063406380eb10f24244847849aac0b005400e85a7035e12d40c382eb0161580e0478091023245929acc04126b2493aa79c4c129e5580624880930ad211e2affc29905891bee89882868de71bcc25386faabfb1c44afdc2ad0d4557e603c9144abef0a8416c55f580520a9c1d655f38f461e9425a55f18d1a1a249b4c051091a4da23efc3fb0fbd57be00a801f051d57b61a681ef018157ae24184ecabd3110c25b84b4abcf12fc0da85e4abcb10fc244884a95ef1b149834af595ee2bd42268afcabc71d743c355e187fe0f9aaefc235086d577603884df017d576e3ca87deabb31d841dd9174abaf01ac23c8563011d57563bb87a707ce0e842039105071d574e40183f10841574638787f8ab9f039409f55cd82ea4a0aae5c4c909d645e430048e9901a0ef43c288e90841572624c891509dd571e26684ef2ade4292ae2c6b90ded56fe3d087f6ab731684adbc4e10969095612a8cf0ab6b4a8c3e285e2aaf300dc18080a2a3df0004050425584aa3fd270ac72b09ca1c8212acfb9092a4d3424a848104aa00ac01680312af235ac296824b0606118c34186852b6a47bc0c595b72b71095624a848104aa3852adec62109d538562638d8d13063fec6c68e15033e014474652e186661b142728d01262212d400f81e525c14b9676891e11ccd47be26380532b6a38560c58d8d1ff6067cac581971d1a3cf477880d123dd095624a95bf25ca56f429284811f0a363404c805d0882260c4c08913122a217c42c80a300fe01f412a812b0026031406e8e151d194b9602992e50d06401a970d37f225525f64be92e0ab7f56fc7c28d8d0602028cae1c85f12262602ae0c6450352178c83f84ab0e4d56fe365824b06064becadb95b92b7b062cada55bb92022602adcc5250bd6485432187cf0d924b4aadbc303049612cc2d385a522020bd419883e6ab6b260c6c655b3861e02c2ad8c19d2ab2559aad7c4110ff556b631684eaa87f1424a1f555d8c865572ad5c7b30bc556a635587b30ded569e47e88590b21569615891c2ab4717942f6858b0f66233c4b286d6a1a3012c86855a192b624a434c87430a8155eeabd828aab3f216491f459180ba16342c848c7915a231aa7bd4f721e522ae16188ab0ce9567602e93f9006610fc42b88ff122601f423584ed026218a410d80a113322184a4e88f50eca114a9f8d3f10ce9566e25986f4ab3306a4498c5a70bc9) (ReplayFast.packedGroup 6 0x4c544348b0c8523193c1485659831e21e2ae6c07109be11e2ae0c4891a41524e1e78436a7c71334278535b891a116a970c48909d94a8600a9492a4bb132c277520184120e1a8d5c4b708c545ce32295e6a01b134cb104d8f899a13b25a5c1d926292d06025830901592cf625b845a96472b7c570844d15cd2c8625f81b5015d23ae3ad8784916b183420887f8904737ec71086711c79175e1e1810f11410ba6998827780a6118a114c0592afa01fa0b8c0c7006a0ba40b8414fa4ba363a02ac27700aa1f2411485d7029e08fa114c5a70b424dfcb459661069208a20a7c05504ee12cc255842f103e20bc391814f2889175645a88ea8507155424a857e84530464106411780664d6c5864055845209dc2d285a7094a2c8c2ea805527c6045c055801922560d0c5a0411784522c8c2d385a527c64034293966080ab2cf4591822925c20a0c13b85a50b4e12949f18b2108522d2c4b1830b25421de4b30966f0686208ca228117028e01525a5c2290b4e16949f192e123a20d0c13b8b211683053c8f54b3d82c609da59dce2b03b23c22141c525050522e645c896085070a0c591c5e7036a2c8a141c277094a1f2c2eb87c90506484c02684630d12094432c81171676169c25984ab2cc241fc3934117895e046c08b80289677058ca2242838f921f2c2d185a50b4e12cc25284ab1676118c998828296771f243e585a50b4e12cc255801900a62cecb3082f120fe480418b4b3b866a0d1c18b83e705e90a0e34482510cb22cec38e872120fe0a0a59dc72d10360c5c39382f5068e0f9a593c7c90d112c8e11482770b4a169c2f392e127c608cc590c843201a1ca48e84b11a58e00a2586c489006601f257ac0390145239626690a4911b133402c91ab214908a613b81570f1659bc13b83d70b4e12cc255814f0afa15a42ba92a3288a48ec178907f05f21c8c414827702c2169c2d2923b07ce0e9c25984ab20fe1c8c39690eb094a16842c584af041e1ff42f381b5045208cc44695c10d3a196422d8b212cf22bd44729173161a2c441aa8b4091cb2c2c59d8b4b07720a5c1aa811511c92c368b9844d161a0d5459e4b2196422c9c591844d2cf151161a1834707594a863e5967ca4bb0bfc7dd482386860d1c0a6428385ea0cd418b42778506169c2d28277036a175c950882306a2511413b818b24ba208cae682ff014a219445f82830bae0c643c5921b201957369509006a88b47443c593e2a4bb09dc0da8d8c90470a0c3c58822a37b423c84884d72379380642f8ca9922613ba411d25d25420a0c25584af094a12cc2d385a504ee06cc0da888d0bae17540c585a10efe4b849f191d106320d1c8068d79085e0e3412592fb05ea59a417c827504fe21e49aa885d21223804266930d19c2208c654525d8b4e12ac25784a50966169413b81b3036a22342eb82830eda4b846bc85d5031639fc01a80a110be244c70084cd24ba13ba9f1d07f2bc220f2970c4310e5a210a950c283095612bc25284b30b4e169413b81b3036a22342eb85a32cfa53b44b186650eda0be40da81b30baa062c2d385a10b163634b3c835924bb12042c449638e525712141c4ab095e129425985a70b4a09dc0d981b5111a4974b30966f05060bd417c85d7036a062c6c6967d12c619942d185a529da38841ac84810912120c6468e2b00d64b824b1d67d12c64a8426b86650632168c2d285a7014a217484890a500ae4f8c970848106b253b477e53e38b4e5732970c4ab21ae1a7495152a18b4e168478a49638632208c2d0900090475154b32886b000a4f8a1acc03928890a0e25584af094a12cc2d385a504ee06cc0da888d24ba59bc17a9661066a0c5c1ac82832d46090413c8347068617542d185a1266210bc25784ab0d0e19648f5882326aa258c039847f20db04840144963892a41c42c34359a4ba598419a8277036a12ccb3782f5062e0be42eb81b320da0c6425584af094a169c2d2888d03160d644b1828d00564a8c12d87190e221a7441f84131b1a169c2d080a710ca217445f909125424254266930d017232bc0ec8d04a5430d74704496389664a8c19a834304b646c4b2f4359a4ba598419a8277036a12ccb3782f5062e175c0d9906d12c60d641258045051941b689f8391079640324b1c5a30b4e12ac86280d9024241b4951435985a60acc25584af094a12cc2d385a504ee06cc0da888d008a497412582f505f217542319661068e0cd418c85d703164a8c12d92c70e321c44014883f018a104c6c685a112c63acc01a80a710ca22fc950885d2122219445f8359212a3f324b1c5a725c239544b196651b91258e01c80a710ba423c4b18dcea5c3169c2c5803525c2029c42e90912b9b377484a8f08a5c300d4053945910ca22fc950c3591c1149762d385a504ee5734af08240911b0d2405f92e1002a007c038806500de0bc4895907f07ce4a8439383a10e5244a418b86a505be0a343a4839084ef16942d384ab04ee0d24b2c925d0f9659f49bf96932cc1174e3c783ac85d3223443180a684ef169c11d937f04ee0ba42d085a70476469c25982f505e6092c12785d29ed70c047b54fbb9f760bec7c34d8facfe363a13bc5a704764dfc13b96a30f925a8412142778b42169c11d82e926fe469c00c827722560d0c2e9c33505b10ba611d85a70b4212bc2e9969f2d321024174937b0419)))) (q (q (ReplayFast.packedGroup 6 0xc6488057dd89764342bedc62f0b9146ee02691baa39f06b48e757d9891e4c3abebc05329b95f562d294ecafa70174586563fac7e559abe8c4c7090e5b32be7c2fd29a9533e2d094ceaa17066ca8557cda2ca0252be5c58d2c89487e021921ea12f011484b57c986464322be3c31705e15f168be933aa8ff056ca3f57c3ae5a2684ba1516780ca459abe0c06b26054d66032804101564d642509628af7f262446e57bd89b612d2bddc041269d5ee60c197b7895602f2bdac30d16415ece26a88d0a5a3016496849a380fa0fe414b810f13455ec60788028af5f174425a57ad9142252431a55bd899256f2a66c6bf29995e2e264978aa07b4cf481e57ab80b2520abd4c58d0b95214e42989970f7148c62239230af4f12fcac981b7009203442d39261020217ac3bb83c906120e3aa7ec18d29f95e960d580d1247d54de2e586ab2a6d53fe18a86f8a39b125c276487d8c5e122401985110266066c8e6885b10fa53fabd1c1ab24a952160c69484af435b544c0579f80620af4b82579dae624252445c4db0a96222c98f8616af3701c48b857998aae11dabcbc60d0fed4ee602893b8a1eb16b487a57958b4e06a497c5793861a4352b34c5c9099242fcb3457918d7e0bc2bc7c4d72a254f2625c93c8aad7011c247845ca9bb12dca6e537f899a55acab34931897e24c20bec17d26fd099e1338452af1b4f5409f578b8c5213b2bc4c04d0a4a5ae24a2c1cf09ae18942c68944af0f152c2c05785899a559abc1c4d7016952ee2c694baaf030194680548b839e522a361c6c307cd5d9e11694928e4b136c27086a08e3f1c94256871e84135d9c1049508aeff03440c0533d888a01d499e577d833e33b2bbdc68d09721a2238dc54d0c291c5e38b871b09692bde19a8af6aef31e643dc57778ece0e12bbac5f7028903ee3be80fb23595dce36887b6aee31d64bb7c3c10f095db61e188eaaed744244cb57698eae1e12476c763070910861de87570f32108447687b6aecf1d741c15765878a5d8e3bb838eaec303d40dc575f85a20a2abaec79907bd5d6e20787f8aeb31e543f05379899a4de498d571389b25c4ababc7c52de523a63ab88e8a987530c48957558f3a1f82a55c02d00b252ac03f4393878e1dec13d8392aea719941ac575180be0184450574f880610daba6c3cb07215d2e1e58771071d50ce2699432ae932724014518d83ca069c8c680ab003a128405e5177808645daba3c2ad069d5d163b69192928b2514301547f80865514a3f48bb817222ec1ae5743833a0292ba0c61f0c315cfe1ad83b906b95cf60d780b0a8bb00dca2e573b857a0bec1b057398c5a5bc2b9bc2bd06b55cd62a7869f07595cce0d590e6ae630c649174b4b89ae2d2a916c44524595cbe45d835aae5b18bc278572b89621c9ab94d56509e55c9e3888732ae0b01742439704ae4b137c038913b08f2071429c8602ae0b5c144c0520989c607c4904438d87920e32b77c07112325bbc4ba849d0e0d5c8e26d888aae275c4c85257218a965abab8fc4a705e95c761ed9270ae3749642e556aba61a0a5c02c80b5005a01f408783f92d555c662588028ae2f056c943556daada13aaa96c3052a5959262229648ae2b017c0e580b4aafb55f403e554ba552552a92fc01524bd5c4e43889750e155c4600f868b21ad5c3e02292fcae1b01ac86b570b8cb21a824a2c94510e602d2b84c1c50256187c1205707899a01642779705aaca01fa84ec4871302559484e570380ca0b541669701a38602eab7fc4bf035e4aeab7ec0d503c6060ab7dc3c707195be62d691fb89c247eab7bc2cb04920a1ab7ac0cf02920412b79c6810cf61d4ab78d6132c155bbe26f8919122225d448486050c02071429c80c308fe0c64348870caddb1884b75c4c909e111ee277847b09e55ba626584c920455676263959cab371294acd56e7808e1182b72c3f511ad5b8e14c96e18c9e1a6ab6fc1cd26295b7627280710d3a435ab6dc4cb09e158862699620a4df0c2c93753c18d5a1ad49e056d9934e1f82a19c063212223f4a1990a4aa5b0ccca9680ad002a006497980beaa5b0ccc25084a7266654b29d2c6bf015a006417882f506624e92b6bc593032205b29b1c04109764d8ab6ac9670da95b4e019848908a15b469279629aa2e58a2b67c03908a1592e32786b1268e41aaa89c58d121242443129483039e015ca89562191fa42440319621016a14e4b2546db897a12cc36d85eaad9b017423656cb8f661b4ab64c2ff01455b1e24c83010da94c2e0c5930aad8b0bfc72256c3a1365762b60d0cd08b54e862e593a11271590e0f8913aa2e311142468952854b0a2c14782a522e1573e8c080a0aabb590c052473d8b42146625e955c8a2b146439e851487330ed4ae74145822a420a09ec145073204f23eec7950fb95afe01180d52d7b5a5c10556bb805a5a9aa43c073290d5ae625d845c926306bc49856b787560b7ab5ac4c71c015ace4c88786ad63066479f56af8b42136c30956ad89120164266885d10c2424442c90a5016a01fc586810f07f20a5cb55c3bf223d5aa60268462ad4f01642669585ab0a01f2b51c15b0b115a86838857ead3f13442355699804600640825693a2860b0ab45c24b051d59f627a8516acdf231c1c35669922e13b28cfd19f01414bde22292f6acc309844bf48cd85722332b2fc059099a) (q (ReplayFast.packedGroup 6 0x892c68c2d305960eb2c67d12311520b12c66c119075959ae1c4966ab19742f426388f5122a615ac64c029019e4a220a4c149019e04a2c63c0bf095212b4271802905ee02ecc43c11f310d572685e803f0ce20bf447a95c9257d631635692beb187184441e58a3808a0b4cc51533f838a4cfac60c023050d62fe10098bd869a4b1281ec1ad239e034408381f503f240f2c45c49109be622ac42d885258a100c208883cb10b103c200883c82f71114022849109be019423c854f2a1e092c0bd5377831a4dda9acc48909064d64c428d06b167164cc5958bb80e21224240986d2dd6330a9acc481310a62ecb6884e309ca4d62c5dd8853173120c6d1588589be621230ec61d0ac61862c5bc4bf036e484ac5ac4bf035e484ac59c1910b916256c4a86430f861f248b08930b16312fcb9e58af813a166447c434b869a0d2ca6248f9887e23e2c56c4bf168162ae04e85932e5a62a6b2a891080235cb40088910ae831ab448989712db61c2c3ec9740b14f06bcc52c5a70bd5628e1c48286b13f0274c4f58a183921664301449f813a166424f94fcb13f1664468589b8336626ac4ec0d103560402c4dc511274d62660d798978b4e0612c4ac4bf035e52be32194aeb0c30274c3058338b5a60cac49c67105fa1b52b48d6912f9d62468cd97ceb11f081c0b98028a6b31ccc240843f0912120cc378d071b46410481c904300ca01049ac86292db6023c5b289cf0316244448d812b0ac6595444e82210bf62d82152c3090096092c8ef82a50cb25fa4343877b050d05ee0bd8028b11b100c219417b869244ac060817b2d2e081ac42c481310a01c486b869108f214e4244988b18e2330c6908ce330da254c2a784c90c525bac48989191222466c4ba8909311a335c17e86712f9e1b54691849d0692180c0e292c4b11b01c422283090096092c8ef80291a461ab4384831931136224962588bada23632c44c2ef310f10240bd8206b10b120424484831a0e368cb68c06500825b42b6ad6d52dd5602e25f980aad231c244858964a95f5a442f44ec98b4e52ba729c4ab094217ac2b585e89c8f100c1bd48839106391c0cc819f1d91391e4418e471ca509ce1428272a837005ca0d5883859e0e24144542180ae508492f552f838660cc0df406d80da54bac40c445092a2702c3fc4a509661bda973c06f25cd61f677a81971ffd1b6e25e86f30db61be2b0cc5112c324f52c3dd781208661de2489876a2fb029c8be8450b0ef0584c3b5879867607bc05d587781120252659c5930b1a32ca443d3d5110e4e02c3ac4cb098e342ac39c48320654a1e0a99286b0e3131c2648d0482471cac09157c5af8a4f52c12c0392aa35544277541f8d7e507a7b0c6210c5a3d82c11cf53033e397aa64c0892bba0cec26f982329910226aee833b2276137c03282d5304a022486b8479024a4202c12c2d52bba0cec19b913b09be1114bc08065133660b423f868b304961be2418f4ea85f12f4a17586d92a63462b24cd0f2c92340ac35c19d274d61a625e86f10966178a5bec4a116f9619e2689608b0cb601cbc55863899261862cc88ceb0bf52dc0b2953189c60194a98585d8b3207240b7585b8d7e0ccc17958598c5218cc8275857890613bac2ac4832ce9614e35f86f0b0a31aac467584f8c9208f2948c1a903ca4a443eb584d84964e4ac25c2d30119501e2d89406b0931cdc37b539385ea4e4c1785847851e575437c56eb8c525baac22c85f3079610e265972cb083129425986f8b07f12044a9583d92265bb2c1dd613014160e627181f1018160de03780beb06b138c061583381a20622c18c4a1095a1be2a61d4c309e560be3bd838ea7771d1c3a6868c9c2b470c9dd4123867e139435c8e151a021c8c1bc837b0182048c20883cd210160b609283acb0570de41bd9829879a0b72c13c6bf05ea49bca1c52df89aa4b7ac12c06522ca0224b52582382924a1a964c665259160863ed8b76b03f00e4241981db00e59d2c0dc45330334694ade58178cca1ecc379581593425cb2bfac4992fe9099e01f8266a72312cc9c84011813a0042bb9c75f2ee54936266924c8843203421056bfad7e0812b02c4bf2c09583e263960e822f122408b560180d65802a2cc59928b105c60c98170abaf1244aeb55ad899656b2104c3b70411604e3ac8786893700bc24d4f6b85fe3daa02ac64700a9577e1e295deb0230f54afb4e15867e38529fac43f27e94cae01e932aaecf100cbb356f580865bd2b7bc0452ded17b626985ecaeab0fdcbaa55e3876e578aaf6c4e52bd9151e2d48546a41712fc90554db80a2536a997c1e9265d4c860ca9320a57f4afc2295593897e564a937c6bf24dd5ae602696b8ad5312ecb54425b8d8e096ac07c777235d2df625686f696932dec5a4880d16f96036c0384eea5af4b5c144580b8b4e4bdac04d2d90485601e8d28452b00b06b4a40580389b61114a5e580190f2217c48984cd2fff18a427857fd8b4e06a42f457fb883a0d72bfcc401069d5fde2c68602afeb163431087032dda45e430257f3834a079cbbf83ff04795fc63bd8686afdf0be49554953888a254abf6c04302a64cd28aed15d0e395d7e022975eafd7010c22280d12e2200a2bf4c65920e55f9e31d85e4afcb1244888545f8072517cb0557e38c5a13c2bf0c7b30db14c2eb67930b10f1266621f8998afbf) (ReplayFast.packedGroup 6 0x3c1e47190311f063c1aa9ccd210082459c24890409f4323e47d0944b25260d248ea98392bba00546828cd11e8642f4c0c8d029f43512c8eb8d0891f3131c80388f91f422dc6a9c804b16e154e621f918d1e8664b405480ad031606c4253992919de64c4c95971d2a7164c6ade992f922623cc9ea8c96aa7334546588c9d0d5a02742cc80c72a7164a605684a1231a07c431f852f003e64a2c96c30916e33334c708b70b2573454a838cd2b25302b425284a70c320bd43d693929f43119427295ed25520d248ea80c1003e0794361d12b20fe1b0a47cc43f289e010495e918d28964814c9488f92b7a244c48888f3217a3ebc1048ed091f323e478995071dad23e6263809d0b32414c47c8fa0b253131c8249005324f3e0c3568b711db13e0e2c9809d200a23e47c15925802a4752c91c62d09e5648649788852f19647e0d981008e6b192439a510fa382443cbc6591d80ba4f029f8c91527e263d642c90a8a7e300cc48988f308a65b4c3b2891510b2244447e805d2c1211b4be9807f0222193c16093f12f194f0601993c100fd5a96b3e96a523814f06b04846d2fa60444c7a4651899200cc21f84ef2e0a244c48882bd11e6234c47e94032da6114c32896090eca14ec9e0591b8d664f02c8cc81f220d645e25584a101f6603c2f1584b81f60e443bb85e682bf01140af984ab22b100421a5913aec6040ac88c0cf0051643e21f88fd0b22233ac86c6ab2e39642e35684d1119d642635684d111a5427e287850d213d641e4968540a6b320dc21c451f880a1fe2069c51f01a5205e027903c854b18c440b41d183a24d641528d8cb20b3f54c308ee2854b0a947dc59039cfa6184725459f8b3e241ac80c913237d442e8e082990272442ac7fc3190e3d63f62cc8604b1f7559497058f984e200a2c7bc69f08fd500e02e84c70066244c488891511e623f442c96d308a65b34a01807e854b0a9479e58f181a2081a069c0d30a8d637633298dc854b0a94c7890068e8b235c27b8744902f10743da8816b1eb420c89a91c0b1b3564cc6c82f9202563c6ae48f84b1d70af47d642a599e2112c94998ad31d6260492e978b09de46fc81b904d098a0a92c75c04b0066244c48a88f310b2114c33298eb31e211140388309049647c41478029078e3a34a9980cf24264a24c79c4a7245563c601984530cca47c415997051fe963be1268662b1db14e4c5058eb8066114c33298e9826663740404209813a0822c73c41d0fb6204ac71c07131c5639627a949f2cf90a9603882a531c7152c23f58e18d5a33cac6fc6ad0dad637615991f180960c248f858db8d5648aac6cc4bf036e17aac6bc0df108952b60d594aca803193ca008698b1ab25744c658c5a8e2350ac31c09d30c5623e4a189592381622e48988f32cda114ab52c92312bd481602080650612092c0568e270942128ca8b9187249e00a408f9204aa470eac1d38249311d481602083ad2a4648140464225b1a20892b35c7d90e4d50b604e942c82b30564b35542d8b3250b4c505377893a4dda104c5932ca907469ac988b1b1a08240e855078d5a2dc2104c2092a0e512c225843d3189541eb52950702ca054494456a58412112cb52843d289663163998b6d2df719c479556a580ca010404682d30596541c1a283ad0612092c05684a109465a948c3552385420b4c1d6520587924812a83d24f095a48aa908c67131893dd606a802896e300fc33882fd257d1fb62bc85730bc508261048fb8883319c47ba44158c5e3f52104c2092a0e106420a808b2da22d4427287328833131490888e2882b541c15980650082023c2778919117e1fb425084e5015a1ccc17082f9159e2dc41ad8361043e0a7420c8415083a2d942b585770abe2d6c5b98b612eda0444a91551584ea5bea3f6c4ef122623cc85e8919117e0acc0329517230e493c18c835b1f0a010417c80ad0946634408f87ecaa0f08240208065011a541c26288e32a2e4aa4a625507a4960194020808d0ae615e40a8820909de244c8cd95072a2a13943998b650c52634e3179048aa2b0194020808d02a20594944924eaa0f010425f8931015a0be4a8384ab09ca178c39987b316ca1b5c31486ad20b9541ea8b8207230d0826a83927909de244c47990bd04123e12a83c4e3249e01b402080652a0e02320e8cd8d31164d640e84ec78996131c82341d183a223d448a844fa4f213ba0e8c1d11ec601048c384a1015a0be403280bb06324f9c27184c5089e0acc7f0853d89de3b1c1ad444f8e66010422741d19ec60744820420989c6545403698d083a3512c7f08733098e010403b844b087e615c5a8891112362274104844f05c2022c5b88acf31a610f45b68fad20b6419401f86730c521a542288b650aee157c5b98b6107861e1c29e8985131e448c42781d10281634e48484c7038a0b4c16592a51e36416c83298610c521664234c6ff0c09113e5a88065011a15e45b2835f8c52416a104c4c730ae246445f80650082244c22584e32a2a01b4927831931a610f45b6844f05660a8416c83d5078e0d6c1af8b73165a10741328208889f112c21e8b6d13a6273c21f808d044a2c540b285670ae60ab4afa8b6116b62dc4062844f08d23eb412b8012b1a701dc12998d1011a089458a85790afa0a4c5b28b730c660f0416291410f110896a62808c83a310540e8822301c6))) (q (ReplayFast.packedGroup 6 0x54f209ac17b02dd04b635696c910ca25acb26879710c221ec45f82ff03320324075821f026a04b41ae836106420c74c6740c98192031c2cf416f80ca020401c90072d92217c489886111ea2174847886512d60bfc0368483013e61bcb75903903fe3e6433898932f9e548436c96c7093a410c28587b309e25cb41a4861f30e641f42f381c503f6062c784920f02dd07fe24180392d92217c489986f2dd640e4271806510c221ec43288bf05fe120402281ff01820c644c9835b09960acc821834b0125264e489848309e25cb43199873208a168431c9741208507fe0228065090200e40e281ff03f6080478498d1031e44440498ea30256031c4c580eb093a11344c94d0b83f606e2677c4cb304933562a4854f09be01c42b2878f0f16435c923869f12f20eb2457c913122a4fcca01406d80da3ee23c6d09d2fa25f4c1df829901c60b0c28b8923115d01b6040900700725b2442f891309e60bfcb3b84ef2d8a16fc3d9861f0992131492e8865117e335493c95dd06320d74209880f20ba577489d840d00e201b4829854b08fe5abc3999069055a210c3c683ac99ab00e4b64885f122613bc8eb92788d931b241784cd1878a0eb265cd5592f15266e248899a99671324830499b808a266a658c665109532be31984f2938f5ad405149718c52468a4a0c09d0b325eca47cc04522cd2346763918c8e6b1354c30452f92d651e220cd90d2641074627181f1018502060e88d8d0102120424484190a5e0104671452fa2ce338a20cc41909061224240843f0e6a005400d804100960124763852f1f06570447c84df2bba435c18c8691128223444e38cb30c425c9449e919b12e232e4be78ca692e324d421f809d1f42234c3568ca491a30c6421f8b21097e0b9c25a858b19e61ab44688709013a25c4c488ca69283347466a86ad2d2123e66828d0b195e62bc668488f9f42223c9c047358832120c2448481087e46348b38f431f061cd447c8ceb00e2137c89d95dd08f2435c0e283190a721a4467789c719661884301893d128225d46588cb91c4f1ab43844cb1813a638446949c79a2a32c4356989e91f3459cb218cea8e6b122424091671a4110662448483090264948b391d719d502060e88d8d01021062227d1eb047d0206019843f240a02042278735002a012c0248ec70a5e23e426489c70c42389c35684eb1226244447993d53205389e7748f791d063abc85e49c7938e1ab47de49c7806623e4264843f1c4e64144e38f709c4f1324019843f164212fc32281b505f24afc3388ecf013a6184ad188f10a165b4a4e3c8f1217923e621f8f731fbe3b9485e86710d5a23c495f820905f22c847ea4735889e02049028033087e46347a187350bde132447c8fbd0d5a56f4489891111e6082485e93d51d9e640c0d8935091f310fc7ed8ee30d5a618447890bd08a63dc433293510612092c8f881b1015a0a3c1e384a707221d1c9c94735a31a113c0409205006623e47de86ad0e6a56b47db84e303e214bc0369839325201bc1a282f906124afc33890031ef523e67a18fd51fb664a435682f906124afc3388f708e6b10fc489891111e608249ea8ee51c9607c431f9276889f0204902843f2b92113c00a804b00923b1c2978735099213bc4898911233623ccb69850b11f24f5472482091ce923e67c486ad30c23b5c5908645036a0be480985e68e6b572421f8fab1db2132c356925d013a244c48888d311e608242c596d31f3e142c8b9444f81025724902843f089e132427789111d1618842c688f92caa273c39a89c691f31324277891311e600cc2298665122a21647d78309049647c40568e2728420a3c1e388f89d173d0c8c68e8b0d5a61847874e8b9e86414a47cc4a1238602f2227cff711f24974227900491f33fdc8c68913206a23cc47c93d526a206c47454ff7ab923fdc2658f4309de412481ac91510b2246445f81f10c7e14bcc1c992900ae0c6417c8b0d24ae0d727fbcf43209a3e941849928810302047f04eaf926e3e82328c539038a5fda040c651002a012c024852f20b63b1c264844b09de244c48c8915111223cc45f88592da6142c7fb928d1f463abc78882bd215216640638081206a038ca82913a9fef2c8432281b525d20be405f831931d60d6a763c015002e07940d397b88ca348141078ec7099213bc489891111e62424b6986510c4214349f88ff7227657740e281ef03d65fdc3998341041e4a24abf83af159e0444bc6912f0a85194626484ef123222fc48988891e864634788809d0b32194481a913b2bba071418c921701524d4417c97371f45485e0c581b102da031c7575003aafe336a763d2050066400c0f896430c7e14bcc1c99291d8e015c18c82f909de555448a84130482216490b5205b24a4754038801f231a4aa4af684e506921b0a227c5ef03e2590c31f852f00ae4814227803312262454479885927aa01f4095823b03623a1a902c033098e26044898911122a23cc47e88592da64f042294fa18b2614440ca85c899b719249104b718712040a47cd0050996649a20cc1d11b1a23e466d81d11b1a23e47f08b7108961ccc90284191e0f10f45b64b71a896336a47cc8f91f4254e47838b711f07132c26498752c863472783c43f289e010495e918d22ce12449028f071f0656f4489891111e642f47ce82091da93e0e81b95071f2d) (q (ReplayFast.packedGroup 6 0x60e2b48c9730ba55a362649824acb7189c275564d85f25806680801f25553ec63388fb0a31b07a49754fa18ce23e1260dc6711f5d2db626b88ce8d9b1ed4c6f45d39f422bdcb00957d09021b2c2258483091210f42e993c116da341a2e9d60100721b34051885f12261334365844b087a55f424484810ba6306c3388cf116db058458e809506de2db260dccd71f62543c04b8fa68d9b1b2c225843d2afa120cb0084810ba6208c7158e41231a01aca878161243e38dc04a8dcf0c4e1b34718864518960dbc60d4fa1ac9a55f4240848309123e84691964320853e86b0080391f421994abe84892c9a5704678564d8ba61b2c225964d1f5e19c43988f06ac9b580401c8f850ce23e82297c52f10c9584600f961098ab1f6c3fc8c54ac8701ac84b56118032023ab03c77b23595806180957d090612247c28ff519e201aca2355cf80d611f2ae0c2d12e1d55f6abe923b1c2d568e57b8e3eaafb5414abe8e16a63b4b6498e557d84962bdc80484d905f2094c01c96871226244448a88f32122216422996110cca5d7c67855558d5a1b4aa9ec1b31d5d54e602c957caa0f16342e3550592f63e12a6ac019003e008c0a9808d05aa50f2a54c099289b62a492e542d8c8a40d2a01c85710d658429f9c49d0b8d4fc60ab81b30a52644c757530181a24c02977c30305e94b260688e48a53f0e24a434f9995ee374a76dc4530cca4bf2738cf03253e51ca2e9c5d3259239c4180848102c202541688f849ce34b242e98e17090210c401c864902c2090c9a480950316071415982d1014e21748488edb2a1e4c1497782d11ce13b6e0e293c109063b6c7cc53c18ce24d4e2418f98a5df19c476dc4cd281e02d2738ce711f4e51649778edaa68f0b449ab52c9a68e174c70b923b05f200e4b43891311e64b2422953479c2e48ec99dc3011f0937ee1808dfaa4ff1ab4aa9527baafe162292bc4dd108620fc3c787eb248f521c23c973521ad48169028242a42f521c4a95205823208fa4d1d33d0759174e70b92050ba60c0466b8489242d174e90280391c2e0d44051886512d6174c4d184891a46535466b49a3807225ec4d145d38072028c43088f50e5a48ec24084890906335c68395210c92137428583350d8a1c84391869f0fd655fc2c085890a9e174a91dc0392447028c910c85f12265a1a902ce1704a648148f18cf1242f1334b43920f9222245484888592c21481670b8af704a600e41a889a323c7122467849a38146218442c885d212213347bd8d2300b24c3405a89a300fd46362448c8ca2fb501c0c451618f364d1a863c50b2117581c2775069828e54ea81ac85f11e64c2a366c039033e14449a986cd2675404e2939160a00b01c423c46cd893a218c85f886111ea1b32801c7b524fd3fde01c85e30bd2142c0c5917c9f7b06b4c524fb785ee48ec93d4fad832602827d0c6ad21153e0e26596849ef7132caa846258c4a5ea2795c31921913ba6032815f289924864908139115a0b0a772c649107d3b5e0d498969d8f033cc784eaf8c8a14a42f342478536091a745c1570c8a06cc2f3823d2eca040a724c1570a52647a713d8d700f93356027922298430c5c6104993a54a4b124a0c18f2b9e04b2353c0192f8d167e31e95628b2f1ad42cb88ce86970ab435341358b4e0622096c18f295102062a6965a80db01b4244812d19c604b40368481087e0194a25813509be543c86b86910102461caee81e506323f847ee8fe31dce1ab44a04081810201b4096944b090204d47f0834b0b3e217c48996eb1e69167e26f8065099211e429c843f1fc63cd43568629238a50b473f97eb1dcd0d2ea878fdc8643217c0bdc9132dd504d6096806d09063f3a096c08100da120c24484810072026421f812d02f60c8403884df21ae254c348834b2d92219442e885f12ea244c2cf81348be31f84b468634826b348c68c84cb0d5a595409a96da8b3f137c240807108f2153c4a990d71a321a7c26484f10c3e189c69291eb2bba1c643888cd510810d2e240848302f65702190c08100da12242408483025a341c0bdc03911f2058404a82b302f6577418c90c91f5a0bfc18ed0c72d9105ee15980650072410417f96c910ca25ac45f835b063202fc2728f992f9e410a096c08100da00e480396c910be244c09698bb02f507fe2658e2682f704b4036816f89061224683412d8102401c036848102de04b426f806521ae11e4a8780392d92217c489886111ea21944b582ff03fe3cac7ad96fb31265f3ca9084c92dda1b643558f650a1613c47a987b32dba1a7c30f862706923d9c0bd92c483ff137c03290d708f2543c01c96c910be244c43088f510ca25ac17f96eb1f4e19c4c4997cf2a421b64b6386ab20ba142c3d984f12e5a5b7434f83490c3e18cc82492c520be05ee0bd8589310a53120bdc69f0a92153c3c7878b19aa0eb495187530e1e478a096c06d090205bc26f806521ae1a440408039200e5b2442f891310ca25d442e8099087e04b4a878f5b099213c40bd8f650d5a595409ac5f10e0d04b60408039200e5b2442f89132dd605bc222804504a601b424084df00ca435c34884790a9e543c432897512d6217417f8489013210fc09a87332e22417401484cb0d5a5934b2a94792db61c24383972d0f661d7c22686670c3e18cc18c87d9025a417c962988910723acc41f96010806) (ReplayFast.packedGroup 6 0x2174431908f113653f41108f09025607e40fa97ccafcb0064b0157b98c5e6162bd9d6130145476e25584a125d2476c2f457a989025e1eb8093569317416c75d8f1b20a216344c555d5abaa384aba9ccab0326325ab9bc06b2fc93bce77981971ff95cd602c9470aa87550c0c3571d86624c2ab58d6b11d1d5b5e28d8508a6170b3c16483aca323071c8c896d69e7f3cfc0ce8ffc916322c49858e8d27ea3feaa4ac24510894c2e70b949511624c2c74696871226217c8e28f3ca6173a3425e80392d0e244c42f88f30142064c77886450b4e4c2a36dc6650a161b6ab63c4c72bd55a46afa968d85560eb2b26c5470ea5511e25e86f330fe511c2f448af898e4b8426380390132244c488891510be23cc42c939b115e114c228990f2c4b1d94286991aa83b182423f429584ae0a52969d2d3272522c670b88b12475447e1df8059261a02d414b911e8a6712f429985eb0f8a5072b0bc3070ded469633291a4ac031afc9c955e58b4206ccbf355d5833a3782abed67d0222247aa95c885027d541631f9786a63b12cc2f548ab899638e21b7c36f06d20bc2329c153263a585a14ac2950ca622aaa6acf030072303cb564847a9be5b7c423511f821e0fe488f54ab849e0bda48fc91f027d4b2602792c8a92b212c803548189ae54e2a23c18b2ea550fe0c78f10a78303440d280fea41b1994a0f4ecd9eaa065c7665069ab3650fa458c2f9109600e48348e17241a401c6158ffb1162062c0d680a11de22174a3e91bd1fea4b06c0190009163212c8038c2b1ff612f401c92c11de2063c1ac80a10cca217c9db891311614b0661594811ff54afea879048a41b385c834884b00723cf4803920d03164884050520d82a6010c17c920d05a20b54a6a943d019e45941989790a41b054c021808d3012054c02192c10ad60252834c03920d233c470b84cd241a0d6405094ab10be097ca01520d899a00e43ae92e10437084c10d9538a0d30be44258039200e33c479e8e17099a4834129940310be23cc050845308a2062c332850b3106013c97e86bf260e0b241989068a41b3e1401c96872e0e244c12f952aa34b12f4a0f51278c3e13b2861d0912619418e06987529f631f6c6084edb8d7e040caea82f500463b6a7d7c4d90b320764b124edb80320402588c1cf2a3d25ee18182d1008a5704125828731461dec34384490e9a196c9c982f101a20cc4588484b80b655f4bc08edb0072212c4bd80a31ef63ebc42f89132f16617c82e4c5580860244a4a809490973b6c62a884b1db70c0402d80391f0a01141688fb1234a3b6a7d8d25d15ee40227d3c69131fd3c8e2f6900d2a3e425414e906b226a5dd2761c30306620de2738c3ad06720df4658c4050e45315662a805a986b23cc76d4339867230d262accb12b81212e16e96fb1095310627181fb017930fe36290c2986b0cf41d64c2baf0a30a64d0962a90a7067467644fb89f6214a60dc1112939016e02d8cf0982b1fa43c64c0f8146217c489885d212213347388b7fa62a08546c7478d866a483202dd50516fe2bdc3c6805b20112dfe57b878d0072385c3ae88b1a4ba40223c6c2dd1e790ca619992c480b702cc1a8897b007210fc26594a924ba562c4898911122a217c47988fd10b24c6c22984510cda13dc3c68039013210fc26594a924ba562c48989191222245442f88f312ea216498d91c508a611440c7866d09ee22c402d832922aa145a458c07f00fa04c428b891d22aa0334194829510890ca626586ad12b222c4b7081ff0e0e0fec194475d899a244c488891510be424442c931b262a0844a3945d58b5a18f497545d38232059a211c7d9167e201c4048b6685bb174c16e8481187e108c0329879017607ac8b293568847174c61f95dd02de0b762e982dd00ca511c21185d305ba019461f80bb03d661e48b2832d8862019405d81eb03ca493c25695dd30f25e0494393af00320bdc941874d065a1a84158432d875a053404680190f1e0cb2211c4230ba60b740328c3f017607940e29781289e306c01c8fb11f4e114c8318f2311e25c0c2cc908f250e4fec76144238ba60b740328c3f017607acc3c97810d960be48b296c706ea10c4398432d85ee0f64941874707290b762e985d51a02007c98881e505ba1cb419f912b129a1eb494142dd8baa2bdc2e98c1b0baa593419f95dd0896125495493110dfa02cc10783510d9600e421e8fb108a6305461488fb10ce029c19692bf06fa30d416e83d3078e0f541f683af16fe30ac62084230eba0384893432d86a20dbc1b88c0f065a30d22eac5d3187e60e4aee88e318aa6092196c3ed052e0ee419685d508454c0647e9608a57f10ac8e14fa78d5a3ec495f4c5598aa4cea677c1a5260131564be85d2987f0ccc2e94c1b8ffa174c365844b183612042418c3f00ca513cbc09877296661ecc3c8731207210f49e08c54987f122424189731a0d306e2e980392c02306ca27978130ee238caa84c1bac02306c57b8cef0ba65a34b5a905c983758042e9803918360cfcaee98392e3a5794b4686711f4d306e365844b087a580467787fd0e62306c61f9691092958063fe85d30d965804bc087312d8e5c0616682d500ca0cccb80560185f21ff42e986cb089625cc24a960116a15c76c389550ac035804398569387825a4ab87c1ff12ea246492e56c785f20ccc1bc56b58666))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc60c7832101410cb60448065065a0f9e2499176865b029c6cc808900ca0ccc05d8043318e093ca6594c709c6029c8bb8481203e3d247c88efd006e063c65c4089811261dc03298792f02531c19984ad01765c0c0f2832d275e006432e82f70e620f9c1be874d08561a84ad24883ac3a011c221806530f25e0419980bb2e0607ac0f2808d029a093c01482b101b21d443504089aa5a0222204c72f283d06ee31984f08113022417c80a700ca0ccc05f80bb095a394c7f54089811224f40dd83331b76124cbe641bb811224f419980650176071405f84e3095a12ac250804709264b7422f960308ba07e420484110a3a262c44181bb29da2b5437687b09463011c2498a309a8b12b42509434811324f404482f91a89394e24980472c0610241794d45808e0194a638333095a02ec17984091a8902260448f849a8b124cb014a31a98a023a1b1c4810cca4c3a044d781127a28c404482d52a62238c16686ad00ca35146a68da30882596c9528363017535163568065006e0d8c05f84a12aa21204051930f10ca1994aba436386c60da458f4a31808e01942498090927b029c49e84cb1b323a647a4901f238a18a4b094a2b9456098451847ed86023df2133c1f51a8a00ec6b641f5806e00d473440a7814e52e40fa422592ce51e20fad52d04cd029e92582250fda394c0fa9781014e36f2925c7ed1ca607d405397812a5a35da729ce53090252cc925808926a5394e24094b327c107d6a9681f52762099e3f693e083eb54b40fa4225a1a212849278337296e461c08c951700ca010411241f586661fb40538065017e12b40fa93071a7d07d60328267299202fc27180bb0fda029cb8081f903ea45942569523260e394aa91c091011a15cc2bc84a925d235d4a918224ae03132c356843f2cb736d46b2849f1ab153263f6804527c3029c6ba47edaa5a1fb24b8c48320851fb6bc080a71b7a25c43f680a730ee62e24b8c7ed04ce05840328333017607acc3c8e4705f225c400c93e084cf099c0538dba8fdb029c3f680893172099c6dd92119f0642f23f6c7ed014e25ccc5c47ed927a099c05380652f0260246dd90bd1c8e23d4a63833305f2245425084ab06f20dd44b884eb2cb620bc00c8d63012202343f68d8a9c8f00fc908493d89c6531a133c2672e02019413393af1027006432ec3332821099e13394c68677222449e860484cf589c053865d2e2e099c1688d7484cf112c32e9717059a0b5403296272992138c262826705f2029cbc0825306761cbc1b480bb038a596c48889091aca36f46da8dbf0c524a943ed98fd1ab10ceeb8b82cd05aa019402197870676391c05d465d8cba204c16682d5014e589c26f98b909c61314032872f06d2596c05d891311125ea49528d588cbb204c168826705f2112c9df8b7d0ee61a3432e897090270ccc053962709be138cbc0826705f20de439783750826204c9d68d74902762e4409550b893a1812409c03f098a596c489891911e624342298d651b7a36d46df86650c521f6cc1887b31025099ea63826708960194b8b82cd2fd60ceca8557eb8896099cb8b82d502b652e4256804300ca02ec183941130b6008c12892f308125faca9a9830a993532405398b8aa17010c16882d506c60da4bc34267a98e099cb1380a709be62e26b1c62f0c42358a133d4c704ce589c05384e31b6a35346d6950b1ac9394e6ad8d3f1ae2542c6b94267a75a589c0538d7506665044be6806501760c1cc2d840900320914a6384e304ce05d40fa8e5322ca1f2c1ba97670119099e20482070232023415982670cca60c43e283e6b013132c2648db6acb713acb2d978b0c6636e2b2dcd672cb6358abd4cdb51a9a53f46b2543f83263bba7fec19d287d029e0538ffd23b75c049434ffd80ca029cc3c816123b63ff40539859289e5ea44258065066602ec0e281e513153ff6053816100ca61e47fe91db85f225c419998389ffb029c3228161296e61dcc2c806530f2513cbd49781298e0ccc25084ab01763fdc0f58ffd2e060cb4398837c9ffb1284322842b086208acc0491db0a4e146c3d383ad049e3eda747ce8f033e3ff2c2cc0a702c20194c3c8333282260e605d801903d64f82c04c645085608ac88d85e50b06168c2aa534982c219249a457e78c8a314236dc03910be23cc050845308a2062c36d57e583320674744578789524efc5be87730d1a1974c8883acabd7190c3e5883e985330a4b07435f923225d438340a7814e5ea4425844b00ca531c19984a1095a138c05d93072bd60be44b882f300460064127825107b61024bc382d501160d7c9798f3d2fd65f9cbf257eb85e605d4a1e57e5a0b64a94bc597e51e355f9ea9a86f886bf0194bd48333298e12b405d95eb05f225c400c824f2f0e0b5417983db1e7a138c1af8eb3254a5e2c72a97e59226063c444985caf0f0be4179840906ea02341e798ccabd7531c26297a930494bce346877b0ef25a624b8d4c706664bca053d7870666029a1afc4c51c024712053d7cd00ca45dc05f84e3095a131405d95dd2f52212c05382f905e20bcc00c84092c5e081c0ba96b115bd029e4b88f6300720664053885f12265f941af95ea92e339844b88eb4afcb5e2c81d57cd80ca02ec183985b2f221024bf257a98666120403291772f5202fcaee80bb09c60714241986f1d4640e40cc91c50c52) (q (ReplayFast.packedGroup 6 0x244c42f919b26361b4c0c787b31f7a3bb2008c7ed02f60d7c1108d59002236b23f6c17b00e245c43f6835f044201c404489530902212c656801119ed1fb62658cb90cbe40641afc07109be1ab426589530a9618dc240847f2d5e13bc34887d906bd05ee02d8d8d0dfa05ec04487ed1a9e244c42f957919ae2c9c02780890a5240f46824d4fadd634623f6c4cb1972197c80c85290cbe1fb440b96db1226217c64f931a902f18a480f47ed8cbe00b440b901f2dd6244c42f87ed0145004626586ad0022071489d4011832200426a4c009001e5952593c853164d3416593818f1955327e0c78eea964f21e4674465f8912212a0bdc05100e2137c222817a844307ec194417b8a5a123423090d72e22432c8668029074e3b1c962405b8d5a52cc044805b099605ec1108c9b18d64714a64886510be340c4b589132dd6497468284810cbd08860bd94b300b6368c2658cb904421ab45938c9f1d4132e6c0a9588993f00b425b85a10a4a18dca6792150f66062c8f4931b06022194735896b29952c9e11084cb0d5a4714a64886510be25ac48984ef090240cc32fc4b70a4a527ca6742219d0e471442f89132dd640e20bdc05b00e245c40bd805b29660224246822118be327c31496eb0cbe163464e94dd005656b2110c2211971197e03884df21ae1a448028539099624644888975121207fc99f8602844312342658089238a00d4a64885f12265bacad6964882f701c402d917102f6016c03884df09961b2c246900521ae14e434882211a9618a4b7596ef0fb624644888d4f12ea24240ff8319258a071430197f70b163524af484b70a4a4ab4321865f167a2c9c2f14221811200b4ad682212db6244c42f95891d1156b626f848d200a153c03890d70d961bf425b8525255a580c59e812b2196433432c8689074e4b143b68773040e16242d3861f0bd65b6c0c59558844318bc3148eaa82f701c402d917100b605ec099807109be022424690d70d22580cad68221033636b2b01c07109be123486b8691200a153c36586fd096e14949568b3d2196433432c868907460e9c962876d0ee6059c10385890b4e187c2f5818b0441527ea4f8b3c84435b6c48c891b113a25d4110933f03fd56b631786291b5505ee099807109961b2c37e91c503325324431885f1136244cb759171011205ec824551d8cbe1a8a0bdc07109be5374292848d00a62cf480290d7219a1964344854f21964b143b683a3038a059ca8e822080b752cc044805b02f631a464c8cf5238a01c442f89132dd64974c1f8cf882f7022465080891a0e02240388c7110964714240885f02f661b202dc05b1d32016ca59901100b6132c6cc84df238a217c48984ef2dd6120480f854b2009016e044848900b63632ab0c2f931bd55562a49554aa7f43949e354b3819a3cf2a54d8df12d624644c053b1805a4ec29cfd39f2c1108261048910a7c300dcaa84f91a38e12dc12a40cd819a3e427c3c2e12e161a2c14540cdaa5a0332268c6ad2f4103369f084d1090e03346c6958b1ff602247c3848709a2562c7fd8051090e11048e38531263212dc33289830316063ca548f1b0b4e54fc95c54a98d5a4974a5489130b16466cb6585eaa5e70c047bd52338cfe4e441f295609f0f12e4232835104aa471a6bac4e3246503360668fea986b04ac95c46958d0612e49dc40cdaa5a4f8461a80cd29663e12066c48509a25a149f08c350d2a0334242844b09a2119404496d30a1636b4ab38911122a23f442c98672fa614e4095865d2d325d2c24a8584819b121426880891aea5a14066491d84a24bca066c5b500661214225805d01b6134422084652da6114c3b284ef1222245447e890910b25f44c3397d300fe13d4b3e813104ae097c48e949d0c52033439a859908d3072423440cd81b603344228495060e28ba34ac48501121a54a59805b1f0d1a56019848509a20d4434a95ad3116559a34ac0db0b6a36ec24292110d2930d60278033090a4974b828913056630d234ac033090a4974b8289131222245447988fd10b25b4c22997d10d2a619aad6cd71242236baad5c5bb31bd48ce2d084bd0a52034ca6787cd2465569e01984850146217cace55a5ac76244cade557580ba2604ab29470aabf142cb5c53e1aa5a4f82aaac0d72dad24861e4984a8d2b5f4c3b28695124259f2a98c9131222245446788f32b4d4cce3979332aa47244c48a885f11e6216498d96d301c65f4aa65c4b725f6014c8d586650cfa1b4c95195aaa99318bcb7854c78f66173aa5cc255255952de32187cb097a61a4ac886f0a96730a404c8483007e110402e955f2b3a217c47980a327365b4c229885510b219cc12c88fd122a2114c33978b0227044ca4e549f8cca5b2a9f0cf9127c23cf2366d5ad12ce1b329f0d3e1090e557c74654358b465f529f0c48700ba497448a885931894ec624384d12aa14cce3e586f2a497116c23084a726650cee0e494fd0b320cea8edc6bf28553e460448cf08a27527c2894e5389c652f265cc08918e1204e25c881308b924f6243955e910707ecc1943e78f6a5552196c3c105850226044897d0112011403283330496631a053c0470926459a044c06501120f9c0448883011201940238333318e0944249893c81130224053978120510226a96808923b60cb24c5c30730b524f6a6384a10666117c22e97cd26c9) (ReplayFast.packedGroup 6 0x635a39dc7bb0e761efa60cc3c70759305e20793c497f72084c784bf987ca3eda5fbcbf7182e2fe42ff8c1e97ef30645fb85f517f530662fb85f9183130ee61d90f718b630f26bcd0072cfe3dac6bc596780d6123c023938501221574bf495ceb2cb018ca41909112221204bc55963af1655bca41592d898264b2cb0c3052b25657ea41956f2dd5429e01882bd214d616625c9858b0db011c247806b01255bbe15e8f84831b07240c6540d8c92503261dc7d91875033610780cc9d1714a47455605845662327b0c62f1ec110861f58420abcf0084b02518389b2460aa7bc63b2bcd093633d824c918f0f44463479d81a253da3b4c76930d90fde1fb879caaab16bcaaa41f5807207d2977c24b25dd091e32b82468293019c0a440b789a602da424c09d109103be01d80eea68313849a0564b8cda592a22cc44308b113a604e84e8accb1354b77555b8972556aacecc292b3954ce027953281d3005c0745501896654028f2c78f23c9544e42f945ca3df031c0ca9664928b544c4a2885d23dd65760e79378b2b7079489d5959809a5372682c4c71a0a47dacabc5ad03f647eabdbc06503ca5edc9ff595580a2055c2969334abcf1684af34f23a12223f47915953838e55caca8c0d1035616b40e28182b29f12448bb5573899a0164ab992e0a60306c4024934e9f5b17dc800410980c61fa427087230e3a0c643488108899f121c26785991f5a460442e85f72601653626b809b2122233c0079482912f02549b7943d04ea03fa0c6d4fd0c5206340998896a81b10bca06590b8882642ab28c4e12ca1594eaae886510be142c4b589132ca5652e87a8eea9dcb10c4772523b890648eaca4c0390906271aca3c49325354d76bec96e709424d72ca2d0e12c91464648991911221650e0e38b90b28300c415e807eb27f0c3437c593d891a4a6a126c24d0d3a616aad3d7a12b4d64ee44981deace70af4b39593989de5594a39593783624e1ac9ac319245564ce48985b92db564c612597eaa84f34040389426a73300cc42c88f5273259c2607c02d181d6436272990cab2b34049549594b25b0c3435f80ad096a00640be82f4b2574b4c37c5585898e121cac259298ea21a22c93d479233a47dac8fc24525a5644e25686f0b223142c22d590f89024fd2c86d1d50d8a0d2400f8021096a03040be912ab20b092c969551189b2544206ac07301aa11e409287d6b2071ed4805536f802e4dbac7fc19f203163f601b80a2b1e31c4c20787f496772cec81c4fbb802e00740484f6b9ed63eeac75c01f00320242c70c2fb05fe3e8a61dd0f71876316e4038c5a98771ffc61d4c5b901a316ac6bc40d3059633e1b383cd32292416482898eae5f5cbc85255f786d257dac35c4c12c7d53a62d381ad0bc94fee38a82ad2a3924e6c35819d29d224e400088672b0d14ce9518532a30300d49fd91811f5922660cc88992389534606881ad29a16326c229586b18b18842c685c9217e245cb7658bb8a1658d2757d10303665124bb28eaeb15f54b403658a9ad5246ec37685ea9c4f00bc7135889808e4c3c22e87793111627e27087270e421fa439c58978d7a12b4035956b30b213f423c53d3888600549e957bd8b5a1114bde5891809206c4a315191911242448c8588f80d6435cbf48090b11700e421f80990b26233c42e97a8b1131b1c34452b783d24adac42d171002a537260ac4e1182954a618b8ad4a64f02b400c93928c83190499349638b5216ac25984e10fd21ca44b186f50e3a1f1ca945879b0f24c3ac3dd7d926ca55aac3cd527285561de0cb931ab06b0194c1a4661855219843525875838e547ac38c24b31915b9604488b0ad67043cb7296b2b0df0e140d088911191231e41a879087070e0c46382c4b0db0ed40728386b0d3193cc474fb59f6a0bec7be586197da2fa44028bda8237046408d80bc9aa7362c6a181951aa5617e6bc8d2d064636425a3c7ff168d61762118b6ab0b71aec33156378ae258da9b3d09126cd6166a7697d8b097110c25b95b8b07302fc20680bcb06360c4c118d64b06360546d681991d5960560cd819d1a991e763ce83dcafd71a0c029828aafab011414583c731a24b1c7ba57cd897a1f2c4b157cb83624aeabd4c19701415e8624384c72b155e1e282812101b156ce02595b2af070164bc15781806e488aaddd5bb2fa15c5e20283ff0f615c2e03884df21ad51260d9815728915c0e25d90e8ae03133498656d789c248d2b65c48924ba55bc9a556af857a4322b2dc6b9097a56e2b24c08900d9590625d963f834e4aea795c2bd1e5558d631097caac1b244c488885f21224932b01c03906b2028c0c59634ab9318bc01e963f0a22125cb0d54d589125352ad6c4832b9155d62639640a9971224ae4549f815a4cfe2539270a443121ca3851e98a5a5ae28cfc9132c1a244281ec4831161086e266802d090e1d7491084ed04364c6a802c4872ae93ef625f94d69d8f1334b964d4f899a071c98a8d05a1222444b964cf592225b6a66bc489116132e642f88f310b64e6a593c4bd28310c860c7832126351fb602494f28da70cfc27286b90e561c821afc035233d0886252818882f71d8cbbc405b82fa4b12008d4b300b600446d1808919d608842658cb902f640ca110c0890442197c808422199ea05bc425417b89961ab48e38531263212dc240866509de))) (q (ReplayFast.packedGroup 6 0xe3c6688747049e0cbcaf0838d01f25d94ba5982f02ae524c0768bd721fe418c1058bd2a2830abc1515063849e49525e9c32f049e0ffc0ab906305e20dc40ad80f501f204ac87991cf095e0a8c93e88390c3e2f4a831c0f5096212cc83182a297a7093c197914129b2104c17c8bd324ab01bcc634bd384162e3c87984ab0f1a2f4c1138f6527623d3a5e9cd371aca36d40e78bd2a283504425384c3060a0bc287fc15701ea110c9dc82a3094a418e037820b21e52fde0b78cfa97af056c678453590963482076c3ff01d20e340ab949307920e3c66887472bc203d492a85ad21e607141c680f52eca03ec31e85e702b603e41e4982f02563e140768d111c6240cc01884d32a7212042428461203103b67c281c50c7a0e340ab815b049e0cbc07a80f92eca5d2c1e4838f305e03ec07688390c2215fc240815702b603c407c812b092a110c29a82a3053e015c1bc82f917ae31c469b937f1ac92f5e01b80a310c2216403e8cf081db50441b880a905e2129c9dc8bd331fe03b4cce85c32082260c6904bd398e2366469b8d6531724dfa5c7cdad1a223d4c718821b20651b1e19687570d8d1b266d69033207a4062363d1410f0503a61e483ff01d210cc12583030d8e0eb419786c88d8f0f241ff80e90866092c181975f07162f4c5c78cd124620cbcbd893070d8e418a5e9c3c9235e03d43bd8b99ab82059a5c7cb9907920ffc074843304960c0c197975f0d922e3caf04b9987fe3342074c15701d12e3e1c590f3095e1ebc2d78b8f05461d4c14082af04b52e3e25784b305460aac88042b185622e3c5e985ff17c12e3e2fc85f717ad0ac65c88b8f0bea2e62141c06f066e02ea076cb6515ca2d6441785c531fd03a6119822d07920ffc12580fb08260e443a3877b19a257849a88bf705f209d4185830305ca43fc14184a503060074158869101d2112c30d848101da11ec489891110be23f47819549192e371c24785ed1d0d03b624090ff0d223ee469684cd09de246448888bf11fa0d742f6985f0d3e3622074c233046e24841c080e901da3632c7fcaed16ba17045b440eda00e3a3401c80c502563ee4b64886110f603b42888ffa81d308cc11b892107920e443bd812b1d32366401a954910c221ecc7f80e8a4fb00741578183095616b439093c2a1ff01bc05d428381f60f241c887470e960ba41ff8bf706060b9418582eb04ea578466887710e92454c0b083ff046e08b4119926b21fe0a0c35097bd27861ccc41c42838d3e4cbc14150ffa1fe007403a81830b5a0a0a5fbc23307fe0f241c8874726a23344af0877b045a66dc5fb941b0542440488286c524fa1ccc58f4fed9fda0bfc6c3527d9f72401c6a1c2ff1b192fde116823307920e443bd83ff19a21d1caf099b726a21dc43a59153046e248407d818309561294259858b0b5a528437c910124fa0ab49448343055666e42bf847f09022fdc7dc900705fe362c6c48d871a5a350c6c893d50136642c4784bf797ee4002cdcc56721ae1552cdbc2c9065e506c88084b303055d7e1e4839102ce1decbaf57b187fe092c116820b310e10cc03780890052013c0b3527d87fe0f149e18cd1049e511493e555f84e660ba151c0f92f610a7e151829e899f1204aaf435f899e0d7ab55c86110b2217484896aab36b065ccbc59b382c2124c04a59b180d60584981577b8b1a1884b2252a7aef6117244bc09526de4a9c44b564782c201ac24896468ebb00b43ae53e989824fa2cd7c58d2e496486362989ea9d753ac26689132e594b8e02684bf25c5520e241996c9db75fb476d435f890e0d7a4a2c4d7128952060e79480a127424ca4154438072510ca415585898e00cc242805d2d8e56144898911122a23cc47e885908a2582403f850d02220efcc908540b35b18a480059ab8d7e0c2c937824b0dea1bdc340867b25a61e9c91887530b5e12d2cd4c8b11b19089eac4819d044d5cf625f83132e7a4db600c936c9d8f13340e380b52122244476359a7808202b2cd2c1cf2a21668e0958586b343133447888f5212223f448a951f201a17dc2764f39a122216488f8f38b33f46dc38f5495a92a0bdaccecfeb1fea66446c6599b866a49b2cccc08b07a60da416f429f853e00a2a4fc309293d665e3d487f2a7a7136c8b8848d27a601d4a8e9722ad4714b4b5156458a225912ccac18b28c5664e150834eb323120c42550b589ca42d2aabc62f2aae559a297c52f014902069ab808103e607b48b24081a6ae058412092d9084a023c0409164ab2f129cacb598f8bbe1f4acc6c6bf05e5662e018807ab3131ebc9c959879f0a66167eb82bd1a2114d629a96a8a1f71d1c87d47518ea21d342d956fbadf63d8acc1c1190c1a081acc0c1cf038e3c52cbfc2611f090b5e1d383a105ad65f61869592b2f713348c89784a7d301249f45979898e4ad604c92b4b2ef547cab796c6a45b136c91655e58a525792cbac6b909c250aacb9c6c5309565c60c591baab3f23ccacf596f897255aa398c0390e6133d6b2a8cf4b2db018ccb1596ba26216221fbc8d907ed4236a1d908d169565a60cf835ea31b18fc2d6918cb1af0894b6d567b80ba5612a62c50b2909523603e903510ad222ea46888aa78b149ca67510d8046062283ec095012201a4a62434d869a41f287bc1c52701316eb3d83de983f0a5c1a9910c8f7f0f1cbb147bb8542) (q (ReplayFast.packedGroup 6 0x94c3aa87710ef62f342bc8167084a08b421885672afe4c2c14986c90d8e2e6c5f78b9517aa2ea45f28bdd17861b443cc97750b7e5dac3de4b9bad262e7c5ce880b20151b1e5e48bcf17362f4440586c6979b0f241c8877b2b820e32110c173046603d40de81b9071a12fc8684173826a03a40b98bd701162f348d780f50ef60e3418790d12ebe506c1104bcd979a4e1c25294ad07192f5e0b980e907920aa45e684a5295a0614116816685530f2493e4173826a03a407d83c902e603c407a82a882e704d424080fb07920e341c891530ef62f8c92a81670af2159c022808509222f5c0e199170b4e178c2518c550c2a05ccc7c975e98ab2fac62a96e51e92407ccb6901098ab35946da996d1b452fae0448d372dca38825ebc3c917c604d40b3808b01f60e443bd8771071a030407486c92ebe2f5a364c25306a20d943644be387920e443bd87710e8e0e340608135090203a407d8237084a08b411984311dae4c2c91e81850fee2f5c2b394a105f20dc41589861209e36e475c97c52049030609a80e90792062c0608beb18aa354c1c683912ebe2f8cc18877b084a4c2c5eb4d5397d6062c09a80e901f60f2407882a9aefe061c1169543095612bc2528089254a159c154806f2abe11fc99c849498ab03040c58b9897d703040c58b991fe208dc0ab8be9831624843664be38af224825ebd77f0302506c1c64b99a70e02a407c838c8a2b06446eb40c18316145411b8b990182055c4904b99a70e055c1c640c181d204d4240836506e21454212822d0862030456fc1570d9b354c89c8277833e50fa060c2f9031603ec76b81852efe48f425584a509664a3c1c680c1179a1c8c140831104ee2b7c5cc900b200e1b346c84b999b6236acc108db295bf22c4ce34515831604d407480fb079214542528adf030e03c41c6915302ce4e1c1408311236615e42f384c295bf2b7c1828d5c95bf145425f8ff08a2b062c56f8515179a2e646ae4bcda70e439c1c64b9995be062c09a80fb0af2179a28ac18b01f662940c58515071a4e1cc184515831603a41e480f121ce4ec428a8cd095bf062c07483c90eee5d8c8a9831101e22b7c76481870b621f5256fc18b07925d8c9c38ff093fb15e409a4883852e5a4a364cad315c22b5c575838b852e0cb41e082278eb6450a09ac3c9026a03a4113837106d648a41c74135844e1dec09a838b01f20dc407a80a901f61184078836b01d23fac6c68ffb0d925d9c11695430e5e5774cce90068d935dfc778819716451456bbf8187045a4b9caa1438b86d60dc4074922907190a0e7468d8d033e3fea09ac77b044e0dcc1b880e907920a0c1c681351242497c11b909702cd0a0e07d8777044e0dac1b880e901ea0bcc253931c844f03a407d8adf0eaa1ddc3b8877b05060e3406d80f5044e16d476485e7046e436c1c58be9178e2f345f18beb089a14548aa89870f061ff43ff9493080a2fb21c5c5e7046e3fc219bc5ff0289089e141838d02ae0cdc141838d01ea03c407c8adf0ef61dc43bb874701d203ec113842710720e2c761977f20c6220caca95ae87172b7c3bd80fb05060e3407c80f508c20b265918fea844f1184a49838b060a524c202841302564ec4c30902b0592089a1c5c4610de602a49d88b2318a90cde141838d01ea03e49a7828315be1dec07d838d01f211847f58283046e2b7c3bd80fb071a03e423080f501e203a4164838b08023344153833705562f5c83182a3337a3fc44fe438b846e03ec07480f101ea2c8c9d88d5d19a2061c83184ab306d0b2604495432efe3fc4591428395be1dec1e4838b1f762b7c3b8877b07160f240748135270e670c07d861b0e8e1d2c5cc8425045a10c4985828328360364188923d0fee0b2474786c9338f40646cc99c5833e3a62747ce8f1b751b2616e8d8c859361848054283879203ec0748adf0eee1dec1c599c3173208b42128cd105064c2c09a861b338a0cbc84b8249270e0de413f933d00520b2436489fd17a62a0ace2c3c901d22b7c3bd838b1732109466882ab337d670e07483c9026a24847ddc237173104d6119816705a2011483e8fbb212e100c92f830f02692b7e1e48adf3377055c1c84b5f81d266fa164c2c9267a0de4cde828108c12bee5b58b5f0bfe2bea56fcadf079203a41c799bb0c86524cce0c401337f0c0c91459bb81f646bc56f83c901d20e3cacb92eeb36f573c23c84dd0d153fc66c68ef1031e3cf262ac7d317d63fc48034adf95be3152761cf3d1de206447fd4c5587923154a498ec3071d089e7b390551a4a36fc317822698ab524c20080e907920e3c1b6922895bf0f241c7842726160f24213839118aa0f241c880f1235e66dc1c780f921ca4cf407d99bb0502186c56f99bd82de2fde5fb8487202166ee124837905160aac4d8955eb36f0f241c790e5084e0e4407891af01d24e1c6ae818720c64b9e25592e6aa87100caa158ff8c2e0ac480058c78886617e36f8686af631014668575faece08b487282492ebd552620082ad19a1550e8318202a763100c212977f1ab949f611980f502cd49568d98166a28303d40e14135838604d40dc50ff87221d2c06c4bc5977e2f0c4028bc4a0c7550c0c042a985524502076c02705ed03a61ff80e9071a0f24668824f17ae03b40ab843297af0f24222948705452f4e2e285c3151103b61ff83c901d2) (ReplayFast.packedGroup 6 0x316cbbc40f9879201bc04283a7086608cc07d8ae1079201bc04283a7086608cc11b817301f210d411680e903aa209c57442ef8f060aa6929863483ab2b9457587b305520bba0b9c0f900de021407483c9074e10cc1168435046608dc07d8aed103e2b941f089fc81f30f240378085074e10cc078c77133750306254972a810b01bc0609153071e075407880f902e6021407d83e195c21d6c575438f9056220a158c0650175075603780c10562075407880f902e6021466884032f6203a457282ef871e248456d42b1846e20c421c41d5810a03c407c817317ba0214668840301e203e40b997b101d22f0c5ca8bf10bf2269a060c0fb01d25ec46688403010a03c407c817307920f84a8c83f7056203045e08b9317ce2f2c5f28bd90bf20aa415740c185620fdc07880f902e6021466884032f6203a407d81d501822f143d182ef13ee2f72060c0fb010a03c407c8173056203040eac7590eca2f3a060c0fb01d201bcbd88cd107d2100c04280f101f205cc1f083f701820f24a8c8457056207544fecadb071e269e5758921855e2bba0eac3c917922efc5ef876503aa09d416c41d597222f745ce81d517c11e8e5f989fd17be0abc5f7461b89724ce2158c3f707920f84a8c80f101f205cc0428cd108065ec407d974b0afa15a430d861705622c8c80f445797622e345d78bbd17762edc5da87650bf22004bac82af134e2ee449497750ad22eca1fbc0f101f205cc042806f08ae2ba20eac79903a90f8607880f902e6021406097b100de03a41f042af900a0aba1f0c0fb0f4624845d58ba3175a2e845d487990ffe402c1fb8997210e0f82490d98d245235e2482caed15de1ffc57548db86a62b4a441c15708711e8e914974a87c32e9c5d242a98eb61d845f7417384665d8207cc0f9097e0f848d780f505521dec1c6804502e51b1e1a9888287c303e4363823707c11b1e07c806f01f610e4363882f08ae179a363c0f9010a01bc21c86c70c862f6a363c0f90c3e0f8686d892085930f0447540f981f2603c1e4976328ca1f4c4178085301e2ba207cc08519a2100cbd8806f01f210e411980fb15c210e411982370792055c1c6839100961dc4055824915ca2bb42df82c905df202c4008bf085930e3c82741d5852e0f04bb7898511b2465489183e103aa5d620b3c26d04ea0bba07cccd123d60f243d180f901f603c43638167010a100cbd888db120a0f2407d86c702ce0b224fecbdf172e17e45f942c98592159cc7f49058af20b2246dc3c92a3202a23d1c0f123d61b1c074838d267e484c1c646c781ea06f2078ccd1080601bc07480fb01e2129c2598185031208ccc0791af01ea005c21c877b071a529c8a081738d8e47c2078c0c101d205cc07a80f08d8f09d4056448b8a2238c222bc23726b1109e482848a871f2b9456885f915dd0e2e3148f44855f1e0c153c8db2ea905ce06080e919a2100cbbf80f1a3fe0e32042ccd108060304074818b010a5dfc0c2838d096647fa042c06f010a08dc21c86431d8502160c58cd10806030407480fb07920a9c042977f01e235742f3959702e5059eb549519237503c60c580fb01e2179c0748cd108060214bbf82a71d8503c604283c92ec662dc0c583c92ec651943bb80e90faa1e8c9384085854e334420180c12f6203a41c683c902ce01140c58921010a48f412480ab0d9902161c683c902ce01140c583910ee21d2c07d82af015602a425184a504e206140788a07010a01acb5042af83160abc5f442a78316334420180c101d2055c15382af830206140119218854f062c490838d0d9a012ca4f42498942129430c413595f604d458285f515f10886958900a82e747fcbb141358bee17e45b140c188023342037c38f08023344110838f06ca2e641b584010492129409a856713fa1284074817301e20abc363861500de15f425180c109020f2415395f5140e115c218911730c20e2a1c7c249094a04d42b389fd094203a4110817301e20abc363861509460f24037857d094e030421383a716be0e341c7976501f20a8c0ab8747053e524c5cd8371107242e43fd4b9b86f2209cc7f4427849203a425384271735281e1e482a300520e340228166855f092403784a1214501be12484a701d24bbc03742ab845a100c103406f87920e3c1558747071a055cbb281350afa159c0b980f113fa092425384a5094208840748a0706e22e7c1d382af00de524c39086c7107218543fd4b9f940e0dc45cdc1350afa159c4fe8249094a128411080c12f62439430998612ece0ac482f42ab88020aac6684a0781d2007cb8f824881e30f2407890fe8d8f08b4aa1442786e20bca124c1350af20f2412486c701f660bc99c80f101f20884060813501d2056c503842721ca1254a4389f4940f5d9c2b3815729261014c7f49f78ffe2f824fac32f049e5c6417b46c980ea1374c7b438b8562185c6dc88b12049092636486c70492094c11080c106a203a407d89f50716092c15149f586ce66fa364c3c916be1004b46438b93ea27fc1c5875b2a925a4c14c8a06871727dc4fa838b13fd092636380e93382334406080e9044204d42be8bc3141203ec5e7856717aa15e45ee815701e2036c1d3824929260a8c3fe806f2a862e5408a97750bee24b44d5975517e2207c5f787610b7e5272363c221018204d41a880e901f60f241c6839122a6)))) (q (q (ReplayFast.packedGroup 6 0x604a5e6c16b1799030ea5180c29e6301e41c148ed876a23b2766c0e701c6277a1c1c76704c20e0a764c29d12953b0e01f908a9d1f043c84d4daf8e3a0ab43914d79a77656ba6a9c4b908b91a9633086a5089200a26a2c4cd232213c2685c3ed052e0ee4a484c4f8f6a18b462742ab82320aaa668c27922012c767d08b1c8e9f18b43a793728ed30a843b44c6580725b2262dc5a50bd5315626697b2989f5b145f84c33989a313c4068c36983f124434e970c981b584ca2e4c058cca5f842f44bf58e1e20f25f9c4c90c4e2fc6b0996c895f7142c57d4befa1221ab4467800f21592fa6a1a98408327064c7784be792260be436d4be58e5657125f1c3a50742082a5f0c0e70b8261ba0bdc80b0b7e05ea5efc3d307aa161a5eec6dd0dd612d25edd52732e92e5e184824b172e47c25ecc4b1004e0ffc20082f68c4716343da8622849f093c1a0979097af0c3435f84e506925e44179801f004e030c0be8ba097ab0c3426086bf0df2012ca32910524de092c8f883452a6a0a3c0d583c722a121a615e803110d12f4626384872acd2f3e1d383a105bd02c625f80b0823b0474cdc4bcd87ea0f7c0ef8bcb912a237a474c3ed11d12f263ed92df0e1a127434886010a72573a47bc4cd016a55bcbc245c791ee23d485f8915239a171a5e2c8f5122a5a1a5e1c93511a656a42e54bc1862647225dfc6210b1a55b2040c63f010125b6310858d2cd103c616880f131d60254143877b235d259617f947912ca25b48488867215a0004b644bbd90be64025ddc2fb23452ee631096f0976f0cc4a084bb58c0a0c643ec872297670c1c6a290b697630bf47dc4baf890e4fda5d6d70933152eae26684892d092ea606881ab0092567a5d3c4892ce92e9696986f6974706acb0a4ba18d7e130425a4b6d85422db416f4b9fa19a5c2a5cec12702912e6e01182512c992e665cc8bf110122f725ccc80710222f825cbd3d1051d2e5635f84b924de092c3418053308d2e4e26b83230fb61c325c6d839040d2dbebc390c496db0e841a74b6b80ea1a7c86b4b698926138cb6844eba4b613aa5b3c30d2f21242e18499a6918319949ee486980b259c443490ac8bfb0c8c4b2896d12d617f448588c11232460c1ae88092db52d8e0358491212d22ceb8395c709de05cc15b82bf1222424405a83f9021e22ca5afc3011e05148e25c98590a4655aa5aec4e10e5248d2492c09b16d91ee60279870845b200411645c38b86039c3dc45dd8bba5eba19bc75b066e24943c24b5987a21e4259cc7af02f2578259bc21d0b864b54ae94b358eb613d44a14b33881a4df23b4c40d31990e663b4912d07312cc62d58612828704440a149ab8bfe0ff419b9759125a26aa597c81f086904ee03c813a96471dc4ba64127824e41b20a0c11109ea03942a1912f028121463b382612cde0b123dcc761070a23244288923133e145c3a087b89613665c8ab86f6960b132cbf14b03802e060a580c4cd099634e2320c4310c812bee33285f095f34244bd5490f8d5a13644874af38b1a18849d04af18c7a47f2570c5710ad6210a24dd4e1099e126a568c5b93215281e68580c293fb0c8c26c972e93ef1224b8345fd89962594485896d118242441919183215a02e41ae973f07e235242fe97510f365b624d3c9d912cf201c4ea44718a6e11c23fbc319212223923a7c96709e118463088411024a1fdc3a78554932f12240198059099a13bcae381732e0e244414b83bf2122307c05a88a912970fe408791229243016426680a3181e5aaca0948e1891205ca08bc059022d183e307928e91b72d9c5b487ff16d5223ebdf87869107337c632819f19291e2640587888f473ccc3108f308be300e48c5845488c72b5c46d8ad488af1ec491843f7a54e1a321f0c7ab215d0e5e02580a883230644ca1438d906e1ce2177cffd1d990b2617d8f8481e30b44078418189b612520b9c4cd3271059ec708daf05fa35c207dc1c7233d03e60ec888e81e3011492f809081d312e4231408589126092037c0e900de0f2404283a7086603c4150815702ce0e32078c3c900de02141d3843301e2055c8a940f1879201bc04283a7086603c4074817301f62cdc0748b3501f203a40c08b08845b1e542fc83fd0be106061e4806f010a0e9c219823701d22cc4074806f079202141d384350866083c11685c515e61ff4164898f129618d42fc83c900de02141d3843501d22ce44138b3281f705cc1e4806f010a0e9c21980f9086a1ff411680fb0b8a1d843cc9779133a265c4c488d903aa060403783c9010a0e9c219822d160107561fa919883030b24475839707be05ac57840fb879201bc04283a7086608dc5b483c900de02141d38433045a2c0c07c817307ea2c5c03783c9010a0e9c219815701d201bc1e48085074e10cc1168233046e03ec2f3820f086a0a4c1c683910eaa1dec0c0935117d106062e087fd0302061400e84ab017a2dbc5bc977105de0f044c2912303b6384a0b9c0fb16ba0f240378085074e10cc119823701f6179c5ac80f9079201bc04283a7086a1ff42198233045a03a407d85c302e6301461983f502d61e641ef8eef11c25dfc4cf83910eaa5de20b9c0f90b860f240378085074e10d43fe8433045a03a407d875703aa05ca1c7c5f907fa5d620eac7fd0b861d5cbb7898712765de4597417397ea30341fa816b0f32) (q (ReplayFast.packedGroup 6 0xdc4258802706d60bc28d7c449088a46ba514ca29156e65fc5284b1b8886006c0108445275e2c6a83ac449088a1c4483a4a2b9456097412f8a4aa47b0a648a25235a46a2b2c4048aaca46b203c4018aaea45315ac5474ac79592200c5635225a01629c453787ff101629cc45a8a66a43328941e68a6ca28f5d148a351fda4de47c63d39136a39b2f6421a51af8e1e1a8286ec3a321b946662248445156245bc511515b8f4248c2060d8cf22b603028c8c7132209462e7da8d86870f0e1c5194a27944e28a28aac4950af202328a3c4490886009c00d86fb0eda1a328a1c4431fd52afe2be808c957b2af455f4a27943620345134abd957a2034535514194c22a044068a82a27b12c425783d12e2e10da89ccac315822034536512f958a200c561512d839e51ea893c027003600840129748a237006c01084a92c51187625784a90c3944369de8698a20f45bc39050ff803653cc21c509385e23d3e18c95c69a8b18bc6a24f4d80665c1c61cc2b9058200cc5d5845108a6018c26689812b76571c488891523820c7c84888fd10b264744b0932d26290b0e4a588a90585309e26992b4982f1994c06435f83260d7a5a6c5112d012cae2218445163766f4c40491789c6490213fc043035602a2138c27104fe00a2392c1110786451c3c246ed9f0a0c046c646dd894e6222361c4b70a4a4d6a305d6ef2e0917762d38b268ba30cd436145c78bc603f42f4457f922e5baa1f0d7f7127e58f213bc0d72de506061f08ffb009e3a342bf8181009e0114025802b0d061ecc3328277321e171c67d457f80963632262cffb033e3a3213bc683008a060424a801509b6152c262847e83030f840278045009600ac00a80170d0619942e881810afe09dc2ee8d4d1b3236f428884890996422a2eec57f04ee177474c90292c16217c4898953337a49722eed45f1d1909de80c8dad1d5a12241ac818b30623d3413b45d18f6615fc7fd85c78ba235346cc8db50a224cac24486210b8d17462ee901f0ba23a622eec48928be114cc0c8eb28aff34446388cfb28be32820c0c1810dba1b7c262857e8ba3067c579457f89c21c72284c015002e152428484ab08f1131600d867b0dba1bac39284b52be616a4b7943e1803619ec36e86eb0ee6305c1f084c50cf61374afd910487c317742e883e10f9606043058b4c898b17742e88c2707c21f143e58181003619ec34186dd0dd61bb436f86651e9e30e426284b50b465bca262cfeb09561314022804b0056094c2bf903520162c6c6788b2b280638aa595c4ab00562cac02e8539334652322bfcc711b462cac29c90130afd2d368058b4d16ae20145a94c3987c21f1400a8c389e9f0f843e280150c1630e623e85492de5182e3418feb008a05ba2eec5d1184e0f843e287cb009e0114025801b003200ac00b867b0d061b7437586ed0ee6199488d83d727fa4a8cb7990130b02062c25a85470a72152430585dd19e22cac1ac8da2965713149cf460b9b32388480f8cfb20563a648088063165656647a481330c56522a2eec5dd1c56368c6838ea32072423402c8f09147e56647a745dd890a31c46468ca11a32018c9698a3f2b32330a2e8c5df00361b742ee8019002e1bb42e8860b0fae4b4a2e8c0190dba1bb49698c27002e191437686dd0ba2177c8808187080e060c2ec9757041604942844c2780361b743758c27096a19ec3b992a2984f1f1433d901309be1f143418045337a12ac262804b0056005c33296f30a1214e46138da318e24e7c6cc4c27b37a3fac22988f5122a13141ac818b224e4ba2611ce091162388260bd2a309692c6e6118c27100a30721f0c683008a0f843e296f32aaa12521f0c6ed0dba00649694285987230dc4028c3c83030a142408045003619ec34186dd0dd61dcc36f866503020f8458d84ab33552cae710901f1d32423477e4b1ba5ee12521f0c04b22ae3fac58d8d8c83030f840c084b496371f2c3d0804f0096005cad793c322fa1b341ac4285850a2c6c60b910496371bac3d080450d061b7cb79910d16a10a163d0867b0dba1bac3b982850fe21fa484942858f420a14022827d002a19ec34186ed225a2cac88396f321fe2c6a896c81922360e848834b2b90321b743758285008a09f434186ed225a41fcbde99bd16372c2c58d8b2b227a2d4a896c6830dda1dccc13510db37a005426e84790a06506287fc481074e1fc435199bd0aa211f2849d5bf00361fd41f095b6a1132f6c25c845e9eeb0e9c3f586a2863b0bfc4fe832300020c725fcc493008e354c25c94b10a56147498784ab29da0f948868bf8947f424c8e24a3da33624d431687b527e64d7a4a8c6e710521f4a3b4c3d30ed11f3e3d0876b10321f3a1cdc5f5232a4424bac839b2d1d23b62f0938a91cf0394476473f879a0dcc21d46d184be1b443af9771131a261c4a8893b0cea1cfcbb948518f4e1f521cec76d0d0d0e1e51f880d1479019e0338f74827f03841c288c9118a213c4739089027d04ee1da876704c20e1c42888c9073a213c09d50e78eb61e1a872c10f07de448a85cc82b16b1428e2ef882d2295426e2648084a12f178487c50878c9244c244bc043112d41b61e6836d0869418e1199224a09f0f341b68432918f1db446345e78a4a179a700ce0101493ff6a43847e9f771dbc5ac41a3873e24b42a241a18342064c0d14f338786) (ReplayFast.packedGroup 6 0x298c537900b22720f7453991430892006c240844d14d21dec1fb8253050209ec5168a270d8e103c51996930e260d4439b42318886111c07e85db25cd06861ce8a69228615d4531844d0afa298209dca4114da006c01289e30276298c08285bf01ca3ab209dc39d14d2110c223876f0ae214dc8c98a6101b6286c03c813a81db07840d084af094603b42b682350bd608d4012801b046e040425180ab095e08c40c1861f0d9a27aa076c3dd095e111c254844501da0ea42028403155e285430c85551f5a2a7a076c0ed03420f4421a40ed86da0f741b58ac5084a06841e8801b0042009407687f907ea27d41d643f5895e12a40f6871a81db12c4938836501da0db680583dd06d62b148a184af0886009c00d8021004a111483f91b729f60cd495b81e9255650440c1836d046602341fa849514fd0fd680387b50906122468141e1852226fa0d0c29113e226fa0b5c025095e06241488a0d14aa1e64805880b14ce27ec0ea816b11ba237c44881a10b8a298c95883f507ba0a44539900b2272043c0f085d693e3402c4ea880b07ba009c00d8021004a5d24805880b13d6062c10784af004a08c411b8183136627644d789f120fe26f24f8c10f080a274c3cc83f503aa2f3446e85ef0bae147cae88713139a0a744dc49eba24e08d44d849e987fe45324f2c7790df10f761ee89d720161ffc4ea4631878a0ffc21b43eb896212bc1ff845687bb1f648058a0f07ba0fac318856d142518c680583dd07d615b45479143088a29342b085770af62a6453f89ed15660ed4ba29133144a2aec03c846702810fae561880115510f763ec900b095e128c00d84a9004a0fac1ee857d0aee15c44f88565155a44c454885e3153a184c52881050bea044407283b521063aac49786312a550f761ce83eb07ba2a0a1f5c39d141e1f64805880107d62a842b68a130af60e7452585770ada006c01281050ada2a2c4f580e514f611142b08a9713ca46642338ea293cb006c01082b3012644821f5d00b1002283c1e887d9095e128c221801b095200941f5857d0aee15c44f4856522622a242f18a950c26292408280e51d663ab43ed85ff17a61ed49468ebd1422280c395960487d7402c4008a0f13ca28741f58fbb15110fae50787d90ada284c2bd856d0ac22a1c00d8025020a0e74224844507d6287c1b9916f151a119c7518ecd231e27fa1f5ca45004e006c15983ea943b29e42b68a7493cb402c4009143089a279453c4a13896212bc00d80250af61dc491887b107fe577c93e49e5a2861134285801b004a15ec89889e5148604140728e8c941f1f641489143201629c42b68a6d14c6279e1ce857714d211345304291a286402c20982910fb2200c5388ac7225e15dc2b6839d15062a442268ab68d53402c224844505261aa455e829d08ce0e1c2a285ef2eb5203e89c86fd0e261c3c1c38abd053a41aa207d13905320a5c55e9075070d0a4614889d687d70a34cbf43dda2622adc8a1802700361134548876f23260a345144291a016203c1ee8a13052248d495a98f10e8e464c510429194260f748a1856d146a28dc2bb9075150a1584207871331e222d43fc87470f261eb42f7857b23260a4450783ef143a287c54689e707d62a1a50ec44d14462ac44f58a9707d70ee414c811108ce068a148ca1d14ea29ec4f28a7714ae29f41dc82990ec2044427a83eb052128de51a914315662f2a51ad00b0892111c22297450eda44cc2bd839d225e2a3c51289ed15761584889876107720a6454c8a5b02220fac89188c322ea44c45264a1387ba402c8a18a13146e15b45518a35225e15dc1ce8a84946b450c25884a9088a158445a931d0f2615ec2bb8a3522660e743904a358dfa28d453f8a1d14ea29ec53b870f0ec213d4c348a7c946b28d42268a39144627ac6858a96946b28d450f89e7150e342e1aa80790222342a551d1432e8a15dc542931d0e8e464a542ca85157211345494a37a016203c8a18449088a48d451b861107da2a5474797452262464c8b78aa114921dbc55183b115120a742268a790afa27a408896c29d1f402c51092b494270f74805880f14264ad451b8a111d1e28865108aa1073b0e748a34a218cca2884013801b22620a34cbf8a489d1f0fb4805880f2286112422297452262464c8b78aa114921dbc55183b115120a742268a790afa27a474795d8979715dc53f4a1387ba15dc8a1856d1382284cba289c3089a272a1cec6e30739284e2bb801b00424bbc22184453379283e509844d141d22de1dd8449088a43947648297139a45bc4da4895912a22da1eed00b101a27520f0c1e10e1e1c4c55e829d070d0786149900b2272112422286a9157a0a7414c8387144e103cbad83690bde0d3c05981e117960f72117c411045e660a98ec4112f2d4bbe2bd809295672acc2268a8ea5cf1df429b4ecd9d9a291407089e694e348d45398a711002299a96ace850326361a95acac3101e2aa294ac77722b52aae5559294a56315bc4f152a7806e3152565c4af004a061c9298182958f2b1c406880715952b2654980e714a50e76224844307392aae5648aaf100e2aaa564c81110122b22952c40f0e26664a93ec101164532c625884a9080310046585271804e4aaa92dc1ab035a10dcba783ff2a5d4956251801b015a0dc421c52538c1a46da920c01b004a03fc2b7810686d7))) (q (ReplayFast.packedGroup 6 0x1c4c0f085830e661b2c216926f05b20ebc1968631043f26fcba4821f135d18c63188a651536108452c46318286278c4f0842113dd0cb607687fd10fe221446c89912ed229bc1968a5c885b12c42518449088e444c17289e486df03b41b2c82713b10cb63cc908483c307842238445024a155431e98c282df11140b7425d84ba274c258802706dd097612e8297852e275212ec9d704ba03b44da83510f021d5c1b2883b090a0cb21b2c9b506a21124222872d0d422cac4e680772479097614b825d13a90a5e00d802116562afc048425d81da10b43fe89b506a21d5cbb7898d115a09741b289b9052e0cb68a28077165509764da8027003611144db825d1f0a0cb41458293053244a44e6425d84a6097412f89bb305e272a242c449088a0a5c14c89b920ee2732202c4852b390fae20283ea873720041cd462b8e5a1902306c4c129fd182603599b68bb7124cb5145d78072114a1c7c801071d171626e8c1e8b2f0c2c5ca4591854266622a2c6371359134e024989c88af20c4cc7443b8ed642e2207c4dd16d50fde202991881db1ecc07643f586d24a921f9c0192a490f7e24b859087bb120c45740b7805a02da1cfc0332d590e1e16088cc8213134c08443818d5a592a1b6c4a7312d0dae25289628523014caad428d892652c2140c4a72a01099625b98a8846f066cae4422f899606ea113c03725e50046107801083ab13542cb413b88826422085c9d701db402c09d80ed004e006c010802513aa202cba440ed844e15e4113822f021603b4221801b0042111411b873f03a908de1ee89d8845f0f74562810b01da101421b822f044e042c1e783c513da2934af18987118a239c914422f82762752113c13b044e2b0408583dd044e2b1420280ed05221d5c53f822f06a210dc2248445079e48644f695f9052e0a6451d90771575089e113822f821603b421c422786d6042a09dc13b0ada042c1e880ed07ba450c89e8437080a48c43b68577150906865158a231432099450b416b9396270422689c2827703b408583d107ba04ec0b58ac48277042c07683dd201612bc251801b0952009409d81a10702089c5578b570afa15c44f985650bc62a4c08280e50c2616fc72e862b1d55089e39f89c10886006c01084450afa075604684948343042c1e881a107ba44c4529413b82160f44240813b03420e7408580ed07ba450c25884af150a294c3b7863108ad068608580ed02d504ee240810b07a203b41ce83dd228604ec2858a8502d7101421b413b821603b41ee8b59070212041ce83d12286009c00d84450ede2a1421d873f06e20a3450f8a2b26a5042e1ee8291228629cc0858a4102d629b41ce91af034229a453589e3076a04ec2268a630ede464c50d82991e6104ee148816b201607545338a6d0342042c25784a314c215c42f18633027507560b5829114da15b453189e7228505ae148810b14821d8c1ee8a732016111c222913914de202c1db8a6702d6075453286110aaa158c50685570752278c53187f92ba245d43898abd11863b241c341d5a0160a441ee8a73021629043b1913914de0edc4058a6702d646dc52a8799044e0754912822f0e2605a41c383f3111e0f7a0eac227052229bc80580ed07ba29cc0858a410ec644e41db880b14ce05ac0ea9141141a15bc53191af157a119c8a7916c844f402c14880ed021629043b18a6f076e202c533816b03aa45048a189e328b6298c113864a846307647654227948211142ed852913f60384b4e41d58abe192c53285b50af215ac4f18a6301ca45d4b3e8923119105ae148900b14de202c533810b14821d8c1ee8a730bde18243068a65141a04540b589e303aa45041189083044d08c61488a6f076e249c4629175044f15ac53141d5852229bc1db81d514aa089c496898f2bc5089e1488a6f022a402c89c83dd14e615142338a6b2d661c3c35441d5822a0a44805913907ba29cc22484470f5a444ca7d98f10dfa1c3c1c38abd07f20a74451839f12ba24b4835908314d21de4531416b85220f74539900b14de202c533860914ca183450681150bde042c52083b70ade4564531410b87ba0a44539900b0892111c8988a6f0eae202c533822713f608c491891130f26295411b8a65021617bc3068a0d02d6075408a821111ba278c494856f2106298a085c291088e11241ee8a730462444c52a80ed226229bc3ab900b1016299c11392310f262b2c89c9143050228349128411045e081437e87130e1e081c4f180b3070e2af408583c307e60a7446b864b21b2267c2da83510f7a1b2c0364281888e11241ee829114e608c488980ed226229bc3ab900b1016299c11389fb095e128c0e2816b0422278c2b785eb0c9508de223844907ba0a445398231222644c453787572016202c533822713f611143088563141a05ac10889e284630a44076913114de1d5c805880b14ce089c4fd83dd14e6450c25784a30e8e1df43bd931d14c617ac5348a0d0b8a11348a0855f0c9629942f78579022a527407189e2844f0a44537900b07ba29cc1188a63046e45042af8a65044e1d1c3bd931d14d2283408a857913c60f0c8739159130a17bc4ab880f0fe5089e8a092310f26157c532913914de110c22291af092a2af42bc807713c60f0c1138a690c9e439c59a8986844f0f0c22193bb04a609ec513840f044e0b1211bc2910462) (q (ReplayFast.packedGroup 6 0x26fc037880902df456c4ec40e190222752060c08b00de009c00d8021004a03040b49423137e26c4ba4821d01c226ec1d892310eaa1dd45f089c281c301bc22484470eee1d4a060c0c115be26c2060cd5d1361022e070806f01160f145ec80c10869022e0b7806f0116270c3ba829301c2006c0138021004a06842ec9749052e0aac1d091cc852f009c012801b004201bc04589c305261dd40b781a10bb25d242da89bb041e1ff440f89d9011e0aa414b42ab80de022c4e1877501c2402c21a83d122b6275440289d88343110c00d8447004a457c29b416f80de022c4e18775052626c407084a3003602ac2248447087203fe07f875281c301bc06080e081ff12bc01287a70f86061c6ae40e180de0b143ba915b13b20aac25489d306e60dc403782c50eea456c0b7900b00360a4c2248027088e009440289d5073a15d42ad86fb0ea62cc4bb281a101fe26bc04789bb1362038473742ab939205be0b7829300de110c013801b088e0dc41b982c50bb21dd429b924121325d920b7d143011601bc221844700422a3c2ec87750a6e15ac8bb816f14fd0a4e037801b00420a4c1b782ab08ae43fc1b29493086e0f341c742ab855627221b7c2ab00de20c44e44365896212bc251844909520ffc201929d2a5d0aae1b7806f05260b141b285e1037e03043ba810b095e402c92d880507a2275207bc0f705550dbe037808b13b2207c3d088ed13850d9614989d300de20bc92a42c58116270a155c77502150a4e14989d2852f01bc805950910562752149c22b046a01bc0c5808b095e12a441789c313d626cc47687a113b218642fc90008217110c22385e10a6d03b688490828117022c03780ed07ee042c4e9425d8ed62752085c6fd00de1e8422484470e1e1d4c4e687730ed61ddc4e589d513764704c6a95e281db27644e9806f0892110c076877330bd03b628580ed021627248a1808b0566110c00d8021088a45540b5417ba2860e742bb816a8217402c037880508762752076c06f018320bc4e9408f81da0dba045c9b50116274c0378373105e1cda045c9b500de1124222808b22de20bc060408b936a0d94658808b079a2cbc037408b89621124254844506e60d9c883406f811626d40458b2b00360084048808d0ae6270c0458b2b0036008404680910af215f4085806f107a0a4c3328573095e128ca5389d70ffa120403b8443088a1d8414b83c107861e142df898d115a12141629019206600fcc0e406f8116006c0108b2b011a02442b3815102ca05842be857913ae042c3fe89d304ba209c037808f07060a5c25784a90c260f043c28985130e24ec155817b148e0e6c52942ab952a2abc4d5988d142105ee2e1817b0556296450083ff20c50aae88497750736285452f8a0b02ea0aaa1c1c08b00360084595808d012215cc4e142938116006c0108b2b011a02442b989c30726275c3b0808b00360084595808d02a2042c3fe829300de0a5c3c18985131a261c4ab88ad12760f0c2df838313950f0e0458b2b0036008404680910af227221c1c3c113a6022c595801b0042023404885790afa042c41e91af0ae612bc25194a713ae1ff42408077088640644e684850da241acaff8e470e750a4e4eb87610116006c0108b2b011a02440b281610afa15cc12e877f05260e0c1f58432852f022c14b438394de29a4b308a408527022c00d802116560244046857d0ae61dfc0a881650af2275c08587fd00ee274c12e8449088e104c1dc883d0ea61e4c3f387e3075a1ccc14986cb0f6e26744c48785156a0e0c52743af8b72234a076c5ef0bea03b44e24393811626d21c7c08d16550dbe2fc89b286cb12c400d8021095200942228daf0d4a1c72045c9d30116275a0a1c3a52d6d04661db92012a1103b62238445024a1552047c7630eae293a045c0ed0ffa009c00d8021004a04643ec8143011e022c1078649107a15c42b29749138627142fa85bf0736251c31a408b811e022c0a181190fb203b425784a3004e006c01084a9004a0d9441e9749043e15c42b285e31386271430985bf0bea3d421b2c119028626fc1f8808f011626bc2218445092a01dc07687fd04ba12c425188330abe15ac4ea89c513861d5cbb68725130a036c07291951376576ca8a83930dfa1be4399408f82321124222916f011d0cb6203926e811f1f642588443003600842548445139a2704595808f065a1da439389b90e0a25c4814432d939a1f642238021095211144d9861d023a271423385ff2071050e08c879501da1ff4224844522de009c00d8021004a20d441b81431656023c4e689d52e921d5c3c18985232a0e3c19689b30ed226e20a1c0ed106e20d41e681190f2a1ff4224844522de09742218027003600840128495011601dc4e689d52e9226bc1e18789130a263c8ca884f071e0cb44d989b908061eec4e28143041e10ca196c7050fbd078615097f8823303b41b281e101da0cb44ec8821104a0fd410f89bf041e03b43fe80270036008401289d52e9226e41de8757042e08741f68785136626c44c2841102322364101816902ea5d744de408b88861114045421f804e006c0108025043d022e0458494865b07844ec83f501da20844ea89bf11d226e20f0c1e10952008405f911b1655078612e836f0952008405f82a1017a03b42218027003600942228591092a01dc4ec8821104a) (ReplayFast.packedGroup 6 0x81c1d2811b26c1159e00d84bf334e138c2d0928b249d151e29583948a6f0fcc5b344d78d7e2e92258c3012aa112beade8f5a895323fc65c89028947358c6b044858062244c488891511e62164229845100fe095c71340d78cf21bdc3e080d688af026c01884c7090e11044898911212223f484a951f2fa25824b8283250e020c9c08a82bf11a652ec22b40d7a9da4eac2a380d301ae06f21efc09b098e11044898911122a23cc84888fd10b24254be883df0e02233a233c09b0062017426384870882244c4888915212223f442c90952a3e5f44b04807f053a0fe408a82bf1142235c44989610d321954469963b0b26077a223c01b00ba121c48889152866111c42c84ab09c21c5c3d0807f0566119a236c87f2f19119e1bb881f21d9115e4508593327511364a5887e88931884cb4444780ba424447e88e51f4e5f42161d5bb053a121cb828173077e0b0a221c44303bd030ea5a80c2888b12cc8fd4443912624a42a043a780660e9a21dc1d531c910de18697cc886b0174263848708822604b82980d12260acc332957a886760348458765280110b6263848708824974356953087ef443cc0643f5ad52142c26091bb0df2062ca6343a7898e121cc2a9705301a422cadd8911122a1d94288864f11fa216433a96092fa6255408883bf2a5503b6263848730aa603484595bb122224543b2864f053223f442c86752802619cbe9894f022203b214bc01b09724edc5f2833f09ca1b4c85a8bdb2be644a4a7683ab07460e9c2d7829687e31ed4316918509e10fb602c84cd006222ca1f5c74b0b65089611284ee87a31f049ef43c58b120e3c2c343c38d5664d21e0c01b01a2014401443bd834a5dfa17bc6bf05ed0eee00d8bb2876f1f2c25e944705f23fdcb0184b311810ec696e8e1e873b076426b819728f50e6e5fe8c01089a2ffa1c9c5b124910e3e3bc9268870b164c4ca43838a165b9a1b9c01b01a201240c1879d04164c249bd43719006201c5bc436faade66921b2c1990c5260ea19bd559045d0b1600d94fb2cb646da157c8b906550aae24390a685531db429596e6854f348ccb98d18852f081c061429398e2067c650425d97ea210a10fc06b09ba0876248847883435bbc7ee417b85e24404a1c416f8fd61c8a0b5c6ad0bfa1b5208ec19d2259042e310901e81ff205c7a440f78c4265da073c4c72d8e240423640e1a0823d8c71e996d20b5030601988e081572444c2a408f8066422a045c2a10e4101be65b8d13198a65ec6474027879a413c13c9374804b120c7fa4021aa4225a4c49401b93a6009401080270036270c037877522b60a5c01289a72015009e2b6817a8037142c8a1801b0042009c2bd808b02d5009e00d8021004e1584047808b0a160a5c01291432016272c542844d100e2a02047c025004201bc22384450f4245a2045c297004a402c4b3806f0ee605ba013c01b0a16274c012802102f6161200dc297004215dc2bc801b07760ef44f7401b80de006c01387731395009e14b89d3004a402c03784490886009c403985f1569009e037915b01162ae200dc765052e274c010806f011e006c07380e513b627bc851878713ba261c462906e8037023c06d866513a600840378027003602ac52789ef0eee038c50490a322a20e541e3828a81570a5c012900b100e0304012900b052e201c05540c180de277c94a89f281570094010806f01c627644d889bb0f42177c89b408f80de023c4ea80ab0526456a055c02520160a5c40389d8811f27543b28787130e2314bbb408b93a601bc22498c6804b0084037882d13a5008604589bf004e006c01080252e92023c03781a110220972047d00b00de023c3e187c92461023e037801b0946030405680ab011612bc0138447004212a40128445137e5d244e986e712a2452c4ea87fd103603844dd808f2a121e9cb1682e5130a425c4d98619137244244e19775116e27144d7856720e1038606089d300de128c00d80ab015a452c40d89d9011626fc4a889d50ffa1b9c013802500425d243bb980f02161f544d789c30f260874bb640c193a6038480580ff018201bc22484451052206c14b821f22de0aac045806f095e111c01084a9011e58b4120861901ee04744ea89d91366270c15489c4811f009c00d8021004a5d244ea89d9137a023c4dd82a72a110aae045806f301e1efc120827b2c5a009c00d8021004a5d244ea89d9137a023c4e58759055d0aa61de8336843f2c6c07f410b81fa042a10ec3f1130a465404787e081c3022c10e89bf01c2272210ec06f0ed6087a07fc0ff043a087e0d089c8843b402c10e806f13a620a44ea421d81fe0874805821f1e7908763c0821c843f01bc060808b043e03dcc0789bf0ffa0ef44e189bb11d61d6c4c388c5070a036c0e140ff80de1dac07f89d51392402c0458811137d03fe06080ff00de0a4e3bb89ba81ff01bc0e1876b13aa036c3fe87552a120edc8b540c1811601bc221801b004a030410f824305261ff407f87550eea1dcc3b5877728a61f1cc1889db13fe281450489f901ca396c7308671023103fe149808b0182090c03789b10892111c07f42939392402c04580c10486087c037801b004a0a5c40882a902020974404806f043a456c5918a0b15262b2414942a9a01601bc3ba81a0852f022c4df42938b82397210ec08b00de456c55541a18116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131cb04891510b2244c49a937f0396073403199630c5e00c4b389473057e0844a4c47439d363bfcac790208da7121c03199630062026c2638911122a424447e8859212a5c54b6f97d12c1259c414e82bf11ae258449785410e8613e4c8586988c4b52cc69345cb89060174019967b2fa201fc88584528b73018c92e89112b8e4244161951e8a2b5b4c22982ab1e462152223c06d0906334c7b88f4d1bed097e0368e332b5a381a06bc5cb01ae04e6b138d8c8263005caa240d79e7a035c31785cb04be3e146388031090e01745e8967b122204ac09988fd1a9a5f4434881311b3212e49dc81391b7a1ae439586d31a6e658ca1984e11b6904e62968487098e2f4448888fd2c1214e402e94b31a6e4dfcab89963038a35646da983301a20c1c91991ec826300c402e848717a2245442c807f056e244447e97d10d224244317967b026204e42638771088e36f483586d312c234dcb6f88d6888f52cc1ef8d3684bf13041898f3d0c5e131c220825f0e5623149db86651f0a1dc42238cfb191a46ec5ed809b031634642c685b91621111e2608313276e19947c287710e5657143b987b3118a1ae45e885150062111c48991bb0cf224d40c588b30c4a38da3b8c4832c1e00fcc03451589821cac18995c50f66231435c862f090e01745e88913122a24d442c9471119200c42238dc91746145212fc3131e7a3e1412f877121aa33ea3b8c3130ee218bc263848700ba2f44018967b1226244448a8133027204c449a909111fa2164b04807f056e1fb48dd818b1c2e5b7ccb194988fdb388474c957117463bf23b8d4b321aa40a212fcf3d0c5e112c24195752c1e00fc24a891312222454479885908a6114428587ed04be3234130cca132f62e8c65a425f8cca23f42608313098e110402e967b00fe5824095825f04c2095c29c8a2f182621142c28771018a44c439790688fdb52cc3f68ebc919337cc734997b17463b4a06bc5cb01ae589c6d640d78b9636b479e83130982035c35c872b17ca4edc33288c511923e1480c8d111c6200c45ed8487088e5e2c82448b389c21edc45948c98906344471888cd2312045c10a96c6918b1304189942681af13041898f3d118a232480c8d111c6246ec243805d0d7e233465790550e5e102406b88d9b2c64122466cd1100ba38c4488891521222164c3a94711e1e2e8c75648c9a966435480d48c59e7a120ca968e311f0a344403188c3b2c62306c2a88b98066017424184c71226244448a88f311fa2164b6984532c125f4ca388673183522be26086bf2161172e2e588af1b1a3cf445c804109823fac2499363271a142c7fd90891182631480048c183363a3245ccf3d1f0a5e4c7e29019111e33ea45bc34905e122ce27090af096922be2e584c71e7a22bc9f58dbd1b0636b46cc8d050c5e011c25c8493271a34dcb968d533062244c285893531664e9c6ac8db509c60a32457cf85115e31c46c1888f1b5922be7c284c11ff618bc4578ce31f8a00c4b3d81331cfe09548f448af9f0a33c4447cbd12aca0aaa2e5c8ad111d145628a85cb0b16164c25a84e10c4a376a447c4830896223c6c18f8518e20b6c24a82bd1615223e79e93e91f0a223caba960f194239fcc7a8914915b4fac6c64891813a553a089c1131089223ec2a891510b23e047dc90a919d9221624987e923f609242d585a9292d21fe125962f2d2e634483e48358926011c41a484f89c21e62222c4452ca1163e18397cc88871ab4031809b098e110492e82092b8e2efc4898911064e04ec84888fd0b1e547c2358115088520de27087bc906b14b40ad91b3012a4dbc13d81049067124c0ad936f23d920c63489920905b071418c934090571fa49a04271aa263e1200dc01b04e1019e00d80669053006c48b482780362f7240dc01b26f5205e00d9690824f006c093480f80362e8214fc01b053d0a8e00d82a29017006caaf4803803642d23f3c01b32591f8600d94748fbf006c72947d580365f523dcc01b0f7109ce00d82728f93006ca1747bf803652f23dec01b240d1eee00d946e8f6f006caf947ad803656e23d0c01b2a651e6600d94e48f2b006ca474793803642aa3c4c01b216d1e1e00d907a896b006c25a426b803609aa014c01b00511e163568099006e0c04abc91dd10ba217cc99990a8f031ab404c84c717e25b248ee8ad110b91df60e18ae88eef2444b76476fae820c64c1a476d9ec23d623b1c76305f265223b1c6db0eb7244cc2a4757a2f6217239fc8f30bad1cee00d806504960c2c88298a30f711c9600d965a8e3700dc4e347178e5a30fa382d2d30e8e1d349d14701b1a24d5237dd66327dd1b1e3968c1484ff0c3c13f420984124972354c3190d4b63cca6b46a18a22422a33ad4af2d361f0c80985e48c831afc24184c708826154c0689130cca004cc8f86f88c630c8cae345ffa45e0c642ff90948c3b47dc2ffd56f30a917f624198ca8bf300fcc0645f5a1f216222f0c91121225e721fac3150d060fd22efc5110b911766ab795bc8b87142c0ad84d28b7f1a44c4f41098d721ca408445b9978621aa07bc1d901ed16be00d91050496628c1a1944516662e722c8c9130632636c469457580364414937824b3146101c1a783ab2dee03ccb484573b3120bd2103c01b097642d42d185a529da4b8a08dc01b2dfe1394a8b806500824f9c95490e12cb6) (q (ReplayFast.packedGroup 6 0x3cf408d90db0156401c3928f8501ce23fc588886b10de4244444889b122210dc10396272e7a3284a7e8cb4840f18a41039789090213ca103c1cf0c5203a40208ce881d32304cca822281cf1c94243803101ce52040998e9932ca5e22073d01f1d66013429280e90cf2126c33f92a31e2a06bc13240ab8dfa081c05581cb01cd02ae031848332c63ea42d084e10c6e5884055420780c6120ccb186fd0e4a3e140738633086e417a08dc2630a66240c08d88c50ee1046e267811b040e33ea299cf3d0a6e14cc8038725118a373cb9e8e37031a3772299c05d090e3cf47c282630a6e131c2998fe13282215447e96090a72409c0268525235643ec2dc905b0c5223722dcc4bf0b4218dca679383255d14ce79e87250a66388471b8dcf21de06340d78ddc8a671c94299862911d514decbe90068a67081c80f42639e7a3e1424190db04c614dc48084bf0e4a589c2994537890614dc2b3c06d1c7914de25f87250a66046c70b45339942323468c88032f16169c4898cb5111253f227dc4bf05e71b143d642638b6a1bf445c854c81db00cc0769704844b18742419211006616e20bdc17b01ae3cf417982251f0a2324131849fa5ba33c2131cf3d0b6a089424f8f8504c6232425f8cfb29ae23da131c6ad00c6026c22082fd064647dc4fe99272e2621ac43882630cd219bc12b919b027622fc00998df0f365fec27d449f9f0a239c03184870da6658c6c7861f1fde149482e893124163c74a708ebc844b3cf42998f850a6e089424f92dd19c652cc267449f897e127c2b394d71c05159ea5988f6893f338ca598c84844b14cc7c284c705fa127c02697890a4a46ac24086650449127e79e85331f0a14dc86d86ad098e110474c85f9093e133c67d856711fd17e667d96ff1df914debcf90050a6e52cccb08dce8a6f39fc4c0891323361ab429495932f4e636417c858b09a204ec332809d26323b82299c8e71f0a5e7c7f1952d1c7d0bce0bd82c58bfa3e120bdc17b200d072e24184c71d8661542fc8f23122105ee06b8533058a05ec0e582eda5ba3faa0e5d79319f505ee79e8f8500c6131c241996302f6589c7618d190a161f120bdc4831e7a018ccb18f85098e05ec30e8ec30a161f144748ce082f7120c0319963089612fc35f830d1a464174a148041039a4eecc13817b31620bb49c940e78906018ccb1803f32ee5b1c07381cb12262444479909111fa11442299095201a19ac14e9083226a1a62162c533016612fc79e8f850062230c29b831311da1afc162804d0a4a46ec9c4938f0f8a19e427392a3101d0b1635f83132b26121c03184c71d3251c4099885510b25204a9c888d11fa24540e28319201a32bc27982f30a72409430f82c50c2d14de243853710d25e4c7e2453780c63f8cca088552122425418c85369187121c03185b5118524a6a59806c8a6714cc80349039a424b748134625ac921892480d8af1c791896312806c91d7121cb9488ea8bf3131c24185f891834a647dc4771ac4e3232299c4bf1e7a0c347c287710a661f2c46093eb120233ea460c4bf061a1f2c4769593090e23044758859122a13cc314901f120314945f494a691d7017424382ab28e239fa299c7711e7a14cc46089291e7a1dc429988eb27d61204bc4877117ed23ae9f588c111ce240c18686bf097e338c2798919121a24043d998488a671dc418695931e7a121c02e88c111d614cc46e89178c6618a482f453380ba121c2638fe5195e244448a88fd10b25824a3885390a6639da460c7df0f8a14947074771861a1afc25f84c7090600fc3b887cb182e1be23b8c03f1e7a1dc44608917125318cc31493eb1a3d245e01f8483061a1afc25f96c712262464479890d08a6199437c87b311d233cc4808fb9120754b46464901a002639c80548e9861a12fccd348c18906131c86387c58c6e12fc0e6830d0d7e533c49887c517364b4a3b8c30d2b2623043b8952d11d254b401f967b0266373a460c5b50bde230247fcd1925ba407a47bcce325ba3f12476c6430f9612fc189872f30fe1bdcac885e291d70c4cac9848700ba23aca598dcf28e2216448a8caf1c8123aeac984bf21aa02bc74e9023035e063478048e98c6618a471d48e79a464b748144533a5c6149473f86790cfe06dc29948ddae5265023b8c5b50ee222e626386291172615a3b8d6c7122a21641558fb88a9b00c402e8487098e59ec07396c70266244c4888915117223cc47e885930ca5b4cb04807f0ce65a92267cc8d25ba38820e6c7cd2789035e06b8d8d1e7a07347fd854d09761dc426788df00c612ec682995f11ba4022267cf3d099e3bc2470d4d71dcd23763dd90008ee3153425d90071e7a3fec0e6877111ba237ea6b8fb891bb12ec31784c706a213c44898e1729ea64348008733201216344e7813a8ee312ec26384411c2e3bc4c8698ab201115368038ffb1e7a3e143b88fea829315340a4488f9baa592476944cf8c5e65ec267987529ce62ca3a1d97b11ee07143a143639c865924816416b864605ac1b195c6908b13843de87992175073679e8f85108a223c0e68cf0911f3e144478cf08ee33e843b8488f9e7a223c7dc952d1c2d23367e2952d1c4121167c28f3d20a234444228e3111931b4c4c048459a223e14018860b2a5a3f5a108c44b1f4210f424a8b4e839b2f444889091212a23f4be8829d090e) (ReplayFast.packedGroup 6 0x1a4c8288d11041e112c06d806d1fae15d4718846920a513465b8953a87bf421c2c242c38d26119416199370422401a161c20f0d26112c03682c31c7a323470484d102210b0e0d8820f0d26112c2328495098e110404d86a500660b0c3998bc730aa5c1cadd980d211616f414c850d0b8255b41c083df0cf90b0e10786d31f0a0b0c37e820f02211b4e37e84672d8e1454354c5fd1fc114560198bab0a291a960318ce31a421874ad695c71a465cc47c2469388ca027cc48806e8cfb119c1d3467788ce56f2335ce0b191e0aac6fe45ff990201b466e45f9adfa33ba1fbcc852b5a31fa088c4c709de244447e96092b76245442c891311e600ccbe9970502220b041fb42c38dfa094c16144698dfa1b2c2fc8469088d17e6ad6979f19ed111e2238f8c8bc316ac25a45b98c3e4b42161c03300ba121c26384ef2b8e603484582c312223c8ccbb44d1890e027c232806f0362012422085b90166234403680a905f21344a54875f0bc2082477545e1ab761a4c243925d122609fc7e0809d2f3e04ec33b859b0b3a23522dcc487013e119403781b1041e036c2ba84430882121c104925d122a216448988f300ba0124707923f01a2375a2bac487098e497448888fd2c12245442c891311e615d47038e1d0066114422997d32e0a1d94b3e81110582247a2bac48724ba2444848934b044a3f0229bc48724ba244448a909110b247dc1558e23074e38ca174c0332b765c1415e843680df035c0378d8d05d23cf429b85e10c5e131c2784537a526385a299d3211bb90ba679e82e900c614cc25d8537090241e4b5c867d0d0a657c42290488a6f11a417445338bfe4062234c063072f5cc4ae342e9a52638c213fcdd900da3be2130c4831fd501be06b82e900de363479e82610976385c04d8ffb0c5e402468296db1226244409d90910b16547c0e288df04fe33c418ad0051d1909feac685f884c31b2c70b809b00c603843178ec704c23414b6d8913122204ec848858b212a547c18c81c504fe0c543528fc52aea39fa18ad58d12f63b9a13fc62f2db62444848951f038a026c489813b0b16245442c80631d8e09fcac6831519f6488474c4315aaea0894650427f996a10b477e42618c5e018c81485371e3a120caba997732c63af40e2902f20b90386031901920a6120c30e82251fae344435495c680df035c1748d8d1e7a01bc070826120ca38f468297dd1fc1098626385b881c34384828406f80de09fc130902709060382130cf3d04a60984243846932da385a13fc06f1e7a38c48249483203101be79e83970a660984832902700de38f424195751a0a65ec75d8fe104fe3c6a130cf3d28ca14dc1309627062a38846828fc4862b589ca3284832aea0c54682997b1cfe06ac7734315ac4e519418a804b0aea373a130cf3d19f63234cde957504c114de8148e3f090655d4cbd8ebd03563c72037c62f191e33f4cbb84832aea0714037958f194514ce1cb8e3120a2414c68890192c4e18747eb43f59cf618746e643978bde094c79e848700ba0e5c5e880ed122a216491087ed0e86388a1cbc5ef04a603b480c42e981ae0ba46c684411e7a3fec317839707ea5f7480486ad2db6244c800963b0d9614ca1fac6cb0c5e11041fa86ad29665b6c48990012c7614ce39989ce87eb54b4365806d1fdd0e5e79e8ffb098e0e5c25d83f50b72242c69043f5872e3cf47fd862f17a2244c49a83f5200d0e5e7fd8f3d0a6e0e5c29985ca872f3cf431784c700ba2f444898911122a23f442c97d1244243841cb462580666192234c0ed203d0e5e484844112523a6c810858d072e3bfc2348890872f0c240d583968a6f14dc8708625205914de5e8891111fa5f441299029086f00cc24384c72e0a0a6421942e981ae363479e82e90d9614dc25d84372a5a01b43b744378a6e12ec17486cb04a63cf402e866b0c5e2f444898911122a23cc47e885924421b4c0368929086d1b4e263844120523a64c5597a31df919ae8298929203114de1748f3d0da614dc4858d108a6f19ac29b8cf08edf131c2209029203233ecc5594f51df91b4e8028ffb1d1a19aebd185f9898e110480498ab1de114de95d94f503790ba629b84e3098e3cf430682e90b9617e42dc8b691a4116e6a32929b27921a0c0c584810a1614742959557288216e2306c4c10976409a174c05d09c6172c2fc8bd11226245449a885924420ba431783f485d3138c75d852d01a61e6417443f5a79250c41fa45f98096414418a93c90d063e1c28e94310a5663bc9f284b48b97438481345b98f66183229bc5ef04a603b4299d0e10c4913ee27287bc8937139429284b70b4218dca67984b242a1b04a5f93192356005450340e789ca12dc073443786a2172a132d79f1b05098e271876e8447366496e8c7081af035c6c6417b8c6618a46dc40d781ae02ac0bd42078d724f6a055c4bf1e7a02ac36582c50446018c27d8263035e169c132804d0a4a46ac90a85eb21f6081a132d95f203d098e2638f3d3302547c848891104c65e2424084ee84c76604a8f90911222131cbff901e84473cf405582c50d9612fc7c284fb21b6088c47f84cf09ca098c02692dd2f1214948d58ca109025e2c489888929fa32d40d785a70bd612d436094be84c7512c67d4223af3e2334bc4979f00ee12fc12a42078c864aba08dd52d1b9d039e2d087bc8157))) (q (ReplayFast.packedGroup 6 0x27c232806f00763bbc065829b0976237c08d80c7048e032c14d90d505f243bc0c584bb007605ac0538e1282d7131c277891111fa42441a886cb00c605ac84a86fb0bda3ffc18c88312001150686a830d200d0a6e065934d00763c3c01d80cb048e0a6c2a0859b025f00bc02e80c7013a131c220812e8b3749cc66945419a225e7c7eb429b836e39ec64e979f24e639b2123c24700764142123d7930195046e01d811a825f26044898911122a56ec00988fd10b2582403e812f0cae0a6c04e8441048e21dc49589610d321ab409d87350b36150207bd4f300320c4c35f8705264d032e0659019007700ec9a680f6872f04ac9e6403b81963bf407b8397019606dc01d90d1094e0c3c025824b08334e4c3a3874d0d0e2e5a01dc8450112388420c8f8500760c140318726908b106467d805d005e0c14393c4410b26106406381950e4e409c1048fee8e4f0cd43628848883306dc74c439781ee4f3c07b84c121a203dc18984c1274903de1cb80f70196106418490d51dd5106626384411952222420c88908d6f18bc79e46b1837a518a1cbcfb9013e119403780cb072e1adc39386b08f5b3754bcf8c7a8e4f3bf40538ddc8d6f0e5c04f846500de03dc06586b70e4e1eb40538e168f5b3e1425d87ad321a110480382092f3e33ca393c4410e4e38848138209289640a2393c441108a333c7c98df3041256ec7ca86910d8a13948ea83490e4e007c94b4845898e13bc3e2844112262454444885927024c8415581c507b633f4762820919fd1f16bcf8c848d6f032cbc986b68f5b00ec3058c8c8d6f4fac2328cfb05b61254b778b0a872f0e5c77846b184fe32d22c8c6af22190f0e656979f1da50e5e07b83c32f260e5c8034435ace63e121cbc0630c62131c220839687eb424447e90950bda0c6c32a869912b61ada1e1c0f701960384020952500c618c42638441204e0e5e27795c71226244418d831f1112224447e93210d621abc2f68699109a2562070c0630c62027c232806f041e038467d40f781ee032c0db839724e6393a1cbc0cb072e438493981b70882372474d820925263a721cbc1b71caa018c04d84c70882164c27785912b8d0b1673482ab193103de07b80cb058a4fac0db8441108a395410483970976373cc868ebc872f3a74a258dc8858b06dc73f81b7098e3284277891510b20aac7c240f7813e11940378063036e110407b87c5058a131c277891111fa17b43489091212a0c6448987c50d9606dc2638441072e0f0cc908e5687871b2c44886ab313e3af21cbd51f200206dc0ec8e4c81ef083c07b42c58412571c1918e4a84ff5e7c7c240f7839606dc26380e109de2444848934b08ae3992070c4c709de119c7c240cb813e119403780f701960b14070827f0f5a012c18781b7088202741cb86ad24ba2444c3183c31b9a5ad47554397813a0c3c02581b7072e0f0e01e80c7086a0e021cbcdcd2a963ac213fc2c501c2018c86884a7061e226a070c2c5019603dc365844b01c23b8c13f861d00c6571cb988f1281c31b2c0368e3108960e5c37e80e0872f0e5c1298fd7028b131c01e80c700c602742208144872f018c365806d036e0fd41cb8eb0870338c40448d10858b0b1407b4145b0aa571cc06908b1226244418d86671e46004c84888fd32ee21dc9f7900d125e0512065c4c7169a06dc72a80f7111a012c10781b7098e110404e83c30066225c18798552b765c1421a980d12260a6406583811121225e2208209022239fa1e1c0f708820824446804b036e0f0c1878897117265147cc48b985a2018c9d7801f24be0a1c3bd913f1e9e0dd244dd7df2b8d225e57b8ca4878703dc36581b700da371c07b888d00c6110426398552b8e0f0c489488d898e2d344464893aa3e42542f6900d07f20a7408a81df2b42224a446c1b70bfa399a320cc952b5a324a07bc0f720a24384320486f8496135a422c1b71d750f0e1e188908f5b54b46ec475b81361d6a320c0f71e1e1eb402e80f70236110404e864105863e8a320c7ad01ee046c063809d00ba00cc260830d0c811d6e02e844105871214c2a411b836e3ab207bc7ad0066131c16186a1036e39540db8ebb041e06dc2608313023600cc07b8bc52b0a114c332862d098e11043ad88910d561bd43978ebe85871eb401984c70d42083c0db82c31cfd1bee03186fa821304247f247ed836e39fa3d6c7ad0082549480347c5836e4fac75d47ad9a22131c5a681cb994206de0e584bf036e1dc40248f4303951dc690986a88edf4b0c67f47438066017426389812e0a422cc068911122a0b043b288fd10b25824abe8b0c8da74af4354c4650d4b027c06b46938e4a3f72329d5e51d16469c9f84575861a1afc1f9992a871b0c3435f83f317490b0e0199705057a0e9a108c5152d8d072e04f84650092072c240806f036208440a9889701510846240846523d266f20e5c1cb013e119403790e909763faa0e5c1cb04220b0cb24809f08ca01bc71e81b1071a5eec704438dab5a0e32234c1b12f75072e10882c3013e119403781b103960e369a88f8483975f2c25384a102a606c40e5838d0c3e194c121438d82a665dc0e286530471072e354861d2b5a41940e581b1098e13b4cbb8911038a50cc93b838d04710b0e10884c12f96119404f806e8423027c232806f05861a4c232905108d264dc10844698586) (q (ReplayFast.packedGroup 6 0x3994180892081570bfcaa8408fa342217c2dc407f80763504bcf8d3e807700ec25f807f21a202ac04740b1a6da5362055c03b013e11940da80d6811f01fc96d803a80ff01fc2418feb00fe1204bc4803a80ff01fc0478f3d022a046a047c0b1011e01fc4688e08811f00ec03f81af011e4af425f8770811f00ec03f81af097e484c055807f013e119404780d7007611944688136811f032c03f809f08ca023c46880d6815700ec03f81af097e484c01d846502d64af4055416b807601fc232816b11a202aa0b5c0cb011e02c401d84bf00fe169c0d7809f08ca035c32285e50a1600ec03f81af098e518c015908b1c41023e058803b00fe06bc2d384bf036e027c232825b011e142c2f2864501ad023e0478e230cd600f49da408f898e05ac1fb808f1be5096e63c979f1b8904de0d785a7061a203c8e592b709cd02c6058807f007606bc25f830d015d02c601d807f035e12fc909803b0da600ec25f807f035e484c0584115b16a00ea058c0cb00c6026c0db84410162045409b8f771f8e0b0c672413788ca027c06b813719fa1874693803b00fe06bc2d384bf0c8a1794285851b0a4e5a0c3ca99a11a3504de232809f01ae00ec03f81af0b4e12fc32285e50a16409c5d59682822b131c7398e9b19463a0415588690a2a63ea070c4c700c613bc4889091016a23f480681150bda245442c89132b8e0c6c18f84412f3e0382058c03b00fe06bc2d384c700c613bc4889091016a07140c1801701620be40c288fd0bda1a44489919b08ca027c06b84bf0c8a17942f485270f6646d436c866504b66252070c09b005e51cc00981370cae480a065c03b00fe06bc877403b819600ec070848324e64062088c1a7270d032e04f846500de032c0d3935101c100ee08880e104c200ec24185ca8077027c232803b00dd098604f846500de1b2c08880e1036e4d440d3804b0612092c05684a70831037606e80128077038401d81a726a1044693980e181c204449a6826084bf459c710411181c2044413042478b1a1884b8d96ec8423459c6ee412fa2ce373a088c12f0222027c23280e100de013424091671c2d04be2a08fb901c2027c232806f02224354365806305f2590402684812d7241e4263936521f60584cd9936f05660a7cb9782d906324daa088c0e1090e33c2070c211025e038403f809f08ca01bc46881a7048e0444a308e1d1c6648449b88e34848f01fc04f846500de2344108812f01c2091c644964130d6097c70e424781c201fc04f846500de23440978e072f3e084609780e100fe027c2328df711a201ba097c247042204bc070807f013e119403781a72f7601fc0d3946111a206dc14d8e23191e37449ea88fb11ea216c48a97d32d8e56f4095861f0c5a0b1214dc5fd05350b1611d824303d210c471d429b80fe23447074247825e038403f81b7013e131c232806f11a237cc5a68dc4842304bc070807f013e119403788d11f0a0844c358e3d00fe027c232806f11a2382403f809f08ca01bc46895ad1c4108467c2807f013e119403788d1025e03840db8e091b9e388464693d525fe0aaa0b5d5ad0f8904be04f846500de01fc088c1a721dd038604f846500de038403f8063034e0c1405780a9094e006484940e1822204bc070816b1fae083c1088fe308ae4972108c4431ef105ae088812f1fae1bf403f820f1f0a119cc9195bd1fca4cbc7ee4111825e038410780632f3e18c40888f890976260448888fd201a4244a8f81152b76018cae3831f0636245442c86312f3e01fc0db844102d639b43dd802f1f3e59c42fd8925058216420b5c07f1302244484888fd2b76018cae3831b122a2164489979f0c62083c04d8169036e1104449963b0d5e1a644ac88751cce00bc71381730026051606e896c8223018c318979f00ee1b2c22381111ef904be7dc812f00fe5904678412f9f0a0384ad68fea81c304bc03f81a701c205140b594671fc105ae107807f02d205ac03186311f66415c155846710aa56f40e5d09111fa224a0a2c0e1028a072c7e08f71036e1d6c73d41cb898e3f143f680330d410516070812f041e02cc0db81cb0a6e3ecc76081452059072e070807f034e072a0b5c07f034e519a097c07f034e05ac026812e82d7038403f81a702d6072c81386fd05d1072ea31801916ce0c6484a886d10b210d20b5c0e10dfa083c263816b1f8e3f6433e84ee82d7038437e807f09821f847eb820f1f8a19f4ade8fdc828b018c04d844102d5038603f80e1009a069c097d463200d038607084c10c1a06dc26384ef122623cc75d93d520a1038603f84c72c7e072c67180e1007a422c2888d1081c3038467b407f819662b403f811b841e1aa203fc0cb097e3cf40da92cb1f72032cc5684650d4a032c878811b019606d495e84bf025e0514909805d098e13bc48a88590d960d441e1806d00661eb403f863118710516097811b019606d495e84bf195a56b49098ca6825f046c06581b5257a083c25f85b5036e05140979213042104bebcf812e8423131c277891510b21d0c1624145813a131c08d84ef12221b2c06581b5257a0d4425f81b70882484c108814507ee3d0c904806d002a33e48ea85992caa33fa0a2c4c709de244447e909100c618c4a8f900d27de071429c81450ede33e20a2c0630c6256b40a242118c8232620b5c4850421046e80397b50197) (ReplayFast.packedGroup 6 0x22244888481090e2c14b6d96ed18e236fc6da804704e236ec25c949b0d7e354c9878d4d0a3a549ca7687c10fca1ec41ed83e526423562138d19b05fa1ab41d798de805f00bc7f54109b00a223a017c29f005e131c7c28037021212dc96e82711c12338c1498fe10e4a200c7ee85a70b4a168c77394ed26320d7c73f4293890e00dc26384b084e34b7429284b7006e131c5d782fb099e09c469088030b4a168ca768b3d09025542138c525096e00dc0558481324a1172084cf85006e04247eb8e0909ca09c47f084b90526011c24980a7051a4e348448f3d1dce39fc7ee81c907090a4e25c84c719c6121cac58f3d052639fc028852d2772055c99a8bdb1dce3f74bd489a12b790a4e0cf898284e33e1401b84c72af20c0442e885f11fa244c1388ce3014e5f0c79e4271898e121c02e958b07e2504c8d096092b7a3cf47f281a10c3e14e40f8956282133e1401d84c728ba2174431908f217e0424138804709260a4c79e82bb09ca0b0c35c8d53293650ac28598310b165f6c7569089051a4124a7e8f0e85873e1417d97c320a10aee71e8e311aa6526c317819d0a16373c2e496350b1665d471b42938926011c0538e3d1c6212e46a9949b261e142c28e8dcf2c6a53b471b87ef09c218fc3f095271bba43dc30c427182123e14a2e8863217e2ebc01d84c7191a344469084e50d7212e4a15858b05861204a4d82bb05263cf4138862f1a3217245ed991085873e1417d93e085771ae4272942b0b1612e45d7945d10c642fc01d949b052609c468c8bdb211220a422d801500324eac28581d10cc6173438893ca84e36114a2e41099f0a5174430887b10ba423c43288bf12d60bec01b84c70d962fc4055861f090209c402386dd02123cf431786290c6638c4824905500ca1fa4cab8f0f23a60924756852d0bb64444b7393293022627a124d4c5008e5b9c22e866504921b540e293768213131c7c280370156120436582710dba011c5f8861f28ba217c4898865117e0bec01d846502c2029c71896ed189e38dc7208109068e0c641ad835d0566104cb2e878f0b12176c2a383d884e33e1426386cb28ba217c4898baf0076323468896ed2e5a34641388f3c8557131c243802d01550a7e017803b08ca035c69b8f851b06366414dc0a704ff5e7c638427183e21b14940801f062e22da017cfeb04e23e14017806325ba09fc14d8ce31fc2121c34992dd19c6658c79e97951d5e3b9c8468e7e85374b745d7945d1a422174848951f0e4a23fc0ec8b1104b632d213fc02f25ba3e1413880630076131cabc885d10be424448990a5063209fc9598ce284ff3e143658525096e00dc26380ab09021b14353845c84e33e14017803b0446360c018860a84cb06a4935425baf2a3cf2017c02f1ff508a63138c54836f18cc62a402f805e3ee20b8d8bb1cfd04de31084c72de100be06f802f098e04dc7c2945d02d621740db902b203e18f40b841b7898e3e14a2e885d02d60bec0db80472122547c0e28063214a0c647c2803701361104249825b211208a2130c6b916b908a624990670dba18f4114425b8926416c35c949b17f23acc0638f14836f131c7c2945d10ba0bec01b8bf10156187c24081b684531fa407041b78d961b7423284c72f863cf48488063214a0c6447e900109c2627c07086910cc211bc29c912b2c3e41fa0b8c7e90d8a03820b5c2fb006e05163168c54818f164c0b880c707b6525209bc0df0c423e1408dc037022b0bec62a4109b13e1984be340e180c6424447e90a5105a547a06fc03b1b1901be31684f112261d3c51e8665070500be0378ce300de00bc688408f8c92070a017c02f00de023c06f8063098e5bb4278862d1f0a349468c8d2128ba1ca43f484e110ba4d9caa040df84e2244a047c08f00df01bc7dc807f805a121c263909d1302554448883532ccd01be243802f0dfa00ec263846501ae083c0378d851ad235fc23384ed2b7a18b40848d8080df00bc01d8dad08ca035c10786fd1f0a121c03184c7088259cc01882bd08ce215c42a82292b7a424447e81cb214a5b34b0481d311220c6c32a83f50d321d04c83895e805f00bc0378ce3005e01bc047818b00c6131c17f80a510ba217c84888fd12264294a8f84f106320714688861f098e5bb43168d251a321b14415406f8316260c03f402f8d9600ec232802f01be3cf4037811519be332c0ce80e0822b131c17f97c31a21037e01d80df18e2338c2638f852af200dc42e8bf12122187ca8f81c524e9037e365803b011e037c665888301c30c04a9440df8076037c17f86cb1942064ca9440df898e00ec7c2957910ca22fc17f803717e2187c42e90912a3e071411f841306c20aec03190a506360c7c37e80df01c2343c2d6932f12de49aa070c8fd00c611042f985f703b624942c8846e81bf0bfc3658ca1033e54a2065d3ab08b5023e01d8c70805f131c2328487005e083c037958b181e00b405583011ee100be24384c71e7a00bc03f802d0156023c2438f711d9e037cc3b407f807609fc6c1402f9e7a1bf40b4802f21ea3cf424384c700fe00b40478f8480ff121c01d8f852f3e35fc33b8d80805f3cf424384c700fe00bc06580ab01c2023e180808f2af103867b8960b01bf217c05b40cb8dfa00ec132802f090e00ec6b48d71130203840b9891101be05140e5407f890e131c03f802d0156)))) (q (q (ReplayFast.packedGroup 6 0x409a235c02f08d65014710446b81be00bc61494051c61119e022845781a2111e12580288417146c39e41ad809e12f42d381ad239e200c3ce820b0496206a221c63d0b061e3ca5a443581120194022824b27ce477c014988724c910ce0688cd488332bdc0174405a7561fbc59843f789264d1a1facd3d03b2352a103c4bd0e52081a1f8c6212a0d0f760e288848787192480543af808a0c2c2d74385869e664c1d192d687071a0cae0435f8d7a17821a5c4b924850d1e69992dd1a5d0cee63a80891a7109c66d882711b350cae25e86b90e560cd4183941f2f222f94be687730cc2094414b41df865622540ef42e989721f2c323987f0a421bda164ccf301123862162c4bd0a5253a432942bb8c9258e214bc335333622ccccf42598e560cd418392ab33360dec3308425086230fc38f84e12249086e3f287c11dc9084e0e0823c82274c4468095ed255213940f2801f0ba103363248dbe805f00bc06f40c98076120c04499a8817f0c1c05f402f9f0a00bc0648483116200e404c84c70882086c61480cd04260174ad384a9080a153449e846b10be23cc31496cf0bae4e6c33982590226215210dc0c91e7a084c10d80c9090600bc4588879052e3feccc896b50576400214bc02f0192120c45882971d5e3a3215dc62107b90a5e0c5805d0072120ca9181932d8e079494885a70c3e08ec250812b2919086e42f8913174d084e01780c909065b9467840c99f0a00bc263803704363fac16280c905f20c0414b806328fa3fec0ce958728f62174848909506320ba40e28212852f083c23282972f420aec6468d21019a0d1a14bc20f08ca38c482880cd052e414a064c21b1fd60b1419d80c88427401c5fc8ef0819300dc051885d2122086c0178feb0592547c0e2909506320b14588947d00c602cc107803b098e11042328b8f1e1e03245fc90508193124c82480370132028c42e885f1226218443d886512d61b2c0dd86dd20aa594482994792db6199410991b3019214b47564347852e348a164c02f058a00dc164833b898e5f0a164c0a310be244c26392b307010b1679e8037005e3fec16282c905d3217c48984c7256633c2164d7a92c163bc4caa8e8c858b124c0409001308a0284b05818b10663a3215dc0891c2d0ac60e18ae4854f164cc2880c6817f262c32e8333003e02fc05d8b7d03ca514210dc02f054e3cf4158821b093e00dca3e8efd0b4e086c67d8063098e1104c028e990332471451f947b10be407c0e289130576409c25e87e1205208bc1dd902a8577471442f891310c221ec432896b203e21740cc85b501320c040dd80c9205618e481442b1854e00bc15d82b108ca0b1416482f91c2e52cc14b90088593121c38d42c5a5ba12dc79e84c7099e52cc47384e5067e1cac39288032a8223fc2d385a50b461f643148cb529da0cec98c8ca0857700bc15382b11e7a00dc01d92dd0a4a0aec71e8d21296624f48328ebb067e014424d905b0c520c84b3d8c351e350aee26382a71e7a55e442f8913037600bc15892dd096e4acc23284cf1a4a52cc19988e709ca1cb436287170f7a25e4330941522550ac62328f3d098e388404494b3337a33ec81482b1204e12f440187250b4e407c1908efc856300dc25842a7806e0a9c7f582b10576083cbca82c5093d0aee0178465097a0d4496e852504aa204c70b42b19fd6121c24f42a7854e0ac438d42a7805e00ec2328481090e0b2415880370882028c42e909105d2018ca8f91c7096e4b7432297951a42328465a82bb28b20a9a174d1c7096e133c96e85252f2a3484650845d08b6064c00a86650a5e340469142c9b33a409a162c4c72cea5c144c181731222064c161d091223d0aee01b80a310be244c430887b01322174432896b10ce16d448798df2db6162c3d985f30bd2062c06442b18602401a017cfb9005e037a0e8c483098e6154488909111fa42542f6831b086503be17d9550805f131c017848300720b24aa840d7ac7660f2017c02f1f710326b2a947931be1e5c334866f01ae032407740eba89e407a017c02f1fd5035e27b8512805f035c7c2945d10be244c42e909110ca25ac17d8baf006e00bc26382b12aa247dcb6d848101d64b746468525167a1994a3c8d210fbe19fc33c88ff2546189c28c8d2481d70bec26380372aa21204a2e885d212247dc42f8913175e074407582c305763cf2161d6eb2f864124718905109c612e435f98788577011c42f891310ba423c8b38e3d1c6212e4a4d86bf1aa62c14b76930f025e14747208e3729da549c3e087e50f620f6c1f2853281d7011c17d84c7006e5544240945d10be244cb6d885d212247dc430887b10ca22fc4b5809908821e14b2a947931be38c43cb86650cd219bc05396e71e7a142c29696eb01d63ab20e8c4c708ca323468887852f865bb46908f3d1a3212e435f84e328561e64a93845f08b6005400c93ab03a20d2cc2d40eb85f600dc04c8199019203bc075805723a50ac6017900885375e540c9427f8c5e0674c1d413b8d5a0bfc04c84c700c647dc191992710d621c4b89960d10be466c09d88bf09e20294c6f879b06ba5cfc400875f166d035e01d8d9901ae3e1496e803b04fd09c696e8c7481af00ec6cc8f8508ca035c01d829b04e10a7e1a2829383de0ac2138cf85005e00ec26384411a6e36f46d6809b00c647dc43590910c62) (q (ReplayFast.packedGroup 6 0x4254a8f85ed07f20a74a00906b01560aba05bc0df090600ec26380b70a6a00e41538262816f01fc05b848301be1d8c3e58039007600bc12984c72016320c679925d220a1f7c845981f12320c64800876512ea189c96f87db3236127429d95ca816f00ec0179405190501fe09183c1035a406403f80df090e00bc129923b016e265c39f407f80fe037a0d6c0df02460f041d3819f035a121c263958b1e7a018c0e886212b7a5aec4888f39122906b624384c701be562c04c8c27336a097c0d68383085a265c23581ca87830f0401d8cec8783048c12480b301be40f406f8c27035a424484a8319090600e401784c7220a3ee413dc0ab200d06b624180df11e22444b6785c12d8d048e09190190246383c0d6827b090e131c06f958b1e7a25f401743a79306037a13dc249024706b406f84831096048c82881ad0906037c45893ad005d08fe11f87690485048e24181ad01be212c1c180df090606b4425827b0246401a13dc03b1905048e06f84c7090606b4276825f05f200ec0cb8cb50316048c47790012b7a120c06f8099005e094c26384411226244447996cf0bae1d942de850d119e646c16441ad9fd6037c2638483007206b413d80ed0707037c017825318520e9a13dc27b09d90a9e05585fe84f7037c01d88531e7a5df4241802f098e33b401c8197192e32ac0ab804f218e4cd2131c06d191d03b602e80df0072120c04c802f04a6131c22084ef2116607cadd89112a461d9421b864f11fa03b421d969e84bf59dc2e091a2849300ec67d40c783323a3201dc02f018e20d401d40c78076092401783f7018d092601d80df098e3cf474694c902774b747fd4137a092111482a403b810e031c01d84653339031e0638fb8825f0f8c93140eb8316056c0708fe9300a3baa063c0c701be021c17f9949005e20d47f540e1892614b48f684a9236609ec09840c781be097c06392dd0989031e7dc80df010e0bfc052885d212203aca8f81c50276131c42f891309e2187c12f802f049204bc96e8ffb010e131c06f82ff014a217c48984f10c3e00d442e9091212a0c6409d806311fa1b2c04c8441026e5f8c13180c7054e3c72063d0912a3e071484a831900c6037c26384410706031c4bb87e909660382063c0350132031c78a4383806a026478f80c78d8a031a131d00120121384b0f85390d8a16fc237412f9d7a04bcbf196ed1d7e2214759424980c6187c2638f3d0c5e657c0dd92dd005e414c824888520a904be96e8eac81d7097c04384c701be0bfc052885f122613c442e908f10ca25ac0758481005e0114097824904c6084496e80df006a021c26384f10c3e0bfc01788f91c6204dc3c097e3270238dc71f83dd1c81098e04384c709e2187c06f82ff04c612dc2d390e303523012131c087014e037c01a82ff098e38c409b87812fc638dc71f932f1c81092617f80a510be244c27880eb0902011479e862f03765bac96e826305fe029442f89132dd618bc01a861f10c221ec42e908f10ca22fc4b590551c624124787806523a65214124850b0fd246cc82986650a5d098e82a8e312092655c0fd85ad04c6414a097c12f1e7a4b743178eac84bf3fac04380df098e120c01c81ad81563ee2064c4c709060322075c2ff1c010326365803900da02ac6114087a00e00bc043831105a20074022824b220a5704198832f244e628c96383ad019e202a043c01d005e032494d824b0616165cbf580870781032600e81ad0dfa00bc064848102b60114125910524de0c2c39d98a3080e664cb2e40c981923ee400e81ad005e4974488909123ee1cec71040c981be00e400e81ad0dfa00bc02284c72aa2607c17c866504964414937873b28d60a2a00ec1ad005e03ac12f80c90706119401786fd01120b4402280df096206640c98f3d0b4e4ebc00e92b709ce1e22064c02f04be03ac06493ed1d31097e017994701d6097c28a8feb01be066479e81930b4e12f4263848330ae50b4489451581d606b474c86fd01be120c3b187cb0e6e037c01c8483098e5544c0f851385f21994a66425f81d6037c289803501be028442f891310ba42440d684ed097a00bc0228fc523ee4974710848104be3cf419b96eb2056407c39e85a1039a138c28d9441096903ae07584c501bd12c601780df0076127c25880350eae0282258ce99184e127a075c02f328e06b406f85151e7a13b428980350142217c489901909625bb40758e208a2b037c28991c510be244cc2a98432031144e74c84edb2f2037a0d6c513035a13b48324513883206b2276c02f328e10640649028893f02245f584831c4106b60d6849f200d12a6296815b0205127eca3802e893706647484363833a3ffa0e8c19f032e4004ca58e84835b3fac0e883630936120c06f8763007200bc2639009035a3cf4ca4997921160be424f41ad841e037c017803b09523a340d68ff132f106b635c84bd0f2606b2254c0df033265e224fc50b031612a424f81531db512a628584bd03261914acc449f9dd2371a1b1c49f204e127c1b1802f2052406425484b181be00bc3ab960a89530ebc74c449f86c607467dc80df007200bc12981d088d766842eb436388d63cf424f83632052037c01784831c7e414c9fa873b1d79127e24d802f093e3ba4710449f81be00bc241944b1c624fd41d78dce88d7037c24d846b20a630a4814449b8ace) (ReplayFast.packedGroup 6 0x2c0b682230bba37a426e806b1bba596442e885f1212244c21687bf1c6d10b626486292f16628424085392625088e0058d3682db10dc005c1910e4a1104111838d0322062421685dd330200e426684dd1fe221e4a3d885d0016423cc008f1502da162c3c4444183221c941c68191031235946da85dd1ab23fc48de844084470644392822308ca13341c681910bba3e14cc0803725ba407c77e8941031e002ca3d446f806e327c0504223832201dc111446583220e3426e87bf08ca0e340c885dd03123b2c7ad8f4904621664a6991811cbd11960c8818925ba357a0c8c38d2a1e11940c881891bd211bc718962b0907217c48996eb1c6d11be0c88d3688d701acca74465832210de21b8e20888b1334c1d4191871a543c7fd8191085a13341c6862f088a067401c983a88b3010c06c444589ba12446da978f08832444b75443bab0e56c442e84812f1d06461c6950f0322406421bc38d00d6124498984b92ad615749c24191885a0e3426e806b031218bc21d8491262614e421b819d128a3e3c25c956b29b60a342ab81c3040a064476c4437886e35b221dc42d0c5e133421d819d006e60ea21dc42d0c5e0e3426e806b031212449898d99086f12e4ab594db051a155cc1881c3040a06445c881cf1aad10b60c48f3c8833073c44c43c18c6618a481f425f8a22097ca2f4249833663120c4d3eb0311084e99589370bbd06261e082490312177425e806b0426543c24885c50ca64c4c2a7854907a234dc14e81f51c8238dc31384c930750f0612481890bba12f426e821300ee0f0420c950f0ca636342168f85067a2bd442f8913201640042668096885b462c77e88ff0b3259e220cc0550f110fae2c6964486733e3c5dc8e688313363412482130312385c03583eb067212442e293130a9e15241e88ffb2a1e3e1419e8af510ba106478f8197081510660b58fb888173c7c8de905e87d701ac19c84910b8a4c4c2a7854907a240647c28fc502d640aa19cc4dd00d61ae4395816109224c1404a931303820b542a79165067210943918411047106266c6824907d6062470b41e3867a37c20c4c03900d61334a8784910b8a4c14989854f0a920f440c481e307ee4154114904883c73e140f185112c6a40020f1cebf02d639fa0c4c06b09224c4c2a7853909ba0584a8786b90e564d5c9b782d522ca0ce421281e303ce1c8c12082f90fb2102c30f8af5031221742c589090c0240021fbc33d1f010fae6c6824909ba01ac109950f0922171498293130a9e15241e88e0f03ea0f748c590190146217c4898c552dda18b481243d1881e1ca432491eb07a2495a1e0c24900d60f021eec72b060e666c8db878c878366c4248801926ae4c4c16a854f0672504214bc72b066a0c1c1bd4259867a3dfa124c297005e09641098da320223e14017864500720cf47158249208a315431383a78e4a40e2124c6b90e521f2c02a8248852f00bc12c82131b4640447c2802f1c5640cc7e7802f02d64114a2e885f1226009432487290d724fd4ade8ea3207213840a496d70fd236bc8f588410f1e5112109d2dd071a123c0358953052e0e3425c956b091e01ac98997d90cf219fc26e840f0d721574c3682d9074a0e841e6855700c60834af88212871b00bc7fa4383ac6a3a8a1b5cfcd2c6a39e219ec2fb1f710c560178da2855f123c9c29323081e428214bc04727ae0a5a155c047092614746a942978e5612e435c8335060e4aac9c78be506f619841288297103e1c7a0f1c33d084a0dea0acc0d102b2011411d97f303c61c02153c6b909c20dac25a41ed832e375a0a4c1ed02910a760c98dc685371edc89b426389820c3413181a7015d098e260838c84bf605c2e74231839e08c2124c4bd0de22bec2f142458c8a12f40d982250a521254974845926710896322953d2892055c29487cb32d507460f283bc824703440d2943c81ef069c07b40ed8e522c5206fd3bb01bb1d442d9874b0d190366068802881932074adf407d8f6e0fac3e84063a9de12d202ec0290a0e036201dd82906f100be2638249090e03b4017806308ca017401d91c7096e037c124807d05560952017c123019203740178e1312fa52cc7ff40c98832037202ec249090e037402e95c30192497420c900880bb0744112824900ba037c24393f91e7a018c14d8982844b0374017822504c63cf2112c3150491037606f824901ba01f20e8c0df098a097a03ec07d200d067e0d981d080fb08940918063005e067c8038063005e1a0c06f8249005a0174243802f00c6014c04c84c7088242744c184ef2aa20acc489891505f20a2c42c824500f9067e75693ed1d75048e1248487098e03b426380df0492121c091958b1e7a00bc0cf897d1c2d098e4be8dce84bf0e9c124419f81be037412440edab8603b2091c19f005e048c031419f81be0924016848700c600bc263909d13065544159819f05f264c475d4249807633c2112c0630d2a00ba0e8d2fb26324a1497c41cb996a065c67641ad85fe3ee2091c695200d03761558fb880fb037403e40ed89de032606f8f03090e00bc12984c7241d01fe35e901280c73fac031807f0192089409140c981be01fccc880c8816f25f479e407f80c601fc2da80ec80c7092405b80df016640f40318483024618c47dc412381be00e4241802f04a6131cc2a908b303e24443b2909111fa))) (q (ReplayFast.packedGroup 6 0x77ebdc876c81bf12247f5400b805e002c7fa40278ab211fa005c6b9004e002c26094193016169426080de8337066c109400b80163e120c6d0391e12063475141699d5a04cc7a9400b80160e3203ec05932c5002e005807d19e102c6038970b0abe11fa03ec02709821ae4058807d109e037e186932681bb07cc3f88616815b012426080ac80fb009cbc980b1004e1304a0c84dd01ba1ca403e80df061a610206ec0b1004e1304a0c80df115d02c601380b10982137435c8063276502c601384c1283202c400581df1fd616b40b480dc832301240d591c881bb122401880dd330a064206ec4890062037415e8207ae0e385a0efcbd7004d0646b838e3081bb38240c88fdc8163009c05884dd0d721cac2608313283261fc3db86f50ee61f4415381df086e03720efc4c130fe1bd43b993908163130405841a1a80e5062013c0271f0905c62d285a303bd03be5838b150dc61b0a013c027001633c201dd2a3164d009e6c68027007612f4005802f01de1204cde91c71d4614943928b3d207219fc33c92a3100638ac02c908d147e096c78440ef804e00ec0178171099200c419580ef1f9d05c6013803b005e0e9a013c03b004e09840d085dd02e212042448b27040e086c8468b4b10d6217ca2e8fc5238e39fa10dc5a30b4a077c77e42078b4616940ef8e2082e3086c2ee8b27067a168c2d284c900623c0c0b891a110ba081c31390911c822d2c78f4261807612f4c8641718cca53b40b882bd1f89086e19e909a8343068401d41dfa9da1b0a0d0c7252001009e392802682e3503ca09411d899a0164016811d0c4212249fa92e12d762444161970680773e1401d8ffa81db10c4c27407b899a10ea01dc00b19e200ec31084c91b1a141c01b838d09ba002c35c807b01da0b6c0d081df00b20e7410d848104c2045425c8ee700c64da40b8845a84c33f1415e816b161e1924815421b8c42132401b833d2341077e70482bd28ba2c3c42f89132fc6192472041a1806e122497091a1122a0bec9cc8e0881db335c21b8fea80f700ec31084c90bde36342838037071a002c03d82db01da1224c648f491e6a4da415e848708ca2c3a076c0372342562c17d8f3480f700dc26e86b90e56335c79e84c92b0e067419095b110ba2bcc240978f0f6638846ee84b900c61bc201dcd8d0a0e0e34005803b03be18b4317861f006e0b6c10d82610a2a133402c80ed03420af4a2e82fb10ca217443088bf212221641b09315072e01ea0d0c42d1f8903b60d080ed20bd0986225848927ea098419e94d484c3308c71b8dcf1c820af42a590f50b3e37740e284c684373d9c79a8f5b1e5609820efc507001600ec6c6838d052e0b6c37e81df0436145421681a11fba2c3c0b5864920bd077e107844b09120f4424484cd1776077a1e8cc231c6e0af431f8b0e852f141c005803b1b1a0e3416d829704360f442168f5a87a33634283803b052e06746c68037071a111428a421b9c42407c7e2816b057a086c815429789124fd42768f351bd20beca6a421b8c7a2c3a01dc5071b1a0e3401d861f0c5e18b414b8cd70e56086c19a84dd0d725504390869f0d3a10b482f848d0fd61f8c1e8957f2756160210dc72b09ba1ae480f821b20550a5e3958f5b182a3d9a0efc037099a0164b538d8f1226244448a885f21222164bd480b5214a59c408783f9056e077a01dc335071a3634283800b0a321204207872b060e00ec14b4519806e0cd4458872b09ba002c35c87210d3e14648d082f93055146626685159c4210b471b4507a3ae0e321e8c5490a9e0f42276c4890311131e0cb859309d1032e25c80630b62032a258c0711a0112a629c8600890f192c58744658c9260c40e18ad284371fa4315854b04361c743e393830d3a42ba111c223032110de26e8436888334dcbd58d64886f12e435c872b0f1a0c1cccd941f00c641fa216d171091a005484443e1899a42444848bb52d110f760179032873700bc68342eda23a5e32111c1d90c4255ca0c8c489087e00c402c809b0c4256f4ab98913122a12140ed81dd11e62164b6984532ce2143415f82b704ae227a0c4cbbd2c5502f65c680bc82db1204ade400ba896002a074c85f12265bb4800402789ba163c1ee400b9c2e05b41c686b90016130497b858b2c4e062407485dd0e4a08140138f853302400401f806b044612049898539032224fc2bf4223af166194489866511e6081c22888c10872142c248839a804f06241c680e900161c94020962700d63d6c111861f0c4e3d9c24887292f9a081c3e59257004e0242111c0410bba3b2c3928f5b044624449f14223b32a46f2074c22301d23fec6a28ef081d3088c00584c10fc20bb482496eb0446002c26087e1071a0bb482486290d724bdc020962709ba244448d90911212227407442ed801613043f0900104460e34005816d09ba0bb4bc284812f1e24ccc4d8ba31d190bb6488891b113a088c31789092122002c260838d0d724bdc020962709ba03a2111c4cd02da0e3435c800b09824bdc03581891ea6543c2488f5b2626188429c822304620f82111c6210b160104b768913126a66542ef85c90b86397a0b6c2ed00160e340c4816d1fd5064626681cf0c52180a074c4cd0b16073cb44860506321f64aa0872901d105b635c84c125ee05b4020848f23d21ac20b6d4ef2fb1002e1c681890322) (q (ReplayFast.packedGroup 6 0x1ae4365941901ca3ee48058add15aa10741ab84212e8a2b4a047c00b049a0324340808b0dc2068437186b9011e002c12680c90d02022c37081a101a503963d7984c81a7032404586e10dc61ae4a0c80d3003e15ca069c4470015023e01185732831022e00580c90d021a0c332821b049a137435c80d3086e022c2009063011e070c0e0913f02ee08ac11a940702f245f4413910507ca489c1a196f3002a03948f58b5901e6154430a40f3838608d426e840120c6062c87680f3090215242c340f386560b0c46d40e58aa604a2047c00b01a610dc35c84dd0436022c0bb808f01e605e2047c00b01161ae426e840101920a5c005821b0d7213740458437009e05dc913408b80160934064868109ba086c04580d30382501c41384370286023c41f87e301ea09dc07240f595c2495a072c00b107e1f8ca1296f28117034c04580fd01e603d4005838909ba1ae40648681049a09cca43915d081a121c2398475037e0f7c120408b801613740648175086e086c005804f01921a0426e86b902860f3c072800b009e093426e86b901a2121c882922701160f541e988431076041438c856b2f3105e600b98c081a714ec064800b01a611945744177979e0f3404541758dd666aa0a1cfb905365d145a18b1f06ae2c52072d07f220a489c38e883b080e050c1ea908081a7013c340824d280e0f44068879d267a17e4a02824b2846206cb7980d32d790326064806b0016011416f82a1043605e407283af02ea07040c2826d005205dc9374185801614dc064417580d605d41c887470d7214dc136939304da01ac0ba915130822c8c3ea91910ab227a42018184875f002c035804504ea124404841878ffe2bba0bcc0c900d6002c15080e502ea45442974175808a0b4c1e4808c81cb14d4064c00b088a0a8406486e5283203940bc81c081cb032410d8187179e0a8422286e528320b7c373800b09ba1edc89b95ef075e145486f900b01ca1b3456e8aeb100e2bba072c2a105be086c0c390df088a032437384dd0dca1edc89b900b179e506400595ef075e145435c879301ca05d411c926b21d6158c3644175b062192c5cc8adc81cb05f493740c9830e1ae426e821b00160a845e7808b078e111416f851521be151c0e181c102ea434c18591052bde032407285338a662d0a072c21b030e2f3c22286b909ba002c150808b0a8e0b7c0e083c724de0f943e8875527160f4c28a825316e62b3c59680e516b5032626e80c90e3250722a3c2a10a770a0c574453396e6201c5bb44458a66086c16f81870a2a437c222800a8a2b46c43648565081d0f3e937800a8537402c12dcb7516e620345a1418784360b7c26e800b0a8e061c14d825b079e6454882425b80160a8416f818704b6151c222d1910ab1096e59185690afa4a849894187830e002c10d82df0a7616020c3c21b05420b7c2a6818704b6090421b800b24be151c26e851484b7002c15081750381061e00584dd05be151c14d821b00160a8416f854d048608e412d8b23088a6104a0d85670d9a061c92985588acf2b745698ae715da2bac56a880d0da1111610d82a105be151c2a686e9088a1b340f481e728324a3c2acc3712015096e005821b05420b7c2a3854d048608e4126828925421ba422286cd03ce506412d94070ad615dc3bf444585f2187c005993d0889153621c983103862b744608f3c8a8f14cc16f800b061647f4144425b89ba141c34f931304b615841ec42df8a9a0b7c150872902c2151a2a6c2df0e52086c26e86b90a9a0f4c5e7808a8a9b002c150854d0b1e15622a6c00b05420b7c35c824d0a9a07042b387c7301e501c14486ef25ed159e394852e8a9b002c15082df0a9a1f1c8d685808a9b0a8439482df0a8e192442192050a9a15a43644547b0621df216fc2a10016156416f804500d6151c04642df8ab2137435c87290542086c00585670afe0b7c2cd81c10c92164216fc81f085e36bc16f459b8ace1924121457f8ace1564150800b0afe19242c782a10382002c2c8c175048115fe2b385590542002c2bf82430b1f454c2c0c30b051115fe3248567854260c40e1872915d1157e6718f35026639fa2acc7290a65153641f88430fd649420bcc17924dd151e1699151051d0a6e37386e505360a222a0d787005114ee4f4926e8a6f0114a0b4535801601141474533801614be18586f28a43137420698bc8a335e1c9894119a056122469240e581ca046228ac5070e2244121b8cb4906e22d1c5a2442195b62bac576842115b9141e23f855f21ad111606f84f31226217c0528d8c875f1374387860f08fd0d365a987ff16ad07e60fc834c8543002c1d7800b088a0e2410d850705be0a8488245078016013ca0b43d181a20f42276d01f0c4e40aa263c3af0015121e20683e322f9009e03880272e1505d60ba926e851f092c185828e88cb3634224cef1032e3fea045c14301160b7a223c04f088d1036208840d0e451116005804f086e5a2a045d081011510ee3ba9118886f0c2c00543d1a80e060a06fc0df19e10e9e6288c4d100e30da195c32b06b2409480e8e9f099211221cbcdbf1a4a335c815432b9b7236746d98c770066606a161c2c30c4e188480e83591b650b0e1618dab06b2405a161c62d1d7236e4a2f9024854f18a46604297a53e09ca130c6290c423cea12dd82d290e4c4a10dcaf70015) (ReplayFast.packedGroup 6 0x66ac25284bd30fa3ffc9ff96f11d2104566068dbc81cb12248d140bf8076002c05f8fe28077098c800803b058a189c2648c0d1b1900ee005821d0ffa00ec08a81dd0fb61324313820f046a09dc69580e5064613c40178919122235bc4ba8909052109de264862709e2244c42f82771be6078c57a42778992189c27889111212424448c89751226217c01787db097a1ff400580e5064642b492692df00020be435586f52316096433283df0902603211ac1dd0fb6189c25e87fd1eda35a46f78039046a31520eec4c90c4e3e2414486271fc6046c6de4115822a40020edce2f0c5a303208ecfdf1f5636dc826816b1c71045631384c9043a0a1408a8fb9181a34da08ac28504ee00fc10e87fd007604743ed84c90c4e0b141918115005e13c44898919122224d447988bf12ea42444848b9325be54448568655093a07740ed80610c021a6c4af8961125a362c017916d07e211543d9866511ae1bcc17c973e858b08747dc4297867a3152142c7fd007637c410e87fd007609dc08e87db0992189c107800b01ca0a1419184f1123224444ba9091121254448569455000235ac0e28627050a0c8c3ed8c5507ee0a5c5bb93c3077a3b4214bc02f0992189cb788e6b052312441ef42859ee235a42c69645005e39949828f6e81cb2d945bb87f90a3e5d6c45a83e905ae2d0c5948aff162a03941dc841f064a076c347411d8992189c005811d050a0a267068c0d1a710a16142800b051236f401f8627022a00bc9828fd2851300fc3138289022a36c41118c7485133f6c1118ce6850b002c14482851b210a2626486271a7238d4b788dd2850b00fc31381151fb60fac741411d8992189c6bb8fa51bfe0474b788cd9005e39d49828f9c84ef002cb74821d04361ff401d84f11226217c7be918b31fa361a137c645058908d617c8b092fcd0876005900120121f6c5bb87fd0a3e1fcc8ab975b0e8e096c8c9837c807700ec2609465034e10b20c0c3a7050a20444048c5880770874005803b049649bc18591050f4e101ccc9834f07560e8c11a94cd0846060413b8816846b49bc3d3826f229208d2137d26f0f4e0c2c8a49151051108d6027834c843b087425e842d03520c44a66864527f908ae0bc908a843b0a4401d821d24de1e9c8a495c1072d0876188800b0076455c93791050f4e08740f0913722920a2210ed26f0f4e1f443b58532843718b4313901681cb2c545a18355165103262f182350bd500ee87080e50076437400597f9220900ee00580e50a3e032418886f30d022d6401d8195805e411201dc3110de61a0c0ca82d126ae120401d41958456125410e40e5861603920a1d105024f0cb4cc940e580161bcc340868301ca4f0cc1340e588c61bcc340821b00161bcc340879107420e8c13740c981920c2c379867b16fa050c00580e521be109409340e58016050c0ca90dd2ff203947dc4195828610ac21294870de619ec5be800b032a147c1bc95fb0a0e111c8054195a2622d643a486810de60b3c188819521ba437c35192a1052d050e1858142832b0ea41678195232612443a490732e190ea6022839184f2061a1bbc7f90fe60e843a38790859f1284c8941438de6050c37986810cf62df40058377059e464c09383a9201630ec88b837a86ef002c379867b06ee57ecbad868116fa0e44231cc3b20150e463c883cb244e005414bc47f0aca435a13ec29724dd09be1a79104832b01140c3412784de0b3c839930b04fa049c7fe4193832a0e440c98ea0888f2d945b9880516ed1116bbe8c96886f1224312442d861621ba211c4bd09ad04fe10c813e86c70d8c7a042df89c60b7a045c017011504a63fe8128884301cc9ce441589b62bc2070c15b01c1044e4b98112881b12cc2b94401afca608a058c4df0161073625e81cc8553124c15441e186ce07821efc4d517910f4e04d8bee876b10b49e943878eb20e1a09fc3b5027d03c602280f087a3002cc4f43cf801650a20a0c3b502810f3604d890e878f5bec7a4436d891e0db21d7d0311e0a46f4714420d903608321c8c195032e064c728437f84c240021b5c64502c2404c2c443578e921d343e8434da4de47c41474343806627da01dc02f00750cae6c48eed032e3fca16fc1f126850b0e6c48ff31fce4fd474342a18c4240e20cacd9f1a8e06546aa429b9afa0dac7e5429793d2489a139c7ab0ea6140c27f858484db00947f3408b8a0a022a126d77b1d45002e005838c8457120494d99bc843b0d345aa421b96b25d141bf408b824e155201dcda311624042005c00b00760c2c005808b0d7212f412684dd253a1be201dc00b0d02022c126803a83432dbc989418780d6124488a41858252077a0a6c06b081e05340494179806600f401c8c5e82ef13749234175967e108cc2e881116f504a63198f610c4e3d4207ec56b08f103d63108db881e718b407940e581ca2c7a079c6271fa9039658a83531651034e3d186290829023ea43951b0759022e00590e109ba002c045804501ca034c04740e580d65f042b4821c81a7002c064c0453361023e047800b01160324c1881c301a6581c1298ad912fe2baa069c06b00160114981408f898e022e00580c90d02086c126808b0e521b8c37086df011e06840e086cd01a6231c86f8fb92016118c5768aeb0e26061a069c08f0d9a032404586df0dc21b8c394821b0016))))) (q (q (q (ReplayFast.packedGroup 6 0xf0e3109032827f05841e18c1d170609e413a8c4b185e1d9c09f42a7a0a60c74718419fa002067c1538dbf005e36244e789d1099212342318c630c525bac5b289131222190c4848c6d0b1a0fc4b1d972518ea1aac62e84dd039e0f82231c46308eb190c5b286291ac9118e24684c9078213c4488909112123594bd58dad335e34da1e0c62909450a9e0cf802f2002132415384631e7a34341e08473805a2fc2231d001033e0a9c17f84c908c6332431497c317e2345c01594dc88c71324016845597e218a47b342a785fe00bc26482a71e7a18a4be18bf116ca00b43218d02854f0bfc58f8317091a0bfc26492ad08aa0a9c278891310be029423188531981118e17f84c92f8632f2153c621054d115624692ad099200b41308bf0888f0b6c58a419f833e402a21cd5cd0ca24b120cfd001033e10de18b967f163d067e21b84392f2a4ab4240819f099200bc277891310be368c17f8f032ea6029221cc6490872014c0ab852d266a00bc819802f0c425bb41958aa5154e244c12380d710be1b3c0528d88887300bc819802f09921884b76891310be10e463596f1193510e60aa8da2886f014ca6e864916ca10ae3108ffa884b01ac28084fd0c1200a220fcb650ade575c250956a883b1d2cc94427389be01c4ae6970b2c6e155c2ae865904e60f121fbc4bb2ad65f6486a932307ee659a20dd3fb08fd0ff6ab584a1008e123c2309323163e623c1fbc279055d0fc635689d1297506160c28b6487d71fac8f3408b8046022a1efc17f00510f3626f80710d8a25341e687bd0a424a3a1e6d1df129a0d2494092650fc6502494143b9a8da12b4a8e91f88753124c26e86c50b8a05dc8fc8f7523cd05be362944502dd0bae24690792d725c2c32c936480b70bac172805b09690e9e035855d2f0e1e1cc36439b891a2d421becfa11e0d0de65cf86c286ef634c7ad434d805a488a19ec32303fd09ce3db855710721ea413984b48677219442f8497093225ac48996572ab90a6617f86ad064613644b2831d215a460c8fb95112e7e1c2414c96e300be0ff49de433789ba01543de42d7aa2221cc1e642cf89724e5a164c2ab29da0d2a058c2930fb6189c05841418d0660ba058c7fd001602c48ab8b768163002c5b2802f016212e43fe814116ee147c12d414186ee44c42bd856d0aee0b242b08c311716311c62297451892304403c8140859315b42bb845a8527002c804428580660a12148c039066d0a16244980c84bf0674b1590c104bd02c6058900084ef06bc25e80ae839314e4348847c81cb665c3f987ab096902c6058803b1e7a0d4420e87fd08722d0a058cfb9039254b401d80b104ee03940e48f3d052252cc2648627059236220e4c0e504ee12f401d87fd00160724b1383132b262c2414282cf0c4e1f6c62882931906371c2448133188a15e45c542cf8c4e1f6c18995932c4e13246f08cbd1cb200cc24495730182422c11880e3035e2fb2142c3132b26589c25e84c90c4e0a14278891121223864bd58cf2850b37b47318285198d072613b80b10076002c6c88d65060e12f43fe800b16120a4c69640e584ee02c401d87fd00163fbc3ed82cf1af63cbc0728439118230f49e188b5180662640e48ee0859f002c01d80b11fde0b3ca59952d0992189c1648d92859f002c01d80b104ee3fbc3ed84bd0ffa361cb1383132b262c2479e8e0f19d23a140e7813318122e2c5f185d2852302cc25e800b0676483421b4285891210fc04d80592ae6363c1188485035e56cc796427780761ff432580e58c4e2d92058c03b04ee0a140588fb901661324313800b01120394a598f3d09e20b141488cea859313c4162c4df00e21f6c2648627059d039626480e505920a468d2843681cb00e4663848901ca144cc0640b1850a1324313800b01623f243ed802f09e23efc488807109be0b12058c4c90c4e00ec0058fef0fb652cc278891112123f9c03884df01620a44b3242cf92220b16058966512120a4618c8691258a593c23f428584ee12f4264862700761ff400582850fb60a44278891310be2bd417c8b0916ed0a4e264862709e224444849091005e1f6c3fe995f039e5c540308c092d1218143038be32e9e0c9c2ca8543187a24bc20d88d6852300ec13b82850992189c01d8f3709e2244c488885f212224248e28e0f2f563ebc6748eeb05136014742428580163fbc01c84c90c4e002c7b284f1307624440c790910936386477a97ab300a33ca13bc62700761ff4005864b04ee1f6c628851f22ae0ddc61942778992189c01d800b04ee0a2401c84c90c4e0a12144cf4b1f92406c044819d19fe00b4c1d427780761324313800b04ee00e4142c363307509de2648f4b1c4a406cb7681cf033a467a0f7c19d15e601ec3d98b7c807700ec80041dd832e60ea05fc3192bb902c626f80710c4e13543ed8919122259944ba89090d224b7c23f849d095100ee05880bf00761ff400582770ff24f0cccb91572eb607740f792c5073613540198489301a1994167924484ef608405f40b180761ff400580b10ff25d6c0f792c5046b00bc7f340b1817e00ec31387db18a200bcb6d8fe72cca1a4405841dd8ff25d6c149411581123f1205fc0bf0076002c0ee800b04c61324313811483bb3fbc31384c903ba08d41318d76846b43846c8421d890223e20eec039005e60ec7c48ff909be) (q (ReplayFast.packedGroup 6 0xbc02694dd1f9d0e2ec6b98c505f265c21bec02f1edd048e091943d004608321b0c55f06c10dbe0368fc48007067431484c92f8660ec12386cf00050d8673f8f35083238221a3c02f1af90b9e18092a685c73f5c2c686212c8a39fa16bc0051f710b4e0178fce84eb190c33a426b917e25d48488298829b63440a64007808a09ac0c34005800a001a138c59903b20b5a108cb4b1db9047e09580d78c521062002c005200d0336314811e800b001406b84bf168203320f3cc87299637d20d0cb4b1dbd05e60368e1682e748bc82140d7a00201b4002817301ae05e40d081e71a750686800817301ae05e4002847518ee359c02c995e82f3132417f803917e202143148cc281af01b40b9802f01ae40040bc81a11ace36a469d8629039e047c57f8dc12d7e43141be41a1899200e422a417980da05cc002900102f206840f3cd290c52190c5b241a1899200e45f886291bd105e60b98005200211d417f803918aa18a479e417382e6400403681791a6e132417f8085191905e60b9806d000a035c80081791c8201b469b803905fe028c26480ab090221740178099087e079c1718045042238ac2cc806b2caa068471f417984e237c20b9c2d304ea4004264800505ce05cc638848909de24448488b4b1ab105ce0d492c915d205e46388d4d091205cc071822a85cf132417f808519e10b4e13a9001000a0b4c8058d431b1a00bc26480390156120417182e703b24c5c74642e7808a3c24035818705660c7486285191e390b8e32381b304d651fa169c275000a402c0f3c045005e0b4c17f8d8903ce061a169c1a9008a02e458f42a782c2079c098427581ae3e14138d67f0ce210f461041e78596191c0d485a72dfa63448f581e722c509ae12581b3300a5124a9e852904ea565c969419fa69655bcb6d411f86de5b6a002c005200d02e60b08649281a08ec1218429258e4d54135811f31a10016002800781ae3faa002d001000a01b40668007033e38c42648f532dd6073c4889091334a02e4b989052833f001c066806d200200140cf84c91c6234440f5c033050a1224c6e9706833f00bcb238ff2800f001c00280cd200201b470b843f2dda24442c689250d565bb4488909124560c64472805919e1001e800800500da001c1c684911e7a385cb7689110b1a13241e9816faf1e13748044007ac8e18845b2802f0c924112002c00501ae001c11a412d805e364a003d001000a0c542648039005e0f0c5f84005800e0014066c0d706f9001e0038dad019a011400390010c425bb44888b65139e0fc4aeb84dd1b79001e00280cd2002132406b82ff00722fc4aa886210c52120400382ff087a3e84610400780da3d4c0038045030e0acc1534007808a01ac26e931320aa061c2a782d302de6342002c0d71b32033480080d70986001480c84c90c4230347be400580d6001c80e8005133638740228491030e0acc169831d2036137436283eb02ed00162648f4507165bac5f88913000a00d4444812d1d2a119c77c400785fe026426486210b1a5bb45f88007000633d4355899b1fde1374707960d06321c8c86291ff0f7a05fc83f40cd81ae03341be80d71b32400406b80cd0992067c3109018833f30345f8802d199d0336800819f00da07ac6d696ed12224244066844118e1033631080cd16c907ae26482ff007202145f886211a21067e06b9001033e07ac6ce8d951a5e31a4310805916ca657c3248d5e83d74064264862117e200b4674419f81ae366480084c901ae130c0cf81eb071611cc67b41eb85fe132431097c317e200b465f419fa032026426486210b1a2fc4003802d19ea0f3467f418d805e4102070c6210c523d5206bd007005e03847fa40038006001c06b4167805e0632070c0e1009a5374070900121de062c24696b90a1663147fd405d80e2137c02684bb11a25c0c86a95dd22760b9c0f582e300ba12d2075c3a3069d03860758315033e011ca6e80e101d636b2070c0eb01c2067c80085b5270a011c1e0841e81d703840cf900109920bfc01780eb02ce3cf431496eb2f8630345f889131f2e001401a8889025a39aca688ed482cf067c02394dd20020384075816704e2217ca2e8f8084e3244cb758f5282cf0bfc26486212f86303479240eb805e0bfc070819f200213240b38f3d0c525bacbe18bf11226001401a885f111204b4052844b25ba03ac750416785fe067c035848f29124c8c1fe8b1f04f2157413897d8827f00bc96e8d9e81c340040cf813f01c20c5209fc13f01c2059cb3f80cd062e30720b3c047030e058496e813f091e0384264861f0c42059c6d98463074210bc5ef878f0a9216244218841278e171421d413f81c204fa138c4a108f104feb0e8047030e0b2c1698487027e0be412583b90752402a09fc047099213c448c88bf030e0b4c15992dd2c3a01dc225835b027e36cc1a38323075209c209fc047099213c448c88bf030e0acc1ad831906c21254285813f31891256ab591b3094e3342243c047030e0b4c16592dd2c3a13243108db308c60be412583a90771118eb0e844b068e026c96e8047030e0acc1d48db10d5a27f4191800f06b6551c45e85f311a50f860178e8681c300bc17f84c9014e4f5c1f08c0d09e22fc44898911000200d442f9091014a062c0708df51cd64fbc29697ed1da9038601780e11d0d0f869eb92dd005e) (ReplayFast.packedGroup 6 0x3fea074c62d01e9010e0748043062a3534288950f050663146da40f385fe01bc05140e981d203cc005815282d738fc0b58dce82a7050c1c640f3808603cc0178e2b2a1e054c0cbc4c9200103ce02184cd01e6543c0a9c039098a053cc1d40f3807200bc079826d244503a602180e90016054a0b5c4cb2de2188471b4153807200bc0a98e2b1c7e543c1db8e3682a70e34a878f85099a30340a7c621200103a60a7838d15ea543c07441498e660072091c02f2071047618b843d1639010e02199b1071903ce80382ff1b1102e600e80950e66058402081b1015202e4079801d012a19240b080410d8a06c493b8149281a07cca22943d26aa433c1e840f38c9206c493b940d0246090a04ac73900161cda037c86504d6217201dd44f02c20074248899b2bba5734b85846b012a57dcafe85490a9e1cdc3c787490c9211c200ec03b25ba00ec037815309725f6433c867f27b258741fb811d003a002ca8795f1016202940798d811faa5bc473e411d80764b7401d806f02a612e4bec86790cfe002c00e93d92c3a0fdc023950f030e57c405880a5023a0acc6da816b0646076c6fc416ba19239bcb9c8f9e807701bc0a9801d2a1e00ea0a9c2d302d6029c0a9416b80de054cca3816b00de002c00e815325ba00bc131819682d701bc0a9994700de00740a9826325ba00bc8198da302d63e120a9c06f0016007401d8153289e00bc71584bd0ffa056413281e90859099601792bd1b120c8c266802f04b2583427895e503ea028c432885d117e25d4848835d2e7e42b420b880900c2017c15041e98c7607a476b83e304c9054e037800b003a00ec1318153008a513c13e4153805e0074037803b289e002c0a981979a6237d47148e2d0c5a0f320a9c02f003a01bc01d800b02a636240178ff3099a00bc31696f102d639aa0a9c04302a643d418a802f0552024c7cb8f8b0072065a049c2fb2f0212040494197899a00bc316816b3076065c76a42a99f3a05ac81b427d8ffa4414937824b061618fc09394fb050e09f48988180827f18b4313904a80df401c171813f24e60b8c96e8fb905c604fc00e806f0f6a00bc05380470ffa0ff46c58ff3099a0bfc0c383830566000401a972f1d120c6412dc52d092901be00e82e30ffa00bc0b0806f0552464cc368ff480df04fc00e82e30ffa1f4c62b83b90ffa1f4c03b844b005e05845c484931886096c6298047184a0e44037425b884e3cca037c02f24f201bc819413f803a0b8c09f92bd0ffa1f4c87783f7092666cc83c9745068e463c12d4347892641e43fe99b32e8a05842c38347187618441204347a1de08cc86a9363092666cc295851d2c22633c83683ff1f6d04fe17192dd05c64f5c09f837d027e0d1c17180a7003a04fc1808037005e38140a28fca876300bc6b7413f803a0b8c053849325ba0ec409f8d2b1ae21334b3f806e827f0ec417192dd0926029c00e82fd027e543c20c806f1b59106626684c91a6904fe00e83b105c6124c053813f005e01bc2668d3087630b8c96e8493014e007417f83b127ae00bc7cb8df5099a01ba1d8d2dd006e313c5f992bf005e4b7481942e3a00e0ec495e801d2c8e00bc3fe87d305c63fca1fec7b51c250ec67dc83b1200d0fc6313905a87d700d45f843cd899630321d8c3b11b320ec401783cd1fce383c4cd8436879b00bc1d88fed003a1ff47f3950f0442315401a93051d090ec61d883b9835a36321d8cd8d2c92385c01c801d244631543138025075f543c80043839fe6384ca87822118a90b8ec818b74855700bc708409386465174864885d05664244049805721590a6ea878fce851b1334a3d4225aa1e36a200ec01d03c300bca878ff4832b11e4b88854083271ab4c45401d85ae098c00e4159805e3fe2052c4cd1155007616b801d2016011c2498d530a1612e49c680a725ba002c0ac84e7014a00bc1468d9f053634c46a38da11b4e355419191ee814b002c27380470926354c285834b0cfe19e425c938d05564b74017828d0ea651040c987c10dee0be4052885d075e0e0c81c41598926058432480471aa60d2c33f86790556029cc36806b2fd211f4b86854f0ab612b43a987c1108620e40f091eb278652aa00ed00b1b1a0b5c00e849102c21924005819505c612f43e58225296e5ff40ac86650772142c28d852728821bdc17c85f11f8639dc70194591dc10b8e7e2930505c63f720cac2d7003a12440b086490016083c03b81950b6a12f43e58225296e5ff40ac86650772142c28d852728821bdc17c85f125aa0294432885d10be22fc8488913079a5b6c1f583b11df618d419190ad2a22074c4a4835d2e7e01841f788a087d7029442e908f1d32133ca1d8efc879b38948118e9d28b23c021dcc7cb097a12442f185890956168c3c5970d0cb21f220cac649003a0b5c0ca83b9203d0f0ece28fe8877340643108b64832b002c9828195200200e41dbc4cb050610acc1d42a18e1a1c2c451865512ba1a6a0cad05d20a65dec75e415989225774b8590cd30a5050e0228143030d00760ca801d05ad021e6d68d59110e353200ec235010e1f2ca9e81591b461b2c00e41598c92002c4718025076d021e0ac8da30d96021a0acc00b11c61b2c04390330752056415096f11d0d0ea6819803920721884195983a82b303440d280430c9205840ac940d2879048e21481228743))) (q (ReplayFast.packedGroup 6 0x5bb42da830303aa402c076815709890776310839d18aa60ecb78830103164b920edcd8d1c2e0e3437e848d03ae401ca4d83070972132c37e85b5098a4c6c42e885f2122244c9868b0506325044cc6801f00321a2c12897111aa6117c23e838f0f4e0f945be872f0815075e24684db22e2152c31f9723002a01d486586a308be1d3425292eb0c2607cc3fa92172afe47ca0eac91912ea244c8cd89350d5a188c1f392df0a16199418c924a81d312e41da40dba0be5ce47594063a882018a001cfeb01d2076c0ee81d503ae036c7b2979b0006417206dc1d51eca5e6c0f480db20c107a6c22958883bb05640edc0e909620e320b6c6210992217442f8909122605b421c41d78226074a0ead52d1b7902ee199865d003e02ea0e9c02f12e6410a0c3c4c90c425fda0a6c4bb0f6e425c87e96a881d33fac0c380e9201102c680580b1200103a607a8af701d205340178ff5005a1374246840f1f0a0c040e9872d086219240ea41d3828a402a074c00b029a4d340e98dbb005e03a46d1872d0862192426e848d081e075692b87170f1a1a743f587e310324eac93d40e981d213342da8db51b7e1ed412384f1031624448488b4b1ab2478414141d3829a4d34017817f1b45061e7f5814d269a38fc0178d371c5600b40bf8e370992061631081851b9e01440ab852d266a07746ee41858c421324b78417f891a103c26e863f0a965c8c06e869d2afe1014a8240db8972036a0afcf0920725be4822414da69a385c6c68f3d005a0526266827e826b1cb46df4121ae4601d486540f78d8e390207ac00b200d036e83283b520b903266f5800b1bd902f626f80710a9e152c05e40b98b5a203a053d011307e407a049c58d3299023626080f728c1022e57b8f8480cf5f3c8ce9510808302543258184803b00740538006807b00bc6cf401d803a3ee201dc4db0f31007600392dd0926011c00e838d2c8e061ca87803b0016651c1a593691aa60b241b686e30a1600f46c59001318a062c366946d0046508a01ec161200200f4b1a8e8c807b3e047ff80931c2500ee0038047071a061cb238493003a0254399840f043e13742a791f923d61c4401e80f504b600ea01ec4dd23f2124c20792dd2c8e011c0c3864902c20c5c16c878f0b120974295885124d900ee8e890c507c65e1a012c04531a20232003cfb9007a513c003803b133600bc8078065008a092c014808b053e47540af8025003a02549d787330c8e0b2cc68926f2386019c83f8134807b009400e803b008a00f400e8025007602540208235000f009405c803b00ca001c022821d275e0b2c00e899b00ca057c03684bd289e002c47180950c8e1f2ca9e8161257a00bc6a391c32d02461c120850b0956032205cc025003a00ec02280db017200f206dc00701b60092003c03b000e266ca27806d0016238c01c80250d7e0c2c1e7821d182d029626480a4800f00ec0228025003a00f401d8025024200bc00e80951c56191c2488006827b0bfc8034121803a00e40058121090200ec0128095071a191c0034121899a09ea003c4dd218a01ac989970d02421c4493180f507c6001a07ac045029900f612580950e66191c01e40b9803a0254020c647218a0104003d0c5000e5e1c10f404189220a9a01ec4bd0d7e0c2c88287cb079e51b4196834f0d0219ec91383a32546171ca1b403b807a00ec14f806523aa513c012801d071a577426f8341012a1e2470a86470f96169421787fb24cd00ee00e8025257a00ec0208235012a1ccc3fe86470f9612f4c0197fd1b32388495e85b504de099c05c8f848083009402092bd1b19036e95e83148083009401e8041300600ec00e80951f0a09bc25e86470f965ff43fe80390b6a385c05cd45d10ba423c8488865117e0bec1078c5500860c8cbe490ad2a220d74b9f82b500be071420983ef22c6062cbd691bd1de1010e75e8f1d28764172020c03d0076009400e84bd005e02543fe86470f965ff412c802f0b6a083c021953d0081010e01c8df526a6488a020c039014621748488865117e00bc71590431e123a8c62a951106465f24a2c81d303ae5cfc15a97ac807b052401dc01d004a002c1c68095257a0c5c32384dd0d8a087c24885c50a9e103cb8691eb0e1e1c441788019030e0b641ea836b0f8620f2012c03b0082549400e802500ca475439940258076591c11a83dd00760104a92803b017249e41f0803d0a220094845403b8086007406d95dd01ea002c01d40f58e661c44248970a81b708d4021806d001600ec1ee804300da002c01d80f53172007404a8043289e01b400580db1a9a4f5447a89152b7a36d206dc64902c2513c107807701b64a1cbdb82e1301236f46da95bd122218842c687fd087e3564232809d0e6a13ac0ea86b30a1a143c4a18881130e04f43c18b81170a1bfc4108b8681eb010c036800b0076010c036800b01ea513c017824d207103d6a2788e3005e5edc1d44043808603d480c4143aa1e365a085c4cd2dda16341e9891081eb010c6c380431c1e010c0bf81db01ea08d40a1950f099a0ce4085811a83b705240bfc043005e05fc70d81db1b92582c42f950f12265bb470f41db805e4c1470d417f803a010c00584c301ea076c11a84dd0922087cb868711218a1ef48e8817f2f0d076e266902704ce2fc4310823502a7543c80f40f580864c1411a40438086) (q (ReplayFast.packedGroup 6 0x20c0394015802a33c2028c18f01f5005600a800300a208d425d83dd04aa5e22028c015000601447f54083835e555425f84db0a9618dcbde95e72a060a02039c4bf09b6152c2d08545046212d48cb84111ffa080c1d5951c80a30134a6e8ffa802b3fac0018073026a0054089805107ba12dc0738f910416059c79e40518226020c150800b091a5b74207807103f20cfc4c980512f36044c7a981050c524122082cf53067e4b140e28ead02d22262028c0510a5a052c068818508c204143bd868881070cfc9628083096e0a9a041d79b1ea641241908f0e802b3fac09a802f00e6000c0418137002a3cf4715802f001641040ba8163005e3c0c42e8af9207105d6266802f0b4218dc90a818b26364de442f81c5122618e40dd9044802b04dc25b80830016137424686c3310a4bd4a6e92ad21f6005400c90d70d3a4ca434494bf0eaa05d437e83350f7a44ac2d39415037241fc14e83e915da2bbc48289a483bf3d8cbd5905a82eb5fbc26e8f0310ba4244b8083190f7a44ac2d381b91fe241fcaf0827506e2102a09bc0831c62002c09b905102c70c040454137899a3c0c42e9091262a0714b80831910be244c7a997ab037604da041c1df01060aac041802f0016058c17c828b2f2a3c2c19a86c505e2612c0118019207639241224163899a3c0c42e9091262a5e5425b802f05e62cea041c6450016137424686c329ba103c95690fb002a435c989869d2652153ca5f83c50106179c0b19623046612cc738825d0e1e05d480541df87ba38c4005905104522bdc0ef4229891a075c016800b209208a482a84dd081e1cb4218864924ae1c5c3c692370f9e3dd43f1957f0be90a2e57b828a826b000c0398d99026a36b418a84b7067e4b14153d4dd00320cfc27d912b2d2e5052150c4b70417169c27d41858a5a10ca09ac3151b5a04d4c428d3700b206146da407d9a6e36d403e8d64826b13746d6800b29ba12343618645002a014c20790d721f61a7499494bf078a179c119957f2c464b3c38783710269080625b922c82fb137c194898b02fa1e220e6c4bd09be16840e6854504620d7c25a94410402082c3fa41418f961cbc0a042318c6e5c82039c0731fd5089e97e97f1244d01ce1c6897300e5048e2658cb281c312341bc40b58e5e54fa039c38d00060384c42807301d24142039c073310a38c2039d885016a014c24691712e4601d403981212a3a4bf4b8e9306816b01642668123044e3e945af885d10be424448980b5038a075c7ab94df03763c4c2ea9058844f075c11384811f0a1ab402c84cd005a2d7c180886510ba31544ba90910c3e222a113d25d044e1d747934123b10a36b2070c00301c20f7418a802f046238ac09180590542657c79e42a1896e52e4146d795005e3c245a5886b10be55e47c2428b86023dfa118c02f1c560c5401783dd00b2048c1188f3d147e658c24091c71d4509168468ea4846300bc8209795005e0914784908d1d45038600180e11ff608c424686c3255a010c71f86651bf649fa021c28b0086417424692ad051a3c0c42e90912f563d92021c28b091a4ab497a9795051a3c0c42e908f00850a361808f8885171b0c332848d255a1ab4aa983010516400402c995f1e490a2e24692ad25ea5e547689001211a399a13ec199307508c67fd8d2d1b6a07560ea8d910d861234bca8665255a1bb46ac9479233a2d2a0efc3011f0103b629294dd091a1b0c322850901d904a624684b908b650c437c40ed8cf219fc29284b92b6a53b2070c0e101da401c25c83070d7e3fec29292f529ba06e400c812883b708c4bc140ed81c2076c07681df25ea3c6c82d8ebb211a38f20efc02d1c66412c7798f1100b2076414640ed860e03b47fd82210e5e0ba2076c307005a0294c1d84f1122242447fd80ed053a0164472831928220064a6e41db9b7612e418386bf1b5a1494a6e864500324b4c20685e281db1afc25c8531036603b40118129a7264b4c62d40e184fa0a2c150861f0252038425b81db2d623d8c82d995d1c790386070904a825304a42d383bb0441076e29894e8825304a40ef936903b61cbc3be42a1805a0294c1d82a12d624bd479f42a1814a00b4c1d818b09723fec2d385252aaa1b0c2f5867f0cf2502a14fc3c11b550a2e6dd83070d7e36b4a6e95550d86006417a83e529d909f6bca8ffa84730b1411740fd834a055c9a283bd047608e4255864913d24f0408180150aae03f2020c73305ae1ff4020427ba3b61d442d995fb0f5e0bda137c5d9169509b626686212dda09b4488400380063ee20f9c30d03e509b68488909214a180418c966a84d7014c88286830616092c5b6828a84cf079405d4107a122041a001c00319e1075e0bf81d6820f073c083809284cb188468c42638c42346a0a0c6bf2c2d041ebfa968881db014430d93250282041a001cfeb000603b44b9838c84b745e40c3424d89725b02031c4b90cfe018a076d34d01d90486246812122e1091ecc0937e8487132c7b19567122a2164b9a8eba843b3d8ccbd8f1a83e7013435f938f0976136ca1587990b5242cc20641e984fe3782076c0ed1b1a00b426581dd84fe3cf20edd83126d23cfa0eac059030b657c6b240ed871a132c37e81db1b1a00b407681d7030a4002076c02d09961bf402c848d03ae4004b7681dd1222424405a81c5005a132c310983b0316) (ReplayFast.packedGroup 6 0x16dc2de90f329e2379a0b3c0330912112c0b39567122623cc41184528373122421f820924221ab46fc8dd5297600240b44185830a38fa0c4c43f25c20624489418582ba06140c7cdcf10fa37a20c2c185031b0c4c260815d00922e8c5e0818b099600cc244843f1bd218bcab3891311e6114c3328ddd031324d42c9953711210616061844b030a1994411830f310638f4024802f091210fc1048e2b1bba563c06881f703fa268a0c2c4cb0509059e6f592111bbd057698080c3899600cc24486a11b9d004e04380110006122402c815d0026030c0b38f5f04de56f47658913122a23cc42c93d502d2398a0b3c059091208dccbd978532c63c64489891517523ada061c059000612240618167046e658c7598ba3048d059e02c84cd00661224257891312222454479909110b24c5447294732ce20c9c192810f077e0bb2061c0c300b212240b3997b2f0a658c78b8913122a23cc42c8169046e3ad20b4c0492f49059e06184cd1eba088c0f581668027000c008808702ba12240b4801302ea06147b282371d7906162448ba31eca65ec78e417589123da411b997b26fe3b04ca88f208027000c008808702ba05a4009817521c212247b182371d7505d6870816d891205b2009c0030022021c0ae81691f0a00bc2448013048613040ba94f91e7905d672f8ea332f61afcbde8e54802700bc01984891f061144229850b0cca05b426083131746004c317997b2d4e3c2409586bf081200ec37c9393226e5a620b6c21d1ec6563c0e2937e82d312240618f65046e353c9bf8ebd32a23c720b3c4cd013600cc244843f1f52606c84596252b4905760ae848902ce4384c9b8bc527aa3aea0b3cf85041e004e266801282bb122406181051f0a64dc5e28137a7aa3af2082c489178a42f2061c4cd013600cc244843f026e4972043c0871c610236a388516810f04140088003010e016424488d91ea5021e225808d0176021c0614105800600440ae80bb020a414471881eb005e40cc26d8313098212242258f530d7e203cbde8f0f32a653840e386331d5a597c82a812b08122474206416383d63e820aec44b020a023682890e10119044e0f58fa2820b02ec0438e31018707ac7c240bb899a132c71a40878912484485e8bc51c69004600184890022002c043865f11620cfc05d8113018604140ae958902da416a0aec489001622c432f8105067e3d740b68f3f10f104160178f3d20761324ac540c38022000c0058087005e197c82080030022021c05d8489001622c4089833f0cbe112c96281fb05de0d640c48af7078d02ee32f800b20a1021e00180110176021c6d6800b0209021e0058dbb005e368c6d6954d09ca0cfcc5f92c531c61a7c061854b03f6071401984891aca021c6ac8d5d0c5e05742c9961b0a16110c6df992324b2400a09ac7bb1aa902ee008800b000602ec6d681059b7600cc2448db530362bdc7d040bb8022000c6d6800b006612242258af70d8e59b422988f5122a648c1cb4011820a0044001813502c6059c0e984890996562c79e802f091225cc05d81691226217c43c8267065505a601795bd207102ee0f880ba82cf25cc0c64163805e25cc8194135820a00bc4b98da2816b0e8c1d286490f1e02d2082c003091222c4082410d82ae013c019848909de422c489850b10be4cd40f68878820b04146de401380b2026c0198489087e13bcc0683430182244c48882bf056e095c479909100264c54472810d016d04160018489116234dc00180111b5a041402c84cb0066122421f84ef301a422c1a180c11226244428785110a1a0efc848931511ca043c19280590136359414a88470025041669b820f00b2132c24484ef068603044898911077e23cc848931511ca0fe4087832505d902de4a5846c8023000c082813502c6197c0178da7002202da0b1c65f007a052e5808033091210fc0178da71a62497404d8137b01a422c489944d132e466cad5413592e6000c32f8dbd0006197c5808105091210fc92e891510b204d410484890066422c288980d0cca092c18194211ab2353402780d8826b1ab4244925d12224244489919b00666034333866d211610fc699809b00b20d0c0608997262a2394a2683bf0dae0fe408783250f2e1d12082c0030cbe1224082802f1b4e48446b741058006041432f84891b7a10fc90880111ae2356c104995b1aa10416001865f160236f40198489087e4844356925d1ae234acc06908b1226026c4cb919b11a616ec36b4015a5f6137425b86c504961ef42d285a325464cc499b4003802a000c67140fb89b653040da807281cf600c7e14003802a000c7e2406380c60652021c6cb05d5000e00a80430006475c16940e186160f3a001c0030086005416980e12bb9010e00a80430742000a021c0150006010c704802f1f9e5f5c02c800b1b0608040738481238e3f7473f995f211a3cd4bca8ee681cf00b42668f6b2aa1010e00a8e0901ce000c00a802f020a014c02194dd01f5010e25b802f0d961ccc16b87fd026a010c7e684e71fa61f6c0728b76826b014ca6e8d7c820b039c0018015005e04d47e781051fc23f7497a80ed1e6a18a41b04135802a360a082c059005e041409a8fcd32be0a3479e4135808604160178d7d03aa3602073c01501ce000a07dd3ed1fa1039e01798851f9d000e00a80031fad020e0d795b280e7)))) (q (q (ReplayFast.packedGroup 6 0x2c0e3810d1c6a02ec6d8800b06860af40e6c1eb1f4904360088489001607346de810d099a4fa40e8410d8012002c0088dbd21c200cc24484ef211624542888859021a59cc9f48e7483a3002c36580c9046e374a0e6c1cd0912002cc4881379c322eac09b41cd8022030a0e3c18500125b2c718800909961224019908b2d96061400885111a5a0c340dfc0ad1b9d06eeb658d36832f002c829418585261224004925d123222fc26582850cca0044aee831906b60af46c68bd51f09022e3d2807109be10342d9850329490046004802f001600440458197030a410a0cbc02f0016065c0c78e10832f00bc01984891ef63c0c716903718564fd41cf408b80220024017800b0116065c7fc82f906a2132c1428665034b1afc1e741978022002c0cb88e30109065e3ef808b801200440458159801605620c6c30b24de4414a0b828f049e101c60c408b805e0d4401984890896132c92e8f7b050a244c48a866510be216498d82f9013e0b0c12c832b009e508422b40118012002c008808b030a065c2448033244604340c2c3510066122400584cb24ba5b2c7bd828512260be433286db0f9a078c35f910104960cb41c2408b8022002400584df011606140e69001099206940c68f3c834b0bec17c84bd00661224005864509de422c489850b0db640d4acc84b3320a3e220c6c3210f12169c77a41858116004400581cd010a13240c2408b802200cc244925d1ef6244c17c86db0f96402c16292c0802300240058011011606340cbce19031f12242669687068624441a990c2831b12240199223021b002c71f408b86a200cc24484cb24ba5b2c7bd891310be4c6c2448e1303c657549fa810d1b8d0046038800900160044aee808b031a0d8c98d885f12260dfc0cb92e0831b00cc24484cb1ef6422c79e82fb0a164004130958b0642530c7c08eef1d1210cc3dc408b813e0024008913b038a577403884df005e122400585ef188235740df931b06b2266442f8765122649742a5847f15c61a2c9fd95fb09ea19343a6853f27264a0c493830b15b6250cb77879f09d23c72008c00b01160044804418580164172008c07109be027c244925d1226217c800931b058a062c805818528120044141418589124974489885f08924c6a045c07109be00cc244800b03e246342a5808b05be11fc2d5868b27260be47bd900882fb098c68940f99a22323468c8cb501f232820b3c02f02cd03e631080f882db06948d440b5860e10c4397864906f60cbc198957f016a4bb41204167a31a31aa0aec00919e1045e01c87cb09de2f9caa84105809206acb9980a9094a0dca071c4db06be130418686bf264d022e27180710a96106c9624087801601c4271854b08fe1a2c260835f061a5802041c4df0fce44ea03fc04f220a0a3c1c487b8801300247dc401183ca19240ab81d101a208f41728421049e47aa004c0112a5a0022009c72f0f964ccc32186f730fe178c32d807e801300440048013005e05f47fa40138006401c32f8d8c8023385c00880870012000c244805900260c4cac9808332c6022c7594083899a07ac18995932b06397c18984bf020a560c02c84cd013600cc244843f1d960304277908b1222121407191bd1e51004e00880870012000c041830500b21224cb195930026012cc58811729c23c5208bc0590912658c759401380b21224cb18033022e04ccb9a94e12d4e215c30f88f308a2142c4988f1700263b6208bc0590912658c75a80131cdd020e04383050012021c5908f3c802300440048087259a168425f8083005e045c3de80731c59045e27084db1c59020e96686fd00e60aaa008c0030012021c008800b259a16840398f3d0626564c25f83bb010604160d780ae8107020c045c1330181020e0178e511d5218ccca94011810e0c140018009010e00442d084bf2b2620dc01792cd097e12240398f3d208e3a9c00994e11f3a020c786401180220c1496680330912022c266885710d6244ca3993151b1e085479e408bab261bf401792cd0066122447984510a1601cc31b8f3d1d4a24c4a708f0a810f000c24488b11a6e021c001848900fa021c0048003011612f402c84190066122432284ef2116244428590912b3204146da40f7897a0502045c00301ee36f424483ed011504169f78d5881ef00446dd4087800612244588087001200bc6d198031b75030e0058dbc810f000c043865f1a6d021e04380030cbe030c57b8dbc8187000c043848907da3e12043c0030cbe34dc008c4cb091249744889091242201641a180c12b8e4c5408783bf064e0c944654009802254b404380c30012002c37e8003089603dc08295a3104504160198489303638da07bcaf700061224019844b0016208c22988f5122a648c07b4087818600240088003010e041400580330912112c5e2928d08a10416005930115ee0164244816d020a658c82d4105806612242258f5d078e606a043c003010e0022061c009000638c40059051010f04140454013899a122433890bd022e23c447a9091122a2dfa004c0870022000c00981851c7e0294004818d031e0c4c2608033091251840c581a7200218842c6981b2c3219940c48dc2801302940ae80c302ce401c0198489087e08248458dd70912497448d889d122a216448988f30a162444356843f035605a426995b30012352409584a52976) (q (ReplayFast.packedGroup 6 0x44004835102f1000600884cb004e006c0ae835100da00a4000802100be0c8c04684bf21b602640d7950d242602bc00b82f90fae56040e28be305ca019c45d85d315ae32ec10c8acc8043009c04684bf036a484c0ae80290d5a023404c80270c8a24c428580210036333204cc15d00be0004014801b087e32ac1389000811b017c00d8d1102ba0004014810b200100060ae805f005e00a400d8001090233ac042c9532e46015c34890ad29c60cf2000c15d000200a202fc01102ba0d44036801b191900a60088d210037009c2658011091200cc004925d06a2244c036908b2336142c0148085003612fc02f81af314e02bc3d9956080bf009c0048351002200a40368085003612fc5a0802700120d44008802900da021400d94cb0d5a122492e8911005e5b2c37e843f03ce375403987351bf1006ea6584890066132c845850b24ba245442c891311e60a1433296cb00be02346f28df7003663a46e6401b809606ac0b480d124c202a402b801a811b142c2888dc7009206ac0b480d124c202a402b801b1be1017e244925d09960a1433394cb0066422c3b2891510b21994b65843f00be37946fb8dd9013a513427b859d120e248c046805726a20c2412587a10379017e24496cb087e017a042c35100da5b2c71e407f8e662d82014c4890066132c845850b06a201b4b659007299600a40da84bf22e6162c2d3843f289a02749098dd4805301fcb658e31091200cc265908b24ba245442c891311e62444b6585111b8e1224024816901a243d402b8029049606e203fc4892d9610fc709805f8412375a000c323013600bc265843f24ba18c4a26970f123200040308975301a422c8c1866d0cce5b8427b9160804f009c633801102ba0d44036802f004e017c265843f013200e403f86ad01565b245f8848110ca21744ba96550b1601bc2658c8718fa18cc3148c911916105498f972280ff004469080278996004400496cb06a201b4013405f8022057403f805f18e216d410784cb0072021405882ff0d5a5b245f891dd10ca21744ba9091230608b4a88408580220d440368c8c80ff00440ae835100da017c042807f18e631b462e8167021631ba03fc0850022057402f80b90022132c1a8806d005e00e405e813d00fe3154432885d117e25d48488299002234248c6817c817b321c8c68c8f1912322c3108bf08173021401c801102ba0d4402f806d190604f41918af518aa219430f816d117e486a042c15d0022132c1a8806d00be0214638803901e602c60088d20810b31746478c89032631ea02fd6cb06a201b426580279a5a04f4042401983320a42008c02f0032004468340198016017c00c802721c2112c35f830d0322022e1f9827727764e4a00cc01100323442043c25b2b790066045815d002202c4043802702ba022c0589891017212041a8801100161afc186801f017a069ca3191cb00320bd45b383e32e8e435c23e84ab0a72060c0e280c5122242444849511030e322a062c0112dda346205ed891002203e205cc4cb002264bc27740b18106009a045c02709b602e401384c101c5007e186801e80eb1a2c9c9402780160044691801118ce05740138011011601d4043ccbd20020334641407580ea057401384df010e1204ae687890b4e02f2043c03909960044aa880bb010d022ec018074810f0bec6664075802231c42658027002200e4661827f1a21017e0088d22804f002c0088d23002231c4013815d23c6132c1a8811730060254058401f8d7e007c03a82f528d25e42013d1e30022132c0ae925d1226217c043891121220d4421f8027011631b462e8323215a5444000805f038a422c285815701fa31840ec889118de1acc35a84db0a9618fc84f86150b06185c5b08b250b562fea045d25d12224244489885f28ba21e40e58c83199a0344856824b009e015c0144087845601fc636851118bd01fe2228878804f01c426f925d122623cc44480110016021c937824b220a01fc02783db080e00a406c83410cca19ec06286a3028e175c01384d118da31840c593a8810f057492e891310be31c4a2e8ccc8023021c0088158810f043404384cb032e0a12043c011021a021c0ac84891e7a00bc1ee86b7046e3a1c26582850cca1304017830d2c2a2e8c0c581891dd9021e0868011010e022c0868011005e12240058e2d206e2eac9ea93e91d4d022e0048011021a021c01780330912132cb65908b1c521444c488dca810f00bc00588d11ff2132c1428665098215d2008c01101c2022c0438033091204dc0c280c908a6065e3328191897a1afc18683f3032209dc96941918d7e64fa064c48900161b2c47a8bab122a0324bc58e38830b0044bda8086826f600c04340e18106004205dd26f220a1e24203941480230044061808b8116002405d80868117022c00480110375022e0048087011602ee1a884cb050a199435f830d079d022e00484cb050a1994043835101161afc070408b8012132c1428665010e0d4404582f90349022e24484cb002235ac00482bd017e14f2043c0870176022c0cb800b05f2004424480c3015a04da045c011001200cc24484cb2d96422c24582f9037e34b2043c2930106021c0088dac810f122401984cb2116144474680bb021a132c142866505f2064426084df00161afc043880f01161be2086c0111b1902ee0c280110012) (ReplayFast.packedGroup 6 0x99400580a518e20004001804b981a3e12024c0e9007900ee6448c6d19a6661cbe48d14804300540008021007633f402694dd00760054689800119fa008402e8cc52f3612348f48d1b2d72328c285824880770084015800b009a00ea015c0150079008600a8d2109be01c401e802b0042476a015c03d09be476c0b8803d09be476c35f800b00e2000400183512f3612349b4970b2b9a153c2a482db00765c44015827b2bba53bc0658319049a4a243a496370aba0e541ec841300920be4000800306ba22f445f885f1232028c63696ed18dd0126094959b105e0d5a01ec00119d100ee24695cd0a924da425c807109be018c22f40238e660cdc04a4015802a401a00fc4df00b5005600a800100060d44005830d004602b400f804b004f092c8828127065a03aca1b401f803e000400183512f260c3435f808b079d007e18690d50002000c005801f1c4240a40139018803f0004001800b06a20c3400f84c10d7e136c01d97bd0a9601d423f40298c424762013c14f033d008e0418015804636ec01380230002000c1a8803d09ba1b14014984b2bd2169c00a8033012a015482d8f1b06423d8a014c029005a008c00080030092414471e905b0c4204f462a403d8002000c1a8802700461ccc0198053009e048ca6e83510079013e01398850093008c014802d004e414471e81d7099a09fc7b1403386a25bbc223402980e2475426f80270046000400183510e66012425b8029024600143fe80e5009e5f5c019404f87e23032024c0010006008c1a887330052048c01ec005027e13c4489885f027a3c0a019c3512dde0b6c7d48fb11f6500a6bcd80278046000481340238002000c1a8800b004602cc013826b1b1a002c7c2945d10ba42449a59008804f0004001800b00b240a406f86308047005c0118d370d7e137ca1581710002000c03886bf09be50ac01096ef01d2009c00584812e1636b46da936905066314aee850b0499009e000800306a201c435f84df2856008416d848d1615008e005800100060d44011826b2dde0b6c01381e301dd009e00580e926d205ac718402380e21afc26f942b00360086937824b00a60f7c2cb401b8002000c7c280bf2d5d005e0008fea80233c0cc22901e8013137425f86c50f7a092c184980b081900066788001002212240048017099a006c010802321b6009c1a184ef057a24448489315038a00a40ed9981099a07ac7944029835e169c581950c804f12fc1a8806d005e1684060883700e63cf40998ea6804700a41a8806d091201f4014803309122eac2298059099a00bcae38343018213bc18f8355123224444869091262a07140878dbd09c218e431b8545070e47d479e8da90fb2085440a40218012004400d80170002008c01084cd091213bc488909100662eac229816303bd008601984891756114c02c84cd06a201b401785ef0686030427782bd05720b0448c8911121a4244472931506320c7c0e2810f03460e1c01e80211e7a009cab4804f054a057a010c54b004201fa01ec4cd091213bc4889091262a071402c88e5063200bc01e80211f3500f60ba9056804700241a880110036005c014848900da01f4000800900220d4400b8029003636f422584c300b2133401784890bde571c1a180c109de0c6c18f82c11222424498a81c5021e068c0108f3d007a65ec09a40218a96167c04a8b608037002400b8bab2da6142c266801106a201b4017848900020084277891121224c54011801b009219144988b3a8093133424484ef1222424402c88e506320d0c15e80331756114cb69850b0c8a24c402f922f1f42012202fc4cd091213bc488909103d606847d54049a45e1b147d4980b0421006e0118009002e004401080c1099a1224277891121224c5408781c506860164472831f122a216409582c105720af40148bab2da600cc229809b06a201b421f80490cce191400d823b03520fd49018e26809300a46dd40238012005c0088001099a1224277891121224c5402c88e506320d0c16082b9057a0304107802900662eac22980490046017c9178fa080bf0304266848909de24448489315021e0164472844d2f1a044a011c4cd091213bc4889091262a016447280c100460732024cdad0047043c24480b68043002400b802917565b4c2858059099a00440178489000218fc01094f70046532cae380c109de0c64095891121224c540e285450476369c6b781a90d8a47fc83f917e80472eacb69850b29ee00a401780231b4900a626680330912063caa8402397565b4c28594f70a8a0714b19886b1b76217c0c78f02804318fc2f7820f0012005c5d596d30a1600cc244845300b21334008835100da00bc0008021299602acae38343018213bc18c831b063e0b04095891121224c540e2810f0732068c011802709c200a4024804fa45e3e5a024c10f016d00a6008802f0896130c6b7824104761b143de8b3923fd009e24484cd006602aca65802f1f3a40dc0f5814a8047133424484ef1222424498a81c5018204ac02c95c7063218fc2a5858323723e84011859f012a44c46164023a45636f2010c02f208218fc5d596d30a16112c2a5802120ca037436490512afe4a342c181b10092040408180cf07960eb2010cbab2da641446dd8511031e535200dc6450366440c29481571d5e013c080823b2572008c201820c802f))) (q (ReplayFast.packedGroup 6 0x6c00a8e3d000201ac24780231f0a00dc0a4402d800200cc00d8d6500220004019801b011200546dd8d370002123ccb7850b293636d4c1894ea80374f5c000401580221b2c020800100d6123c016801b002a008c7d24015805a004400d904d1eae005471a8629000200cc1738db080370004247806b0036008ea448021060600c200dc02d1ea600ec016801100463e7c314801a80470c048248629004500ee01680010066362a016c02d1eca0124000848f00d6522401e80210076000a024c03d1eca4cec001403d800200cc6de402d80020044035848f005a52241bf80010042008c01dc2f900630b4403580470496489c1519606805b000400886cb091e1b7401d802305f200b4018403b8c420dda019c48f20f2659cb5c403180d6515c1788331146100b624782512e221284c3d402b8d16515c86540238002635c3329385004301ac247935c80075d0c42f89130c5e13c424b84990005006eb6d891310be55e47c04015802a00040448fb8802f0044020401580220d4436580408023543c00040038002011cba1819d2ca500066788001005e005c80880010006006c00a803d02aa2174848802d05fe005c710805924463154b8083232c66120430f9029038a103c26e8021203e03fc276801127de406477e81a901aa113a010c0010006005401e815510ba424400d80171c4258cc0e29701064640a401682ff2446152c2a2859f2032313c08c401b804200540008003007a00b417f801706a21b2c00d901f09922fccaa882d709025c2c38895dc8037008426f8071002a0004001803d02aa217c4898865117e00b417f80172bba638c00d983f0e221c5438c90192aa213cc6278e450c3e40ac3d9921c804300040018015002e0d443658733205200f401680010006005417f801700423dea00dc4df2bba638c38c8230802f0e340008003002a1b2c0188017096e5f5c1a880230065005e0008003002e00c400a803d05fe00b40aa885d2122006c246802b081e00ec71881d718aa5c04b1990490c4e1b1418c81c503b241548ff8f0f07c655fc0bb83a519b500ee015803d002a0004001815510be244c01896ed02fe4002015c0150002000c01e8155002e00ac718806f20a500ae0008003002a1b2c1a8803d0e6600b40188c4f03ae0b5a00dc0150002000c01e815510be244c430885910ba424443288bf05fe0d4400b80310d963e14019802b0e6638c4b768048802f006c01d80170002000c1a880150d96123495686ed062e0b6cb778c0a803700ec0008003002a013417f802d02aa5544432885f093225ac48986d508f6199400d8053091a117a026c03b00e2005c00a8dad2f3612346da95cd2e16132431095bd0a721a4448c8911010e25d448481c508720c640ff92811b7900ee240803b255a006c01ec0171b1900ee8eb803b005a00040018351002a1b2c399979b05ae313c5f9904880771204b858691002e00546d6979b1b6a132431096ed123224444ba890908720c640ff83491b7900c6018805329ba005c00a8001000600ec01e804d1aca37a417f834c809b005c0008003002a013c489885f02aa36b40268d36807b00ec000800306a2005436595dd06921ccc1cd403b8062014c129800100060054365803b007a3cf47fd804d802e01340168d8c807b005c69b802d00790136266801704fe363201ec0170002000c00a8e311a6e37a417f80a3033a09fc317833a807712041a8807109be44ecaee95cd2e1660e41568125305a5c9c1a8803d162a30648d8803a807b01e456783d7079200ee5b9897f165900c600b800100060d4400a86cb05b65bbc7c282fd062e2c1a00bc38d002e0134a6e9273007600f400080032dde3e140188206809305fc71b403ba4e61204b5c90790ef200ec26e8049097600f400a86cb083a4d9432c86c12492435c23b858b00ae14e479e84dd1ff6385c13681d7200101269398048809f13bc8df84cd1c610126000800306a243bc01d84dd002a1b2c16d96ef0066053404a8b17091a083c26e86fd005e41e4b5c93650c9a1964589869712ba26a402486292f322c3a024c7fd0dfa1f7458c88250fd20ddc5874043add6407a01ec01700764a4c021801480770e340008feb32b2000401e803b009240640008003002a388402c83230216571c80f8481010900ee01e80150d96000400183510e66013425d848d08be048416b90090076000400190491c62189c0cf403b8076400201ec0150d9600040018351007a005a010c0710002000c0178351002a1b2cc1f80a700420b5a024c001205100f626f80710e66013425d979b091a117422f94db05ae5734b8596370a56155c13990cd2196065407292c507462344ba7818080775ae428590790cca0054310838a80570af4b9d84130062133402c9315175a3152010c4cb058a025a00ac38d004200546904021802a0084bc9803c8043002c01080150002000c1a8803d04d60054015803d30060004001800b007631d466c8d1d28ba217c489800b2dd603b4663403b802a0084015803b007a600c68c8001000603340768cc2807700f40059803014a00040018c7f19163174606862901da31f2015c03b002a01240158ced009a518c0c5848d2d72142cc628d18809300f426086bf2f7a07ca01dc00b00420054000800306a200ec135803c8077005401080490016000400183510076) (q (ReplayFast.packedGroup 6 0x59140158ea2809b00acc394029800613340268037001a00b4014983b0002000c017804f08d63f9a027c003078500a60148055202d00360018001000e133405980050e5e4d2415d81c50316467cb43848101020032026c02f000600047c68f8b2a1e11ac19c4047808e000c00080070c8a0584059804d1161011e0018001000e3abc0fa802f013e1334023804f3076062c96a92f11fcd013e0168220809b1204008404981ee0012023c005097a000c0008141000d00360008003000e1924218800d05764d24002962700160c1c05a957706f6469c1668331258e0eb49e3974b0382487c2b896f480874d5cb08802b80020b3416a8491000a002c35f830728220da4198808f22ca4efc2a7802b2b9d00469ab9611002100360018001000e0014005800c8023000c0008007000a0c1ca08836906ce08fc0d48422801b1cbca5b8431269235e4af540099e7a001400080030272001a002d0070012004400280012c920034021806b008e543c248948902b6373c24191c4808f0004021800900220014b24800d1f0a543c2419578808700bc00280012c92003471540118002002400280112c9200346f440118006000416e8006800b0024008800d009200041a8801d013e010c010950f086a00140234043809a000400180212a1e013c021804d0012004417f800d00060004a2e96312e863e340848e68809f002402680010042543c00191c50087217c4898042800b00040048011001a012402680212a1e0d4400186fd0e66001411c901e809b016c0084049805e00041a8801d0006386c6f1950f08d6387c0268dc90c520faa023c0031fdd00460018001002202241b7401180063884006c0090002133400682ff0022012401c8c6517e202ac432885d117e424402797c3036e18a402083af0c521204000802f12e201148199039008e4112027c00100770d4401d4049800200440228009001a0d4400e82ff00060084035950f092211aca44809102ca054415998d1063a013ccd68048809f3d1c72d8f4b28b251140978eca8093002400684cd00062fc401a8e84808f21fc31c40418646544410b835c80230024008800d05fe0d4404f800302390046000801108d60082008c00d099a002400181f517e2008400886290006054c00040118006003402c8000801b0024000838d00d60034008801d1e6a543c248846b1fba522408f8e7e8023000400682d1008a0e3418195c1218a489c24897372c0e04c2006c38d001a000400e80091f0a3cd4abc885f2a1e244cb758fdc801b0e340048053099a0b7401c8001005e01dc7d08f85060255e4432885d114e42444848f3d2e2a00448009443039e18a400680612d12229413483b3058e22a488496950c0e181427c85428067000c7be4031897e169c01840158e0e072430340098002014cb248e17008200f40298d8d002a400401996eb122242440e796890632002402480cd008e48bc82940499fae011ec6d80928013005480096eb122242440e79689063200bc0198fb9019a05cc0049008808300f40298d8d0002005401d40338002592470b801520023e842648f85007e603424080412dd62444019802f1f723fec7fa80cd02dd00ce7c28001002a0074b24900100825bac48988f32a42142c4888909233618a401784c91f4216d425f8bb131ae1b643d998a7040a00cc7158e3f1bba63b410f4033add6244c47995211f42466c36c87612daa127431498d71222242484884c9000610f40e78c072d12181404a83fb0ffa269200ac0012c92005402390d1097e3cf470b8033020a01247fd8ef1090265ea019cf3d0002434425f802f16c600cc8194047802a0004b248003087a3e848008047009e3cf474681051c2e08140e78afc809f3cf43148ffb0b1a066a00ad001002a000495e8fa11ff61634310804f08d23a32027c04f04250056088824b0029016e000800300b30d4400e8f3680ab000c10d86212039014e0018fea809f062cbdd404d800613242668e1e80934e1c18780f0808f3ef4000403d83c20002019c30f270e00bc00080f1090208dc7514031835e17a2016c0012a1e008600182348037000c096401580020b4402280032b820c0c113874d0cb64e4a001c01501ea00cc00180310002006c00e9385035a0082001c03d005e00b40198049000640ca019c015071a000426e91f90d3a00c4035848f2626011c02684bb20f25ae43428425071e0e4c019404d802a0e3426e803d0002006c00e8047009a16d4317846b2bae6054158404d802a1374000801b003a011c96e950f08d6575c14f81c330622b92024c02f00363f3a010d323013e01ac24792dd22ee008420081c304f22b52020c03b000100f6000801b0077007479e4033a3d20e9a018c01500020abc00dc01b01ea005200dc0010112385c0188015071a2bdc7c28037013e1bb401d84dd028a006c79e900b00f600ca00dc01b071900ee09d800080671b1c8004031a69a3632016d2dd0001005600092dd0029000e17f8002804700bc00096271b45005600a838c802f041c3bb40158046006c00a801680470b3c000401580020b3c011801b002a4142011c001059e008c00d80151ec5008e01680010112004405280231c2e0004cb7850b1272123c25c930f0cfe19e49ec819d2e5a532413f8d45233e00dc76c81c51cde501c06894770a45008e01680010112) (ReplayFast.packedGroup 6 0x380050016000c000800f205238fc0328089003a3d94017904309be00246de8039001a414cac3862f10ba218c48490bf2a1e124482e95cd2e221324c4d85391d7a628422c8f1c801b003c002800b001236f400080071c7e022400e8f65005e410c0019029001a2bd442f950f12265bac82e400d801e001400580091b7a001c71f800101123f8c017904309be0bec0068f84801f000426580130022006401c801b001e005ca8784912b9a5c2c2a7801f04fe412431480150095007e000803b0021005e0078013003200e4008802f00020d4400e84cb03ba40ca007c01b003e003c009801900720044017800106a200742658f3d002e40e4314873130763c240cc98051d45005e0098011005e00041a8801d1e7a001425e801b0032138c2d08d7506be12d400b86bb20261cf200fc0130022132c0008f85181a0084a8799ad1f0a008426580110026006401c82fb2aa2120400d95cd0a9e001400584df2e220004a87945d10ca22fc606861f097a0d4400e8f5b0f12189c2d385a5081a3d9c00f87cb05ee0c641a2928906ba1fec8f240218022004c2658c0d003600bc0008351003a001479e86290fbe40e200dc013003200e4008802f00020d4400e84cb000e37a4715846b2a1e373c1b28e36803300040088351003a004c265800700063884010950f092203fcae6970b181a153c00a8f848023004c26580050016000400d803900220194044801d1e6a00bc7e7950f0922137c7ee97110c521cc4773845904fa39fa008c01b0026001c001800100ee3824611848100220e0400c8007002600e426581e88033001c0008013013e000c24f80191c55004600880070002004c04f8003093e38aca878e370072132c6f486290e623774c02827d1b9d004600081610c8a004200dc0070006000408a8e2080330584021401580020114002800b220a43340c64013800a22b4000400f89be003605d8004801300149f58000800f00340038009000a0c2c0078001001201140598005001644141258127065a0a1c1a783ab00d20a8c012400f8002002402280b3000a002c0134007801e002400082d1000e133405980150072004c45880192e6e09fcc394019802a02cc00788b10902004c002800906220004b138007041e60c41489643005e083c00298730d6e3a8c822872f04bd004e00a800f000a002418880012c4e0b44003802f097a004c00c9737008e0a448224019802a02cc00788b10902001425e80090622004c0009627000e00bc00b806b2a1e5224095801900920a4200ccebf01ae417a00bcea30032411200ac00f000a0024188800105a2001c0178003002a008c00b822f20224064815950f2e6e1cbc80f8e99006a07ba00bc00f0012133400b8004802b001c0178005097a002418880130036003c00082d1099a000c278891312322444028885f12ea24248e280152e6e601477b4015800e00bc00d84cd000600047498e9f00d6543c24880151d2d005e9ca80168047000c0ce8fe8802f244c488885f212248e4050400f800204e400240079e7a00140018001000e002418882d1008a4d1c24093af2d0e015c96c89110fee0dd2004c009001b0a4c0024009801200a4004800f001a083c266801701a613c44888023020e3f5a011c00d1fba005e017802a801f0034004802f001e005c01c802d004600ac7ee8629052d00b6007801700720034004802f099a000401680cd075e3dfa016c02f00023dbca87846b1ee60d947324017801e0034004802f000a000c0168023002e3efc31480e6805b0024017800300023e2c7b6950f0065003e004800f0053033401e9000801f003c21f8005097a0034004802f099a00046c1802b05a601ac2488fdd0c52073cb75802912221f6c8488fe52d121f2c32187030062618c470402b85360002007c00d0012003c016802a801f000c6bd8003000a002c059802f1f7e03ec7e181cf0c520004248806b099a5baccaf89110052003c84887db2d123f9438187cb0c861cd40188ee0806703347c7402b819a4002011c11b28ba0bec432885d117e42440204017806e00340018fb518a9003600484cd000a002c0068017004600e413f9053001a00cc011c01700020014b1380c2802f0024006802b009a005c266803f04fe3fea00bc0090056000400296270046543c6da80171b590136015800d00121334026803904fe3e02026c02b00020014b138009099a35c41d8972d1222041ca878d72805700ac0068033801200e400280012c4e13341c68033307601260008047841e3fc4c0280c680670004a878005097a050448b402b800a12f40009627001200bc2668141005613c448c891112ea2424011806b300612446df8db5002b073c3ed80148047008c002402b800218cc112817a801b001400580031fde00242668003001a00cc01b827f1fd2001425e8037005e13340a0801b09e260ec489819910be000c000828908dd006e00180010c5218cc80a950f204900360048001000a589c001800d1b3a18cc00d806b099a543c2488d97039e1f6c1178029923224444ba8909002b542c00a400d800600040029627003613340248d952e5a2444083814280133cf400480470052003400081610006001c26680b3000a22c4240808126ae584416a804d0056487c5db92c6805700bc06d858d0c42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43209 : (runProg 6 (evenMask 217) (s43209,get4 s43209 0) p43209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h52 h56 h72 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6517 u30 30) u52 52) u94 94) u116 116)
  have u89 := (R (R (R (R Z6518 u30 30) u52 52) u94 94) u116 116)
  have u59 := (R (R (R (R Z6519 u30 30) u52 52) u94 94) u116 116)
  have u123 := (R (R (R (R Z6520 u30 30) u52 52) u94 94) u116 116)
  have u40 := (R (R (R (R (R Z7708 u30 30) u52 52) u94 94) u104 104) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s43209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,(R (R (R (R Z7723 u30 30) u52 52) u94 94) u116 116),(R u1 Z3 1)⟩,⟨Z770,Z4160,Z770,Z770⟩,⟨(R u91 Z1584 91),Z5262,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2403,(R (R Z7107 u30 30) u94 94),Z2403,Z2403⟩⟩,⟨⟨(R Z166 u8 8),Z3433,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z927,Z4580,Z927,Z927⟩,⟨Z1818,Z6736,Z1818,Z1818⟩,⟨Z2585,Z7235,Z2585,Z2585⟩⟩,⟨⟨Z507,Z3645,Z507,Z507⟩,⟨Z1114,(R (R Z4781 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u121 Z2100 121),Z6847,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2819,Z7360,Z2819,Z2819⟩⟩,⟨⟨(R Z665 u69 69),Z3841,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z5037,Z1307,Z1307⟩,⟨(R u108 Z2271 108),Z6977,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3052,(R (R Z7516 u30 30) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3295,Z7760,(R u65 Z27 65)⟩,⟨(R Z799 u8 8),Z4288,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1629 u30 30),(R Z5495 u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u40 Z2437 40),(R (R Z7133 u52 52) u116 116),(R u40 Z2437 40),(R u40 Z2437 40)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3483,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z4652,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),(R (R Z6760 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2641 u116 116) u123 123),Z7259,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R u91 Z554 91),Z3712,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1157,(R (R Z4816 u8 8) u72 72),Z1157,Z1157⟩,⟨Z2148,(R (R Z6878 u52 52) u116 116),Z2148,Z2148⟩,⟨Z2855,Z7395,Z2855,Z2855⟩⟩,⟨⟨(R Z694 u30 30),Z3880,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1379 91),Z5090,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z7004,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),(R (R Z7553 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3315,(R (R Z7791 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R Z828 u72 72),Z4428,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5776,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2471,(R (R Z7169 u52 52) u116 116),Z2471,Z2471⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3551,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1006,(R Z4712 u56 56),Z1006,Z1006⟩,⟨(R u101 Z1941 101),Z6787,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2738 101),Z7290,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z589 u44 44),Z3755,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u85 Z1186 85),(R (R Z4853 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6905,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2924 57),(R (R Z7442 u30 30) u94 94),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4012 u8 8) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1403 27),Z5132,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,Z7036,Z2342,Z2342⟩,⟨Z3186,Z7646,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,Z7846,(R u1 Z100 1)⟩,⟨Z898,Z4516,Z898,Z898⟩,⟨Z1762,Z6715,Z1762,Z1762⟩,⟨(R u121 Z2529 121),Z7199,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z471,Z3596,Z471,Z471⟩,⟨(R Z1041 u116 116),(R (R Z4759 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1998 101),Z6824,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2791,Z7333,Z2791,Z2791⟩⟩,⟨⟨(R u108 Z609 108),Z3792,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4879 u8 8) u56 56) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),Z6940,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2952 57),Z7482,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,⟨(R (R Z1473 u21 21) u25 25),Z5177,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2374,(R (R Z7071 u30 30) u94 94),Z2374,Z2374⟩,⟨(R Z3234 u59 59),(R (R Z7682 u52 52) u116 116),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3274,(R (R (R (R Z7728 u30 30) u52 52) u94 94) u116 116),(R u1 Z8 1)⟩,⟨Z774,Z4180,Z774,Z774⟩,⟨(R u91 Z1591 91),(R Z5309 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2414,(R (R Z7114 u52 52) u116 116),Z2414,Z2414⟩⟩,⟨⟨Z183,Z3443,Z183,Z183⟩,⟨Z931,Z4596,Z931,Z931⟩,⟨(R u40 Z1831 40),Z6742,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2589 u116 116),(R (R Z7242 u30 30) u94 94),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z511,Z3663,Z511,Z511⟩,⟨(R u85 Z1127 85),(R (R Z4787 u8 8) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2112,Z6853,Z2112,Z2112⟩,⟨(R Z2829 u56 56),(R (R Z7366 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3860,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1347,(R Z5052 u56 56),Z1347,Z1347⟩,⟨(R u108 Z2275 108),(R (R Z6983 u30 30) u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7520 u30 30) u94 94),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3301,(R (R Z7764 u52 52) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z804,Z4308,Z804,Z804⟩,⟨Z1642,Z5545,Z1642,Z1642⟩,⟨(R u40 Z2444 40),Z7139,(R u40 Z2444 40),(R u40 Z2444 40)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3508,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z977 91),(R Z4660 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z6767,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2646 u123 123),Z7264,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z560,Z3719,Z560,Z560⟩,⟨(R Z1169 u21 21),(R (R (R Z4822 u8 8) u56 56) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2156 108),Z6886,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2887,Z7406,Z2887,Z2887⟩⟩,⟨⟨Z701,Z3884,Z701,Z701⟩,⟨(R u91 Z1388 91),Z5099,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),Z7008,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),Z7558,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R (R Z7833 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u65 Z859 65),Z4444,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5834 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2480 108),Z7174,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u1 Z415 1),Z3569,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1016,Z4728,Z1016,Z1016⟩,⟨(R u40 (R u37 Z1960 37) 40),Z6792,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7301,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z593,Z3760,Z593,Z593⟩,⟨(R u85 Z1190 85),(R (R Z4858 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2198 108),Z6911,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2932 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,(R (R Z4024 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1423 91),Z5158,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2351 u38 38),Z7043,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3196,Z7650,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R (R Z7851 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z908,Z4532,Z908,Z908⟩,⟨Z1785,Z6721,Z1785,Z1785⟩,⟨Z2548,Z7205,Z2548,Z2548⟩⟩,⟨⟨Z480,Z3616,Z480,Z480⟩,⟨(R u85 Z1073 85),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u40 Z2016 40),(R (R Z6829 u30 30) u94 94),(R u40 Z2016 40),(R u40 Z2016 40)⟩,⟨Z2795,Z7341,Z2795,Z2795⟩⟩,⟨⟨Z618,Z3813,Z618,Z618⟩,⟨Z1234,(R (R Z4887 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u108 Z2259 108),Z6947,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2956 57),Z7486,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,⟨Z1553,(R Z5187 u56 56),Z1553,Z1553⟩,⟨Z2379,(R (R Z7078 u52 52) u116 116),Z2379,Z2379⟩,⟨Z3245,(R (R Z7691 u30 30) u94 94),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3283,(R (R Z7737 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z778,Z4228,Z778,Z778⟩,⟨(R u91 Z1598 91),(R Z5414 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2427,(R (R Z7119 u30 30) u94 94),Z2427,Z2427⟩⟩,⟨⟨(R Z190 u72 72),Z3456,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z935,Z4616,Z935,Z935⟩,⟨(R u108 Z1853 108),Z6747,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2594,(R (R Z7246 u30 30) u94 94),Z2594,Z2594⟩⟩,⟨⟨(R u27 Z522 27),Z3689,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1134,(R (R Z4793 u8 8) u72 72),Z1134,Z1134⟩,⟨Z2135,(R (R Z6870 u52 52) u116 116),Z2135,Z2135⟩,⟨Z2839,Z7385,Z2839,Z2839⟩⟩,⟨⟨Z675,Z3864,Z675,Z675⟩,⟨(R (R Z1356 u89 89) u94 94),Z5066,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u37 Z2284 37),(R (R Z6990 u30 30) u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7527 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3306,Z7782,(R u1 Z38 1)⟩,⟨Z813,Z4348,Z813,Z813⟩,⟨Z1652,(R Z5649 u56 56),Z1652,Z1652⟩,⟨Z2451,(R (R Z7159 u52 52) u116 116),Z2451,Z2451⟩⟩,⟨⟨(R Z298 u69 69),Z3538,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z985,Z4676,Z985,Z985⟩,⟨(R u101 Z1899 101),Z6773,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2708 37),Z7281,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z570,Z3739,Z570,Z570⟩,⟨(R u85 Z1176 85),(R (R Z4842 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2161,Z6892,Z2161,Z2161⟩,⟨(R (R Z2906 u104 104) u116 116),Z7428,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z708,(R (R Z3980 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1395 27),Z5106,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7025,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,(R (R Z7563 u52 52) u116 116),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R (R Z7837 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4464,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1734 u38 38),(R Z5849 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2493 57),Z7179,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u65 Z437 65),Z3575,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1027,(R (R Z4751 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1970 37),Z6797,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2771,(R (R Z7309 u30 30) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z600 108),Z3776,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1201,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1201,Z1201⟩,⟨Z2207,Z6918,Z2207,Z2207⟩,⟨(R u121 Z2942 121),Z7474,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z734,(R (R (R Z4035 u8 8) u56 56) u72 72),Z734,Z734⟩,⟨(R u91 Z1427 91),Z5163,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z7050,Z2358,Z2358⟩,⟨(R Z3207 u94 94),Z7657,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3388,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z914,Z4548,Z914,Z914⟩,⟨Z1799,(R (R Z6727 u52 52) u116 116),Z1799,Z1799⟩,⟨Z2560,(R (R Z7211 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨Z488,Z3632,Z488,Z488⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4768 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R (R (R Z6835 u30 30) u52 52) u94 94) u116 116),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2800,(R (R (R (R Z7349 u30 30) u52 52) u94 94) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z643,Z3820,Z643,Z643⟩,⟨Z1242,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1242,Z1242⟩,⟨(R u108 Z2263 108),Z6953,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2976 121),Z7506,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z759,Z4116,Z759,Z759⟩,⟨(R u27 Z1560 27),Z5191,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2385,(R (R Z7084 u30 30) u94 94),Z2385,Z2385⟩,⟨Z3257,(R (R Z7696 u30 30) u94 94),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3291,(R (R Z7755 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z789,Z4264,Z789,Z789⟩,⟨Z1623,Z5487,Z1623,Z1623⟩,⟨Z2432,(R (R Z7126 u30 30) u94 94),Z2432,Z2432⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3470,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z945 27),(R Z4636 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1880 37),Z6754,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7253 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z544 91),Z3694,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1148,(R (R Z4798 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z2143 u44 44),(R (R Z6874 u52 52) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2850,Z7390,Z2850,Z2850⟩⟩,⟨⟨Z682,Z3874,Z682,Z682⟩,⟨(R u27 Z1365 27),Z5072,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2291 37),(R (R Z6997 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),(R (R Z7535 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3311,(R (R Z7787 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R Z824 u72 72),Z4400,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1656 u94 94),(R Z5747 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2464,Z7165,Z2464,Z2464⟩⟩,⟨⟨(R Z324 u8 8),Z3543,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z995,Z4692,Z995,Z995⟩,⟨(R u101 Z1937 101),Z6777,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2729 101),Z7286,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z582,Z3749,Z582,Z582⟩,⟨Z1181,(R (R Z4848 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2170,Z6899,Z2170,Z2170⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7435 u30 30) u94 94),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z3996 u8 8) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1399 27),Z5112,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2332,Z7030,Z2332,Z2332⟩,⟨(R Z3181 u30 30),(R (R (R (R Z7639 u30 30) u52 52) u94 94) u116 116),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,Z7842,(R u1 Z89 1)⟩,⟨Z890,Z4484,Z890,Z890⟩,⟨Z1752,(R Z5870 u56 56),Z1752,Z1752⟩,⟨(R u121 Z2516 121),(R (R Z7191 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z455 u89 89),Z3589,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1037 u116 116),(R (R Z4755 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1974 37),Z6804,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7315,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z605,Z3786,Z605,Z605⟩,⟨(R Z1222 u8 8),(R (R Z4869 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2251 108),(R (R Z6928 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2948 57),Z7478,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,(R (R Z4048 u8 8) u72 72),Z739,Z739⟩,⟨Z1446,Z5172,Z1446,Z1446⟩,⟨Z2367,Z7062,Z2367,Z2367⟩,⟨Z3211,Z7675,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨Z922,Z4564,Z922,Z922⟩,⟨Z1813,Z6731,Z1813,Z1813⟩,⟨Z2573,Z7229,Z2573,Z2573⟩⟩,⟨⟨Z499,Z3639,Z499,Z499⟩,⟨Z1095,(R (R Z4776 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u57 Z2076 57),Z6843,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2804,Z7356,Z2804,Z2804⟩⟩,⟨⟨Z654,Z3833,Z654,Z654⟩,⟨(R Z1250 u72 72),(R (R Z4901 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2267 108),(R (R Z6971 u30 30) u94 94),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2980 121),Z7510,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z764,Z4140,Z764,Z764⟩,⟨(R u27 Z1570 27),Z5215,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2392,Z7090,Z2392,Z2392⟩,⟨(R Z3262 u123 123),(R (R Z7703 u30 30) u94 94),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3268,(R (R Z7724 u30 30) u94 94),(R u1 Z4 1)⟩,⟨Z771,Z4164,Z771,Z771⟩,⟨(R u91 Z1585 91),(R Z5264 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2404,Z7108,Z2404,Z2404⟩⟩,⟨⟨(R Z167 u8 8),Z3437,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z928,Z4584,Z928,Z928⟩,⟨(R u40 Z1819 40),(R (R Z6737 u30 30) u94 94),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2586,Z7236,Z2586,Z2586⟩⟩,⟨⟨Z508,Z3651,Z508,Z508⟩,⟨(R u85 Z1122 85),(R (R Z4782 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2102 121),Z6850,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2821,Z7361,Z2821,Z2821⟩⟩,⟨⟨(R Z666 u69 69),Z3854,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1329 u25 25) u30 30),(R Z5038 u56 56),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u108 Z2272 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7517 u30 30) u94 94),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3297,Z7761,(R u65 Z31 65)⟩,⟨(R Z801 u8 8),Z4292,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1631,(R Z5503 u56 56),Z1631,Z1631⟩,⟨Z2438,Z7134,Z2438,Z2438⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3486,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z4656,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),Z6761,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7261 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R u91 Z555 91),Z3713,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1158,(R (R Z4817 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2152,(R (R Z6879 u52 52) u116 116),Z2152,Z2152⟩,⟨Z2856,Z7397,Z2856,Z2856⟩⟩,⟨⟨(R Z695 u30 30),Z3881,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1380 91),Z5093,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R (R Z7005 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),Z7554,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3316,(R (R Z7792 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R Z829 u72 72),Z4432,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5784 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2473 108),Z7170,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z352 u69 69),Z3563,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1011 u52 52),(R Z4716 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1957 u104 104),(R (R Z6789 u52 52) u116 116),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u101 Z2740 101),Z7292,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z590 u44 44),Z3756,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u85 Z1187 85),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6906 u30 30) u94 94),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2926 57),Z7444,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4016 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1404 27),Z5135,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,Z7037,Z2345,Z2345⟩,⟨Z3187,Z7647,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3376,Z7848,(R u1 Z101 1)⟩,⟨Z899,Z4520,Z899,Z899⟩,⟨Z1763,Z6716,Z1763,Z1763⟩,⟨Z2537,Z7200,Z2537,Z2537⟩⟩,⟨⟨Z472,Z3613,Z472,Z472⟩,⟨(R u85 Z1069 85),(R (R Z4760 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1999 101),(R (R Z6825 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2792,Z7337,Z2792,Z2792⟩⟩,⟨⟨(R u108 Z610 108),Z3805,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1228,(R (R Z4882 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u108 Z2256 108),Z6941,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2953 57),(R (R Z7483 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z751,Z4080,Z751,Z751⟩,⟨(R u85 Z1487 85),(R Z5179 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2376,Z7072,Z2376,Z2376⟩,⟨Z3239,(R (R Z7683 u52 52) u116 116),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3276,(R (R (R (R Z7729 u30 30) u52 52) u94 94) u116 116),(R u1 Z9 1)⟩,⟨Z775,Z4188,Z775,Z775⟩,⟨(R u91 Z1592 91),Z5317,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2417,Z7115,Z2417,Z2417⟩⟩,⟨⟨Z187,Z3445,Z187,Z187⟩,⟨Z932,Z4600,Z932,Z932⟩,⟨(R (R Z1842 u44 44) u52 52),Z6743,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2590 u116 116),(R (R Z7243 u30 30) u94 94),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z512,Z3666,Z512,Z512⟩,⟨(R u85 Z1128 85),(R (R Z4789 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2117,Z6854,Z2117,Z2117⟩,⟨(R Z2830 u56 56),Z7367,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z671,Z3861,Z671,Z671⟩,⟨Z1353,(R Z5053 u56 56),Z1353,Z1353⟩,⟨Z2276,(R (R Z6986 u30 30) u94 94),Z2276,Z2276⟩,⟨(R u108 Z3090 108),Z7522,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨Z35,Z3303,(R (R Z7765 u52 52) u116 116),Z35⟩,⟨Z806,Z4320,Z806,Z806⟩,⟨Z1649,Z5611,Z1649,Z1649⟩,⟨Z2445,(R (R Z7141 u52 52) u116 116),Z2445,Z2445⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3509,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u91 Z979 91),Z4664,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z6768 u30 30) u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,Z7278,Z2700,Z2700⟩⟩,⟨⟨Z565,Z3721,Z565,Z565⟩,⟨(R Z1170 u21 21),(R (R Z4828 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2157 108),Z6887,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2889,(R (R Z7407 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z702,Z3885,Z702,Z702⟩,⟨(R u91 Z1390 91),Z5100,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z7022,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),Z7559,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3322,Z7834,(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4448,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1712,(R Z5839 u56 56),Z1712,Z1712⟩,⟨(R Z2485 u104 104),Z7176,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3570,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨(R u40 (R u37 Z1961 37) 40),Z6794,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2753,(R (R Z7303 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u108 Z595 108),Z3762,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1193,(R (R Z4860 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u108 Z2201 108),Z6912,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2933 121),Z7451,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z729,(R (R Z4028 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1424 91),Z5159,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2353 u38 38),Z7044,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3198,Z7654,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z910,Z4536,Z910,Z910⟩,⟨Z1787,Z6722,Z1787,Z1787⟩,⟨Z2551,Z7206,Z2551,Z2551⟩⟩,⟨⟨Z481,Z3617,Z481,Z481⟩,⟨(R u85 Z1077 85),(R (R Z4765 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R Z6830 u30 30) u94 94),(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,⟨Z2796,(R (R Z7343 u30 30) u94 94),Z2796,Z2796⟩⟩,⟨⟨Z621,Z3816,Z621,Z621⟩,⟨Z1236,(R (R Z4888 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u108 Z2260 108),(R (R Z6948 u30 30) u94 94),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2973 121),(R (R Z7501 u30 30) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z755,Z4100,Z755,Z755⟩,⟨(R u27 Z1554 27),(R Z5188 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2380,Z7079,Z2380,Z2380⟩,⟨Z3246,(R (R (R (R Z7693 u30 30) u52 52) u94 94) u116 116),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3288 u56 56),Z7739,(R u1 Z18 1)⟩,⟨Z781,Z4232,Z781,Z781⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨Z2429,(R (R Z7122 u30 30) u94 94),Z2429,Z2429⟩⟩,⟨⟨Z191,Z3463,Z191,Z191⟩,⟨Z936,Z4620,Z936,Z936⟩,⟨(R u108 Z1859 108),Z6750,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2606,Z7248,Z2606,Z2606⟩⟩,⟨⟨(R u27 Z528 27),Z3690,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1137,(R (R Z4794 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z2138 u44 44),Z6871,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2841,Z7386,Z2841,Z2841⟩⟩,⟨⟨Z676,Z3866,Z676,Z676⟩,⟨(R Z1357 u89 89),Z5067,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u37 Z2285 37),Z6992,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,Z7528,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3307,(R (R Z7783 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z815,Z4380,Z815,Z815⟩,⟨(R Z1653 u94 94),Z5677,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u40 Z2455 40),Z7160,(R u40 Z2455 40),(R u40 Z2455 40)⟩⟩,⟨⟨Z300,Z3539,Z300,Z300⟩,⟨Z989,(R Z4680 u56 56),Z989,Z989⟩,⟨(R u101 Z1901 101),Z6774,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2712 37),(R (R Z7283 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z576,Z3742,Z576,Z576⟩,⟨(R u85 Z1177 85),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2162,Z6895,Z2162,Z2162⟩,⟨(R (R Z2908 u104 104) u116 116),Z7429,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z710,(R (R Z3984 u8 8) u72 72),Z710,Z710⟩,⟨(R u27 Z1396 27),Z5107,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z7026,Z2325,Z2325⟩,⟨Z3158,Z7564,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3341,(R (R Z7838 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z883,Z4468,Z883,Z883⟩,⟨(R Z1735 u38 38),(R Z5858 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2497 57),Z7182,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3577,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1029,(R (R Z4752 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1971 37),Z6800,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7310,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z602,Z3780,Z602,Z602⟩,⟨Z1202,(R (R Z4865 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2211,(R (R Z6921 u30 30) u94 94),Z2211,Z2211⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7475 u52 52) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z735,(R (R (R Z4036 u8 8) u56 56) u72 72),Z735,Z735⟩,⟨(R u91 Z1428 91),Z5165,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z7051,Z2361,Z2361⟩,⟨(R Z3208 u94 94),Z7658,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3390,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z918,Z4552,Z918,Z918⟩,⟨Z1801,Z6728,Z1801,Z1801⟩,⟨Z2561,Z7212,Z2561,Z2561⟩⟩,⟨⟨Z491,Z3633,Z491,Z491⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4772 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R Z6837 u30 30) u94 94),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨Z2801,(R (R Z7350 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z645,Z3823,Z645,Z645⟩,⟨Z1245,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1245,Z1245⟩,⟨(R u108 Z2264 108),Z6954,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2977 121),Z7507,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z760,Z4120,Z760,Z760⟩,⟨(R u27 Z1564 27),Z5192,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2386,Z7085,Z2386,Z2386⟩,⟨(R Z3258 u123 123),(R (R Z7699 u30 30) u94 94),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3292,Z7757,(R u65 Z23 65)⟩,⟨Z790,Z4272,Z790,Z790⟩,⟨Z1625,Z5488,Z1625,Z1625⟩,⟨Z2433,Z7128,Z2433,Z2433⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3472,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z951 27),Z4640,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1881 37),Z6755,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2618 u52 52) u59 59),Z7254,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z546 91),Z3696,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1154,(R (R Z4803 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u108 Z2144 108),Z6875,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2852,(R (R Z7392 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z684,Z3875,Z684,Z684⟩,⟨(R u27 Z1372 27),Z5079,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2294 37),Z6999,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3117 57),Z7536,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3312,Z7788,(R u1 Z43 1)⟩,⟨(R Z825 u72 72),(R Z4408 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1657,(R Z5748 u56 56),Z1657,Z1657⟩,⟨Z2465,Z7166,Z2465,Z2465⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3545,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1000,(R Z4696 u56 56),Z1000,Z1000⟩,⟨(R u101 Z1938 101),Z6779,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2732 101),(R (R Z7287 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z586,Z3750,Z586,Z586⟩,⟨Z1182,(R (R Z4849 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2181,Z6900,Z2181,Z2181⟩,⟨(R u57 Z2915 57),(R (R Z7438 u30 30) u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z719,(R (R Z4000 u8 8) u72 72),Z719,Z719⟩,⟨(R u27 Z1400 27),Z5113,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2335,(R (R Z7031 u52 52) u116 116),Z2335,Z2335⟩,⟨(R Z3182 u30 30),(R (R Z7640 u30 30) u94 94),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R (R Z7843 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z892,(R Z4500 u56 56),Z892,Z892⟩,⟨Z1759,(R Z5871 u56 56),Z1759,Z1759⟩,⟨(R u121 Z2519 121),Z7192,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z459,Z3591,Z459,Z459⟩,⟨(R Z1038 u116 116),(R (R Z4756 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1995 101),(R (R Z6818 u30 30) u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2781,(R (R Z7316 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u108 Z606 108),Z3787,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4872 u8 8) u56 56) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),Z6932,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2949 57),(R (R Z7479 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z742,Z4052,Z742,Z742⟩,⟨Z1447,(R Z5174 u56 56),Z1447,Z1447⟩,⟨Z2368,Z7063,Z2368,Z2368⟩,⟨Z3219,Z7676,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3415,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z924,Z4568,Z924,Z924⟩,⟨Z1814,Z6732,Z1814,Z1814⟩,⟨Z2574,Z7232,Z2574,Z2574⟩⟩,⟨⟨Z501,Z3641,Z501,Z501⟩,⟨Z1107,(R (R Z4777 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u57 Z2083 57),(R (R Z6844 u52 52) u116 116),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2805,Z7357,Z2805,Z2805⟩⟩,⟨⟨Z656,Z3835,Z656,Z656⟩,⟨(R Z1251 u72 72),(R (R Z4902 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2268 108),Z6972,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2981 121),Z7511,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,⟨(R u27 Z1571 27),Z5221,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2395,(R (R Z7091 u52 52) u116 116),Z2395,Z2395⟩,⟨(R Z3263 u123 123),(R (R (R (R Z7719 u30 30) u52 52) u94 94) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3270,(R (R Z7725 u30 30) u94 94),(R u1 Z5 1)⟩,⟨Z772,Z4168,Z772,Z772⟩,⟨(R u91 Z1586 91),Z5282,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2406,Z7109,Z2406,Z2406⟩⟩,⟨⟨Z176,Z3439,Z176,Z176⟩,⟨Z929,Z4588,Z929,Z929⟩,⟨Z1822,Z6738,Z1822,Z1822⟩,⟨Z2587,(R (R Z7238 u30 30) u94 94),Z2587,Z2587⟩⟩,⟨⟨Z509,Z3658,Z509,Z509⟩,⟨(R u85 Z1124 85),(R (R Z4783 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2106 121),Z6851,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,Z7364,Z2824,Z2824⟩⟩,⟨⟨(R Z668 u69 69),Z3858,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5039,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u108 Z2273 108),Z6979,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R (R (R Z7518 u30 30) u52 52) u94 94) u116 116),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3298,Z7762,(R u65 Z32 65)⟩,⟨(R Z802 u8 8),(R Z4300 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1640,(R Z5504 u56 56),Z1640,Z1640⟩,⟨Z2439,Z7135,Z2439,Z2439⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3491,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R Z4657 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z6762,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7262,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R u91 Z557 91),Z3716,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1167,(R (R Z4818 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u108 Z2154 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2857,(R (R Z7400 u30 30) u94 94),Z2857,Z2857⟩⟩,⟨⟨Z698,Z3882,Z698,Z698⟩,⟨(R u91 Z1381 91),Z5095,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z7006,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),Z7555,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R (R Z7793 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z830,Z4436,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5785 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2474 108),Z7172,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z406,Z3564,Z406,Z406⟩,⟨(R Z1013 u52 52),(R Z4720 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1958,Z6790,Z1958,Z1958⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7296 u30 30) u94 94),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z591 u44 44),Z3757,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u85 Z1188 85),(R (R Z4856 u8 8) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6907,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7447,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z724,(R (R Z4020 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1421 91),Z5137,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,Z7039,Z2348,Z2348⟩,⟨Z3192,(R (R Z7648 u52 52) u116 116),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,(R (R Z7849 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z901,Z4524,Z901,Z901⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,⟨Z2541,Z7203,Z2541,Z2541⟩⟩,⟨⟨Z475,Z3614,Z475,Z475⟩,⟨(R u85 Z1070 85),(R (R Z4761 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z2000 101),Z6826,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2793,Z7338,Z2793,Z2793⟩⟩,⟨⟨(R u108 Z611 108),Z3810,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1229,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1229,Z1229⟩,⟨(R u108 Z2257 108),(R (R Z6942 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2954 57),(R (R Z7484 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z752,Z4084,Z752,Z752⟩,⟨(R u85 Z1493 85),Z5180,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2377,Z7076,Z2377,Z2377⟩,⟨Z3240,(R (R Z7684 u52 52) u116 116),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3277,Z7735,(R u1 Z10 1)⟩,⟨Z776,Z4212,Z776,Z776⟩,⟨(R u91 Z1596 91),Z5354,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2418,Z7116,Z2418,Z2418⟩⟩,⟨⟨(R Z188 u72 72),Z3446,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z933,Z4604,Z933,Z933⟩,⟨(R u108 Z1846 108),(R (R Z6744 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2591 u116 116),(R (R (R (R Z7244 u30 30) u52 52) u94 94) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3668,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1131 85),(R (R Z4790 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2122,Z6855,Z2122,Z2122⟩,⟨(R Z2831 u56 56),Z7368,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z672,Z3862,Z672,Z672⟩,⟨(R (R Z1354 u89 89) u94 94),Z5059,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u37 Z2278 37),(R (R (R (R Z6988 u30 30) u52 52) u94 94) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3094 108),Z7525,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3304,Z7766,(R u1 Z36 1)⟩,⟨Z809,Z4328,Z809,Z809⟩,⟨Z1650,(R Z5628 u56 56),Z1650,Z1650⟩,⟨(R u40 Z2449 40),Z7143,(R u40 Z2449 40),(R u40 Z2449 40)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3512,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u91 Z980 91),Z4668,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6769,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),(R (R Z7279 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z566,Z3722,Z566,Z566⟩,⟨Z1173,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1173,Z1173⟩,⟨(R u108 Z2158 108),(R (R Z6890 u30 30) u94 94),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2894,Z7409,Z2894,Z2894⟩⟩,⟨⟨Z704,Z3891,Z704,Z704⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5101,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2317 101),(R (R Z7023 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R (R Z7561 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,Z7835,(R u65 Z68 65)⟩,⟨(R u65 Z866 65),(R Z4456 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z5847 u56 56),Z1726,Z1726⟩,⟨Z2488,(R (R Z7177 u30 30) u94 94),Z2488,Z2488⟩⟩,⟨⟨(R Z429 u25 25),Z3572,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1021,(R (R Z4737 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z6795 u30 30) u94 94),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2758,Z7304,Z2758,Z2758⟩⟩,⟨⟨Z596,Z3763,Z596,Z596⟩,⟨Z1194,(R (R Z4861 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u108 Z2203 108),(R (R Z6913 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2939 121),Z7452,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z732,(R (R Z4032 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1425 91),(R Z5161 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2354 u38 38),Z7047,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3201,Z7655,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z911,(R Z4540 u56 56),Z911,Z911⟩,⟨Z1788,Z6725,Z1788,Z1788⟩,⟨Z2558,Z7209,Z2558,Z2558⟩⟩,⟨⟨Z483,Z3619,Z483,Z483⟩,⟨(R u85 Z1079 85),(R (R Z4766 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z6833 u30 30) u94 94),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,⟨Z2797,(R (R Z7344 u30 30) u94 94),Z2797,Z2797⟩⟩,⟨⟨Z640,Z3817,Z640,Z640⟩,⟨Z1238,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1238,Z1238⟩,⟨(R u108 Z2261 108),Z6949,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2974 121),Z7502,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z757,(R Z4108 u56 56),Z757,Z757⟩,⟨(R u27 Z1558 27),(R Z5189 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2381,Z7080,Z2381,Z2381⟩,⟨Z3247,(R (R Z7694 u30 30) u94 94),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3289 u56 56),Z7740,(R u65 Z19 65)⟩,⟨Z784,Z4252,Z784,Z784⟩,⟨Z1614,Z5467,Z1614,Z1614⟩,⟨Z2430,(R (R Z7123 u30 30) u94 94),Z2430,Z2430⟩⟩,⟨⟨(R Z192 u72 72),Z3465,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z938 27),Z4624,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6752,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2613,Z7251,Z2613,Z2613⟩⟩,⟨⟨(R u27 Z531 27),Z3691,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1140,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1140,Z1140⟩,⟨(R Z2139 u44 44),Z6872,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2845,(R (R Z7388 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨Z678,Z3868,Z678,Z678⟩,⟨(R (R Z1358 u89 89) u94 94),Z5070,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u37 Z2287 37),Z6995,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3106 57),Z7529,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3308,Z7784,(R u1 Z40 1)⟩,⟨Z819,Z4388,Z819,Z819⟩,⟨(R Z1654 u94 94),Z5711,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2458 u44 44),Z7161,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z322 u8 8),Z3540,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z990,Z4684,Z990,Z990⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6775 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2714 37),Z7284,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z577,Z3743,Z577,Z577⟩,⟨(R u85 Z1178 85),(R (R Z4846 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2163,Z6896,Z2163,Z2163⟩,⟨(R Z2909 u104 104),(R (R Z7430 u52 52) u116 116),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z712,(R (R Z3988 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1397 27),Z5108,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,(R (R Z7027 u52 52) u116 116),Z2329,Z2329⟩,⟨Z3172,(R (R Z7633 u30 30) u94 94),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z87,Z3351,(R (R Z7839 u52 52) u116 116),Z87⟩,⟨Z884,Z4472,Z884,Z884⟩,⟨(R Z1737 u38 38),(R Z5859 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2499 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3578,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1032,(R (R Z4753 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1972 37),Z6801,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7311,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z603,Z3783,Z603,Z603⟩,⟨Z1206,(R (R Z4866 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2222 u123 123),Z6923,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2946,Z7476,Z2946,Z2946⟩⟩,⟨⟨Z737,(R (R Z4040 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1429 91),Z5169,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z7054,Z2362,Z2362⟩,⟨(R Z3209 u94 94),Z7673,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3401,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z4556,Z920,Z920⟩,⟨Z1811,Z6729,Z1811,Z1811⟩,⟨(R Z2563 u52 52),Z7213,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z497,Z3635,Z497,Z497⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4774 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u57 Z2067 57),Z6839,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2802,(R (R Z7351 u30 30) u94 94),Z2802,Z2802⟩⟩,⟨⟨Z647,Z3824,Z647,Z647⟩,⟨(R Z1248 u72 72),(R (R (R Z4899 u8 8) u56 56) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2265 108),(R (R Z6955 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2978 121),(R (R Z7508 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,⟨(R u27 Z1565 27),Z5199,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2388,Z7086,Z2388,Z2388⟩,⟨(R Z3259 u123 123),(R (R (R (R Z7701 u30 30) u52 52) u94 94) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,Z7758,(R u65 Z25 65)⟩,⟨Z793,Z4276,Z793,Z793⟩,⟨Z1626,(R Z5490 u56 56),Z1626,Z1626⟩,⟨Z2434,Z7131,Z2434,Z2434⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3475,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z954 27),Z4644,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z6758,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2632,Z7255,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z548 91),Z3707,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1155,(R (R Z4807 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u108 Z2145 108),Z6876,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2853,(R (R Z7393 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,⟨(R u27 Z1374 27),Z5081,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2296 37),Z7000,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3118 57),Z7537,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3313,Z7789,(R u1 Z44 1)⟩,⟨Z826,Z4412,Z826,Z826⟩,⟨(R Z1658 u94 94),(R Z5749 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 Z2467 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3546,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1001,Z4700,Z1001,Z1001⟩,⟨(R u101 Z1939 101),(R (R Z6782 u30 30) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2734 101),(R (R Z7288 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z587 u44 44),Z3752,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1183,(R (R Z4850 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2188,Z6901,Z2188,Z2188⟩,⟨(R u57 Z2917 57),(R (R (R (R Z7440 u30 30) u52 52) u94 94) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4004 u8 8) u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1401 27),Z5114,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2336,(R (R Z7032 u52 52) u116 116),Z2336,Z2336⟩,⟨(R Z3183 u30 30),(R (R Z7641 u30 30) u94 94),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3372,(R (R Z7844 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z894,Z4504,Z894,Z894⟩,⟨Z1760,Z6713,Z1760,Z1760⟩,⟨(R u121 Z2523 121),Z7196,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z460,Z3593,Z460,Z460⟩,⟨(R Z1039 u116 116),(R (R Z4757 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1996 101),Z6819,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2784,Z7317,Z2784,Z2784⟩⟩,⟨⟨(R u108 Z607 108),Z3789,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4874 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R (R Z6935 u30 30) u94 94),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2950 57),Z7480,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z744,Z4064,Z744,Z744⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z5175,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,⟨Z2369,(R (R Z7064 u52 52) u116 116),Z2369,Z2369⟩,⟨(R Z3232 u59 59),(R (R Z7678 u52 52) u116 116),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3420,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z925,Z4572,Z925,Z925⟩,⟨Z1815,Z6733,Z1815,Z1815⟩,⟨Z2577,Z7233,Z2577,Z2577⟩⟩,⟨⟨Z504,Z3642,Z504,Z504⟩,⟨Z1108,(R (R Z4778 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u121 Z2093 121),Z6845,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,(R (R Z7358 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z660,Z3839,Z660,Z660⟩,⟨(R Z1252 u72 72),(R (R Z4903 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2269 108),Z6973,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2982 121),(R (R Z7512 u30 30) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z766,Z4152,Z766,Z766⟩,⟨(R u27 Z1572 27),Z5258,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2398,Z7092,Z2398,Z2398⟩,⟨Z3264,(R (R Z7720 u30 30) u94 94),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3271,(R (R (R (R Z7727 u30 30) u52 52) u94 94) u116 116),(R u1 Z7 1)⟩,⟨Z773,Z4172,Z773,Z773⟩,⟨(R u91 Z1590 91),(R Z5299 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2407,Z7112,Z2407,Z2407⟩⟩,⟨⟨Z177,Z3441,Z177,Z177⟩,⟨Z930,Z4592,Z930,Z930⟩,⟨(R u40 Z1825 40),Z6739,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2588 u116 116),(R (R Z7239 u30 30) u94 94),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z510,Z3661,Z510,Z510⟩,⟨(R u85 Z1125 85),(R (R Z4784 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2109 121),(R (R Z6852 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2827 u56 56),Z7365,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3859,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1331 u25 25),Z5041,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2274 108),(R (R Z6982 u30 30) u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7519 u30 30) u94 94),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3299,(R (R Z7763 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R Z803 u8 8),Z4304,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1641,(R Z5505 u56 56),Z1641,Z1641⟩,⟨(R u40 Z2443 40),Z7136,(R u40 Z2443 40),(R u40 Z2443 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3495,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z973 91),(R Z4659 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),Z6765,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2645 u116 116) u123 123),Z7263,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R u91 Z558 91),Z3718,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1168,(R (R Z4820 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u108 Z2155 108),Z6881,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2858,Z7405,Z2858,Z2858⟩⟩,⟨⟨Z699,Z3883,Z699,Z699⟩,⟨(R u91 Z1387 91),(R Z5098 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z7007,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),(R (R Z7557 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z7794,(R u65 Z65 65)⟩,⟨(R (R Z852 u21 21) u25 25),Z4440,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5813 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2477,Z7173,Z2477,Z2477⟩⟩,⟨⟨(R u1 Z411 1),Z3568,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1014 u52 52),Z4724,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z6791,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7297,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z592,Z3758,Z592,Z592⟩,⟨(R u85 Z1189 85),(R (R Z4857 u8 8) u72 72),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2197 108),Z6908,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2931 121),Z7448,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,(R (R Z4021 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1422 91),(R Z5153 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2350 u38 38),(R (R Z7042 u30 30) u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3195,Z7649,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,(R (R Z7850 u52 52) u116 116),(R u65 Z116 65)⟩,⟨Z906,Z4528,Z906,Z906⟩,⟨Z1773,(R (R Z6720 u30 30) u94 94),Z1773,Z1773⟩,⟨Z2547,(R (R Z7204 u30 30) u94 94),Z2547,Z2547⟩⟩,⟨⟨Z478,Z3615,Z478,Z478⟩,⟨(R u85 Z1072 85),(R (R Z4762 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z2009 u104 104),Z6827,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2794,(R (R Z7339 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z612,Z3811,Z612,Z612⟩,⟨Z1232,(R (R Z4886 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u108 Z2258 108),Z6945,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2955 57),(R (R Z7485 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z753,Z4088,Z753,Z753⟩,⟨(R (R Z1496 u89 89) u94 94),Z5182,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2378,Z7077,Z2378,Z2378⟩,⟨Z3241,(R (R Z7688 u30 30) u94 94),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3280,Z7736,(R u1 Z11 1)⟩,⟨Z777,Z4220,Z777,Z777⟩,⟨(R u91 Z1597 91),Z5376,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2420,(R (R Z7118 u30 30) u94 94),Z2420,Z2420⟩⟩,⟨⟨(R Z189 u72 72),Z3449,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z934,(R Z4608 u56 56),Z934,Z934⟩,⟨Z1848,Z6745,Z1848,Z1848⟩,⟨(R Z2593 u116 116),(R (R Z7245 u30 30) u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3670,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1133,(R (R Z4792 u8 8) u72 72),Z1133,Z1133⟩,⟨Z2134,Z6869,Z2134,Z2134⟩,⟨Z2837,(R (R Z7384 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z673,Z3863,Z673,Z673⟩,⟨(R (R Z1355 u89 89) u94 94),Z5065,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u37 Z2281 37),(R (R Z6989 u30 30) u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u108 Z3097 108),Z7526,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3305,Z7768,(R u1 Z37 1)⟩,⟨Z810,Z4329,Z810,Z810⟩,⟨Z1651,(R Z5634 u56 56),Z1651,Z1651⟩,⟨(R u40 Z2450 40),Z7158,(R u40 Z2450 40),(R u40 Z2450 40)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3514,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u91 Z982 91),Z4672,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z6770,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2706 37),Z7280,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z567,Z3724,Z567,Z567⟩,⟨(R u85 Z1175 85),(R (R Z4840 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2160,Z6891,Z2160,Z2160⟩,⟨Z2900,Z7424,Z2900,Z2900⟩⟩,⟨⟨Z706,(R (R Z3976 u8 8) u72 72),Z706,Z706⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z7024,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),(R (R Z7562 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,Z7836,(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4460,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1732,(R Z5848 u56 56),Z1732,Z1732⟩,⟨(R u57 Z2490 57),Z7178,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3574,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1026,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1969 37),Z6796,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2762,Z7308,Z2762,Z2762⟩⟩,⟨⟨(R u108 Z598 108),Z3775,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1199,(R (R Z4862 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u108 Z2205 108),Z6916,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2940 121),(R (R Z7457 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z733,(R (R (R Z4033 u8 8) u56 56) u72 72),Z733,Z733⟩,⟨(R u91 Z1426 91),Z5162,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2355 u38 38),(R (R Z7049 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3206 u94 94),(R (R Z7656 u52 52) u116 116),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3386,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z913,Z4544,Z913,Z913⟩,⟨Z1791,Z6726,Z1791,Z1791⟩,⟨Z2559,Z7210,Z2559,Z2559⟩⟩,⟨⟨Z484,Z3620,Z484,Z484⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4767 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R Z6834 u30 30) u94 94),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,⟨Z2799,(R (R Z7347 u30 30) u94 94),Z2799,Z2799⟩⟩,⟨⟨Z642,Z3818,Z642,Z642⟩,⟨Z1240,(R (R Z4892 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u108 Z2262 108),Z6950,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2975 121),Z7503,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z758,Z4112,Z758,Z758⟩,⟨(R u27 Z1559 27),Z5190,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2382,Z7083,Z2382,Z2382⟩,⟨Z3251,(R (R Z7695 u30 30) u94 94),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3290 u56 56),Z7754,(R u65 Z21 65)⟩,⟨Z787,Z4256,Z787,Z787⟩,⟨Z1615,Z5481,Z1615,Z1615⟩,⟨Z2431,(R (R (R (R Z7124 u30 30) u52 52) u94 94) u116 116),Z2431,Z2431⟩⟩,⟨⟨(R Z193 u72 72),Z3469,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z941 27),Z4628,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),(R (R Z6753 u30 30) u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2615 u52 52) u59 59),Z7252,(R (R Z2615 u52 52) u59 59),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z541 91),Z3692,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1147 u94 94),(R (R Z4797 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2140 u44 44),Z6873,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2847,Z7389,Z2847,Z2847⟩⟩,⟨⟨Z680,Z3873,Z680,Z680⟩,⟨(R u27 Z1363 27),Z5071,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2290 37),Z6996,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3111 57),Z7533,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3310,Z7785,(R u1 Z41 1)⟩,⟨Z822,Z4396,Z822,Z822⟩,⟨(R Z1655 u94 94),(R Z5734 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2462 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3542,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z992,Z4688,Z992,Z992⟩,⟨(R u101 Z1936 101),Z6776,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2722 u21 21),Z7285,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,⟨Z1180,(R (R Z4847 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2168,(R (R Z6897 u52 52) u116 116),Z2168,Z2168⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7434 u30 30) u94 94),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z715,(R (R Z3992 u8 8) u72 72),Z715,Z715⟩,⟨(R u27 Z1398 27),Z5109,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2330,Z7029,Z2330,Z2330⟩,⟨(R Z3180 u30 30),(R (R Z7638 u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z7840,Z88⟩,⟨Z887,Z4476,Z887,Z887⟩,⟨Z1751,(R Z5869 u56 56),Z1751,Z1751⟩,⟨(R u57 Z2503 57),Z7186,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u65 Z450 65),Z3579,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1036,(R (R Z4754 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1973 37),(R (R Z6802 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7314,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z604 108),Z3784,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1212,(R (R Z4867 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u108 Z2250 108),Z6927,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2947 57),Z7477,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z738,(R (R Z4044 u8 8) u72 72),Z738,Z738⟩,⟨(R u91 Z1430 91),Z5171,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R (R Z7057 u30 30) u94 94),Z2365,Z2365⟩,⟨(R Z3210 u94 94),(R (R Z7674 u52 52) u116 116),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3403,Z141,Z141⟩,⟨Z921,Z4560,Z921,Z921⟩,⟨Z1812,Z6730,Z1812,Z1812⟩,⟨(R Z2565 u52 52),Z7228,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z498,Z3637,Z498,Z498⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4775 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u57 Z2070 57),Z6842,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2803,Z7353,Z2803,Z2803⟩⟩,⟨⟨Z650,Z3830,Z650,Z650⟩,⟨Z1249,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2266 108),Z6957,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2979 121),Z7509,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z763,Z4136,Z763,Z763⟩,⟨(R u27 Z1566 27),Z5214,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2389,Z7089,Z2389,Z2389⟩,⟨(R Z3260 u123 123),(R (R Z7702 u30 30) u94 94),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3294,(R (R Z7759 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z796,Z4280,Z796,Z796⟩,⟨(R Z1627 u30 30),Z5493,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2435,Z7132,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3479,Z247,Z247⟩,⟨(R u91 Z964 91),Z4648,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6759,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2639,Z7256,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z550 91),Z3708,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1156,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1156,Z1156⟩,⟨(R u108 Z2147 108),Z6877,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2854,(R (R Z7394 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z689,Z3879,Z689,Z689⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5086,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2299,Z7003,Z2299,Z2299⟩,⟨(R u57 Z3124 57),Z7552,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3314,Z7790,(R u1 Z45 1)⟩,⟨(R Z827 u72 72),Z4416,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5775 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2468 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3550,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1003,Z4704,Z1003,Z1003⟩,⟨(R u101 Z1940 101),Z6783,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7289 u52 52) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z588 u44 44),Z3754,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1184,(R (R Z4852 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2191 u44 44) u59 59),Z6903,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u57 Z2923 57),(R (R Z7441 u30 30) u94 94),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4008 u8 8) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1402 27),Z5131,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,(R (R Z7033 u52 52) u116 116),Z2341,Z2341⟩,⟨(R Z3184 u30 30),Z7643,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3373,(R (R Z7845 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z896,Z4512,Z896,Z896⟩,⟨Z1761,Z6714,Z1761,Z1761⟩,⟨(R u121 Z2525 121),(R (R Z7198 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z463,Z3595,Z463,Z463⟩,⟨(R Z1040 u116 116),(R (R Z4758 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1997 101),Z6823,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2790,Z7318,Z2790,Z2790⟩⟩,⟨⟨Z608,Z3791,Z608,Z608⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4876 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),Z6936,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2951 57),Z7481,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z747,Z4072,Z747,Z747⟩,⟨(R (R Z1470 u25 25) u30 30),Z5176,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2371,Z7068,Z2371,Z2371⟩,⟨(R Z3233 u59 59),Z7680,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3432,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z926,(R Z4576 u56 56),Z926,Z926⟩,⟨Z1817,Z6734,Z1817,Z1817⟩,⟨Z2584,(R (R Z7234 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨Z506,Z3644,Z506,Z506⟩,⟨Z1111,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z6846,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2817,Z7359,Z2817,Z2817⟩⟩,⟨⟨Z663,Z3840,Z663,Z663⟩,⟨(R Z1253 u72 72),Z5015,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2270 108),Z6976,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2998,(R (R Z7513 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,⟨(R u91 Z1580 91),Z5259,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,Z7093,Z2401,Z2401⟩,⟨Z3265,(R (R Z7721 u30 30) u94 94),Z3265,Z3265⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43209 ok43209)

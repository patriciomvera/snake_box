import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s38672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 120958896275516) (lf 57349)) (node (lf 3154452519) (lf 900827139937992756) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 9298113881832055013440) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639781) (lf 7231817308207136849932) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11342651529) (lf 3539287) (lf 9445732885811436437596) (lf 11342651529)) (node (lf 1369155863667130408) (lf 1035937874786959432) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14027448521) (lf 1112510063769780238) (lf 14027448521) (lf 14027448521)) (node (lf 2007251) (lf 9445399576558056931342) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309060) (lf 878297595049787416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9150449853405299277976) (lf 1135033559263707238) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136353804877976) (lf 16577691740) (lf 136353804877976) (lf 136353804877976)) (node (lf 17114816699) (lf 936830091722571796) (lf 17114816699) (lf 17114816699))) (node (node (lf 12684861595) (lf 107212987695134) (lf 12684861595) (lf 12684861595)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313297) (lf 1062924286098227208) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808609) (lf 8191291202118238208026) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597575) (lf 3473717) (lf 9445669822222513602628) (lf 1597575)) (node (lf 3825541129) (lf 1144013270727770164) (lf 3825541129) (lf 3825541129)) (node (lf 1695883) (lf 9298239987019668127816) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 1071933684510441484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593097067773902854) (lf 3359079) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416622741) (lf 1080980468130512980) (lf 12416622741) (lf 12416622741)) (node (lf 64327135043605) (lf 1062947928685772826) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566565) (lf 1062927584633110542) (lf 8389566565) (lf 8389566565))) (node (node (lf 31337759285257) (lf 1035935126880305176) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 8855220865286147522584) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 5682227753418909384712) (lf 14967070931) (lf 14967070931)) (node (lf 141304224768189) (lf 9445615752638705991700) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730829) (lf 864783496760524840) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559225) (lf 9371846801737359360040) (lf 12953559225) (lf 12953559225)) (node (lf 1603345246266892386) (lf 8191246156226359771144) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 141304359002361) (lf 882808885621522474) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1122437) (lf 3440961) (lf 114362497499206) (lf 1122437)) (node (lf 7315218445) (lf 1116994971498381370) (lf 7315218445) (lf 7315218445)) (node (lf 8707854109071898083468) (lf 1144050653250650208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9372026984762366017742) (lf 8117459182130410602508) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 1515671) (lf 1117010364661170262) (lf 1515671) (lf 1515671)) (node (lf 134705007206597) (lf 882808893070671932) (lf 134705007206597) (lf 134705007206597)) (node (lf 991351) (lf 8117459183229922230286) (lf 991351) (lf 991351))) (node (node (lf 12416393365) (lf 864776899690758172) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311901) (lf 7084333436405832597532) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492372788973043740) (lf 8117206978352254140424) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345000124) (lf 122055723565076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218076303) (lf 1135014319756378152) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940565910645915652) (lf 1135002771931267118) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400242012120989734) (lf 9445732839631948070920) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162371) (lf 13288128554) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 9445795924111591833670) (lf 11208302727)) (node (lf 131404458745999) (lf 1035933476740448320) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 135799081615372) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363565) (lf 122055186694156) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 138551552344160) (lf 4362543145) (lf 4362543145)) (node (lf 122609976631495) (lf 1112503470458011718) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018041) (lf 140747018862606) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618172539877081226) (lf 1144000076588236828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401697948) (lf 8855301932278463594524) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825364418591) (lf 7231817306008113594376) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 7231970438291049119770) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368227) (lf 1026916381881040942) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 1135006070466150452) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266859) (lf 8707502790911056789516) (lf 8255266859) (lf 8255266859)) (node (lf 3293453) (lf 1062971565098647594) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3440927) (lf 130854501072956) (lf 286727)) (node (lf 11342766243) (lf 98965375418420) (lf 11342766243) (lf 11342766243)) (node (lf 647235) (lf 1135012667535917120) (lf 647235) (lf 647235)) (node (lf 139104127590605) (lf 8191048000041778364428) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1138699) (lf 3162463) (lf 9445795936206219739228) (lf 1138699)) (node (lf 417811) (lf 1117002668079775816) (lf 417811) (lf 417811)) (node (lf 6107603027) (lf 1071955127135223822) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7305604285601620901902) (lf 2023603) (lf 2023603))) (node (node (lf 5838725143) (lf 878304192119652376) (lf 5838725143) (lf 5838725143)) (node (lf 67623924883483) (lf 1117024658312331376) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 1112519964743286878) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1062930883167993876) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 1035935127282958366) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325087) (lf 7379508364282998194206) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 7305757404690416893960) (lf 1859683) (lf 1859683)) (node (lf 70927023611969) (lf 8191345245313766752282) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3408183) (lf 9445723865418042146884) (lf 1335443)) (node (lf 101166412513416) (lf 900822189384204346) (lf 101166412513416) (lf 101166412513416)) (node (lf 1794187) (lf 1117009263874277460) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332299202606) (lf 8117414146134136815628) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11745353871) (lf 3506535) (lf 11745353871) (lf 11745353871)) (node (lf 16443154581) (lf 1135023663659057236) (lf 16443154581) (lf 16443154581)) (node (lf 14832804051) (lf 107756703342634) (lf 14832804051) (lf 14832804051)) (node (lf 7852564533) (lf 7305757407988951777294) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 9371846792941266337816) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 7305541231908302716936) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719085) (lf 9445624759837960749076) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52228882882575) (lf 954855489308098600) (lf 52228882882575) (lf 52228882882575)) (node (lf 1597507) (lf 1134999473396383784) (lf 1597507) (lf 1597507)) (node (lf 15906676963) (lf 8117504215927661133832) (lf 15906676963) (lf 15906676963)) (node (lf 141304358969537) (lf 1062952873400696874) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 8191345269503022563398) (lf 13221601413)) (node (lf 7315365901) (lf 1144016569262653498) (lf 7315365901) (lf 7315365901)) (node (lf 7449747535) (lf 9372081028500401651824) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 8781541968785162420236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 1466519) (lf 1144031962425442390) (lf 1466519) (lf 1466519)) (node (lf 1761367) (lf 1112497972765573188) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 9445624756539425865742) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 954870333855924252) (lf 12416393353) (lf 12416393353)) (node (lf 8389107741) (lf 9297942725255005323292) (lf 8389107741) (lf 8389107741)) (node (lf 995415378645057692) (lf 666607514460258312) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 2089087) (lf 130851816718356) (lf 2089087) (lf 2089087))) (node (node (lf 12953313437) (lf 878300895061114926) (lf 12953313437) (lf 12953313437)) (node (lf 8412634141899923931268) (lf 8855274923874838855732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 8781713103371979554824) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 990906273405468714) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 9445723872015111913552) (lf 13355835527)) (node (lf 130854635823246) (lf 1116998270033264704) (lf 130854635823246) (lf 130854635823246)) (node (lf 14966972559) (lf 936847138179645452) (lf 14966972559) (lf 14966972559)) (node (lf 140753663541484) (lf 130851279847436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639529) (lf 1080989264223535204) (lf 8120639529) (lf 8120639529)) (node (lf 14430150857) (lf 13288529990) (lf 14430150857) (lf 14430150857)) (node (lf 8389615723) (lf 6936669407425293664276) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237069845) (lf 878297595452440606) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 9298059818845317169180) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 8191047997842755108872) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140203773386943) (lf 8781496940485470027802) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15369412771) (lf 1080971124630487086) (lf 15369412771) (lf 15369412771)) (node (lf 8486466154191170060422) (lf 9372062981116543303732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 666609713483513868) (lf 16846266603) (lf 16846266603)) (node (lf 3244303) (lf 17180917802) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3522851) (lf 108864805060676) (lf 1106053)) (node (lf 11745419427) (lf 1035926879670681652) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 9372026958916594040896) (lf 1695949) (lf 1695949)) (node (lf 1135039063399416012) (lf 846753699786473484) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 352267) (lf 3375457) (lf 8781713150650979549278) (lf 352267)) (node (lf 1466515) (lf 1144024265844047944) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 12013699092) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8781343811501069385742) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 900827138058944536) (lf 14429659287) (lf 14429659287)) (node (lf 138001528627387) (lf 1144046256076603504) (lf 138001528627387) (lf 138001528627387)) (node (lf 6241869851) (lf 16577822828) (lf 6241869851) (lf 6241869851)) (node (lf 68726792364093) (lf 7305757411287486660628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861589) (lf 1134993976845107230) (lf 12684861589) (lf 12684861589)) (node (lf 17114325151) (lf 864777996316704798) (lf 17114325151) (lf 17114325151)) (node (lf 6913024035) (lf 7305793433487435923464) (lf 6913024035) (lf 6913024035)) (node (lf 70926889525345) (lf 9445723842328297963546) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1089541) (lf 3522871) (lf 9445732872617296904260) (lf 1089541)) (node (lf 58827026554915) (lf 963877535123947578) (lf 58827026554915) (lf 58827026554915)) (node (lf 14832771277) (lf 9372081013107238862932) (lf 14832771277) (lf 14832771277)) (node (lf 132507192058031) (lf 7674728317161321299980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026924169) (lf 3211631) (lf 14026924169) (lf 14026924169)) (node (lf 417831) (lf 117657073090646) (lf 417831) (lf 417831)) (node (lf 121510330785941) (lf 114357195898922) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 7305793436785970806798) (lf 16712114389) (lf 16712114389))) (node (node (lf 84122774184073) (lf 1144021517937393688) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124061) (lf 711654509474201628) (lf 4094124061) (lf 4094124061)) (node (lf 51133398294557) (lf 76974940848136) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653501) (lf 8707800032884510294036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671579279) (lf 1026913083346157608) (lf 10671579279) (lf 10671579279)) (node (lf 1630403) (lf 9372080988917983051816) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 9445669789237164769288) (lf 15906676933) (lf 15906676933)) (node (lf 141304224686273) (lf 990899676335603754) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3342661) (lf 9445723866517553774662) (lf 1105927)) (node (lf 7449468971) (lf 954868683447631936) (lf 7449468971) (lf 7449468971)) (node (lf 5302181903) (lf 891787497708085256) (lf 5302181903) (lf 5302181903)) (node (lf 7584211053) (lf 114358605185036) (lf 7584211053) (lf 7584211053))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1368215) (lf 126453166162016) (lf 1368215) (lf 1368215)) (node (lf 12618104419007622332438) (lf 13153894451) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 8707854072781503954958) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 1026906486276390940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021045) (lf 9150395794262824747036) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135028616360984732) (lf 7674512142180183867400) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 115457138711704186634747998) (lf 846761396367867930) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1286297) (lf 900815592314437678) (lf 1286297) (lf 1286297)) (node (lf 98531217821735768226848834) (lf 9298023803242437673012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 639588115719241740) (lf 1925227) (lf 1925227)) (node (lf 3178761) (lf 1071971067906097194) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 9445732879214366670928) (lf 40134926082057)) (node (lf 532527) (lf 1144019867797536832) (lf 532527) (lf 532527)) (node (lf 53331750412361) (lf 9395658764) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663525072) (lf 6936642382528994508814) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 99516071190661) (lf 13087014923) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 1135032459752079460) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 990906279244038224) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 8191048004439824875540) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537050976269) (lf 864777999202385950) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 1026906483659112476) (lf 8523358271) (lf 8523358271)) (node (lf 1004422578034032798) (lf 9445426594857286320136) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9445881518900173848766) (lf 107762474844186) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15369412741) (lf 1135014320159031342) (lf 15369412741) (lf 15369412741)) (node (lf 40136939708425) (lf 1080966172667281466) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 7674512144379207122956) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195157) (lf 8117450201319434911804) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 8117504248913009967172) (lf 1597573)) (node (lf 15503515783) (lf 1116991672963498036) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 1080973869248675912) (lf 1679499) (lf 1679499)) (node (lf 62129856929895) (lf 990868890009813004) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 3375461) (lf 9445804952201567518828) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 116561319559252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 936847139119169562) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 891790796242894862) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 107212585041944) (lf 14429708439) (lf 14429708439)) (node (lf 1126004373065261234) (lf 1144050654123114616) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967087323) (lf 17180917879) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672121417788) (lf 7674728321559367811092) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832607389) (lf 783718703467708456) (lf 14832607389) (lf 14832607389)) (node (lf 8657575993) (lf 837761896110571560) (lf 8657575993) (lf 8657575993)) (node (lf 8634112179769926238370) (lf 8707745983091911983112) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926621089857) (lf 129752707727386) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 8781713136357328388164) (lf 1409392645)) (node (lf 352269) (lf 1026927929907249210) (lf 352269) (lf 352269)) (node (lf 13758931085) (lf 1117024657037197408) (lf 13758931085) (lf 13758931085)) (node (lf 140203773485231) (lf 8707745985290935238668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1712269) (lf 3482023) (lf 1712269) (lf 1712269)) (node (lf 93696104730989123072213014) (lf 1035945571368353878) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832803989) (lf 417834) (lf 14832803989) (lf 14832803989)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 783712106397941788) (lf 12416393365) (lf 12416393365)) (node (lf 35738221977629) (lf 7379454319987958022172) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 5682236760618164142088) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 120956211920916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966579351) (lf 1080971124227833896) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 900815589428756526) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 8781641045777941495816) (lf 61029808365639) (lf 61029808365639)) (node (lf 1157564759124410560) (lf 1071964470836232234) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 129755660517446) (lf 2617368583)) (node (lf 7449468943) (lf 105562445185088) (lf 7449468943) (lf 7449468943)) (node (lf 14027448519) (lf 1153057303420731400) (lf 14027448519) (lf 14027448519)) (node (lf 8657969261) (lf 8191345237617185357836) (lf 8657969261) (lf 8657969261))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 131954482479200) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 1071964475467087940) (lf 14430134423) (lf 14430134423)) (node (lf 1693419988264583224) (lf 8707863079980758712334) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6862900449933387776138) (lf 1080971123422527516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472861) (lf 9150422815860589019164) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690001951) (lf 8707529810309797806088) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985967) (lf 999883785980166170) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 105563720745112) (lf 963865987097739310) (lf 105563720745112) (lf 105563720745112)) (node (lf 118211393167559) (lf 9371846808334429126708) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 7674485122781442850828) (lf 7315742763) (lf 7315742763)) (node (lf 3178765) (lf 1062970465587003434) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152083657170948) (lf 3408215) (lf 8781713142954398154832) (lf 9740205152083657170948)) (node (lf 7583834159) (lf 109960491696200) (lf 7583834159) (lf 7583834159)) (node (lf 1513262256791076936) (lf 1112519959240359948) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 811091) (lf 8191020979543525720078) (lf 811091) (lf 811091))) (node (node (lf 7822122132367603810436) (lf 878288798956634136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 1080990363735162982) (lf 16711688377) (lf 16711688377)) (node (lf 16711852185) (lf 1062963873282097232) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 9445426601454356086804) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020038606868) (lf 954849991749959710) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1144000075715575836) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 936823494652805128) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841393) (lf 7674737332057157451802) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1026919682362589316) (lf 878304193998700596) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 8781316788803793485836) (lf 8389501029) (lf 8389501029)) (node (lf 3424537) (lf 8117459208518689669180) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 8781641074365243818044) (lf 155653)) (node (lf 6912548903) (lf 954862086377865268) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 9371900858127027437632) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 7305604284502109274124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490135177) (lf 3195229) (lf 129757136912476) (lf 13490135177)) (node (lf 434227) (lf 1035937878545055816) (lf 434227) (lf 434227)) (node (lf 16174948553) (lf 12013649934) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 693632410759413774) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 810731505138958360) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1135033563021803622) (lf 1531963) (lf 1531963)) (node (lf 1117010369560772760) (lf 14899634270) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16846250171) (lf 990873288056324116) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345243) (lf 1026907585788018718) (lf 14832345243) (lf 14832345243)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088922204) (lf 1071931485487185928) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808577) (lf 114359544709146) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204363) (lf 3506485) (lf 8191345268403510935620) (lf 1204363)) (node (lf 1333096278779019272) (lf 1144021519816441908) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1794243) (lf 9372062992111659581512) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332567834702) (lf 1152998479011069964) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9961593105863866925062) (lf 3408231) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685058197) (lf 1080980471888609364) (lf 12685058197) (lf 12685058197)) (node (lf 12544308438262509879364) (lf 1071941381696372762) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566549) (lf 1071934784022069262) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428896601853558792) (lf 1080947482781679640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026805) (lf 9150395792063801491480) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 630578717441228808) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180253) (lf 7674737328758622568468) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414155484147122316) (lf 878307491728326696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 963862685677174824) (lf 17248559293) (lf 17248559293)) (node (lf 1603345245797105732) (lf 108860778528776) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 141304359002353) (lf 891816085010481194) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 8707800060372300988486) (lf 13221568645)) (node (lf 499725) (lf 1116999922454822970) (lf 499725) (lf 499725)) (node (lf 1695823) (lf 1144052852273938528) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 8191246158425383026700) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 2023609) (lf 1117010368419266646) (lf 2023609) (lf 2023609)) (node (lf 121510330671253) (lf 1112496872717058108) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040503) (lf 108861181181966) (lf 1040503) (lf 1040503))) (node (node (lf 12416393353) (lf 878307490923020316) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 7379481341585722294300) (lf 4094074909) (lf 4094074909)) (node (lf 139103053766869) (lf 78074452492296) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513899808129212) (lf 8707863083279293595668) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122608365592719) (lf 1144006673658003496) (lf 122608365592719) (lf 122608365592719)) (node (lf 125908377247941) (lf 1144009971320225838) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 129751499767816) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195139) (lf 1062958370958917674) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 120960238452816) (lf 13355786375)) (node (lf 104465350049934) (lf 1035935129564659776) (lf 104465350049934) (lf 104465350049934)) (node (lf 16040714439) (lf 846775145632071692) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107217) (lf 8781650055176219508748) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 139647305891936) (lf 4362543129) (lf 4362543129)) (node (lf 122609976631447) (lf 1112510067527876678) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315284664) (lf 9445795893325266255886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 9298023790048298139676) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105785658228184424664186958) (lf 7305604282303086018568) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358756543) (lf 7305757414586021543962) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1859747) (lf 1035923581135798318) (lf 1859747) (lf 1859747)) (node (lf 8486466157489772093634) (lf 1144013269855109172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 109412288176133265261609002) (lf 8781289767206029213708) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3326221) (lf 1071978764487606314) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 140750105870396) (lf 548871)) (node (lf 11745435815) (lf 107214464090164) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 1144019866924875840) (lf 745551) (lf 745551)) (node (lf 9298240007368016167116) (lf 84671790792716) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 106507) (lf 3277151) (lf 129757271130206) (lf 106507)) (node (lf 1482931) (lf 1117002671837872200) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 1152999578523328526) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 8117261024846317568014) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 864774700667502616) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 1117024662070427760) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376104027) (lf 15838576691) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 1071938082556952596) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230797) (lf 1080971123556745246) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 8855247890182446678046) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 8117414143935113560072) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590897) (lf 120956614574106) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1597587) (lf 3424567) (lf 122058944790596) (lf 1597587)) (node (lf 3959808043) (lf 900827140340645946) (lf 3959808043) (lf 3959808043)) (node (lf 1925259) (lf 9298239993616737894484) (lf 1925259) (lf 1925259)) (node (lf 110621361574202983892762670) (lf 103363488743436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7600842271574514024582) (lf 3539303) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759956) (lf 1135023667417153620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 107760126033962) (lf 14295916741) (lf 14295916741)) (node (lf 7852433461) (lf 8117414147233648443406) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261038683667218440) (lf 1134990678310223896) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4094124085) (lf 1080947480969609240) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 7674476113383164837896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 8117504222524730900500) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777399830) (lf 963862688562855976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 1144006672785342504) (lf 565315) (lf 565315)) (node (lf 15369789637) (lf 114358336749576) (lf 15369789637) (lf 15369789637)) (node (lf 141304358904001) (lf 1071960072789655594) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1220741) (lf 3195205) (lf 120959567364166) (lf 1220741)) (node (lf 1433647) (lf 1144021520219095098) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 806221308240166920) (lf 5436465167) (lf 5436465167)) (node (lf 9372022478413690945710) (lf 9445624755439914237964) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 1144031966183538774) (lf 1564839) (lf 1564839)) (node (lf 52232641470535) (lf 936856486645727300) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089207) (lf 8117504219226196017166) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 6862999529118679597084) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135028616763703452) (lf 6936642379230459625480) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023824991) (lf 140747421515796) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 1302681) (lf 837765197531136046) (lf 1302681) (lf 1302681)) (node (lf 8412670172895966150788) (lf 9297996781644673400884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 9445795890026731372552) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 999913472794427434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 122059750096976) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1116999922857476160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 936825696293617676) (lf 16040714383) (lf 16040714383)) (node (lf 132507124990160) (lf 140746884644876) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639513) (lf 1080989267981631588) (lf 8120639513) (lf 8120639513)) (node (lf 16711868629) (lf 16577511494) (lf 16711868629) (lf 16711868629)) (node (lf 8389615707) (lf 7231817312605183361044) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025421) (lf 810734803673841694) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592315) (lf 9371846795140289593372) (lf 4362592315) (lf 4362592315)) (node (lf 140202699612375) (lf 84671522357256) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106334) (lf 7674728324857902694426) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12148088965) (lf 1116988374428614702) (lf 12148088965) (lf 12148088965)) (node (lf 8486466157489704943750) (lf 8855301948771138011194) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 6936642381429482881036) (lf 16040943843) (lf 16040943843)) (node (lf 3260687) (lf 1071986461069115434) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 8707755023276515573828) (lf 1138821)) (node (lf 15503515811) (lf 1035935128759353396) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 9298276011418640646208) (lf 1679555) (lf 1679555)) (node (lf 1135037413930598604) (lf 882782497342308364) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155211) (lf 3490145) (lf 130857722298476) (lf 1155211)) (node (lf 1482805) (lf 1144024269602144328) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9933086740) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 9445426598155821203470) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 954870333587488792) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 1144046259834699888) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255168603) (lf 15972810803) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672658419804) (lf 8117414150532183326740) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345237) (lf 1135014319085289502) (lf 14832345237) (lf 14832345237)) (node (lf 9371810785588751483038) (lf 9371846796239801221150) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 8117450172732132589576) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525313) (lf 8707863086577828479002) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 872488965) (lf 3359035) (lf 129755526299716) (lf 872488965)) (node (lf 58827831861283) (lf 102263910301754) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906513101) (lf 1080981565830070358) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735759) (lf 8117450174931155845132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1712271) (lf 3285391) (lf 1712271) (lf 1712271)) (node (lf 516135) (lf 117660831187030) (lf 516135) (lf 516135)) (node (lf 117112149942421) (lf 135803645329450) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114357) (lf 7674728318260832927758) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893321) (lf 878288799225069596) (lf 10268893321) (lf 10268893321)) (node (lf 8389107771) (lf 9371657643955939688476) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 8781280757807751200776) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 8781587009179482718228) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819095707) (lf 1035920282600914984) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 810743596881182766) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8191345235418162102280) (lf 16443547845) (lf 16443547845)) (node (lf 141303956250817) (lf 999906875724562474) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 122059079008326) (lf 1006706695)) (node (lf 3154436111) (lf 954870336271843392) (lf 3154436111) (lf 3154436111)) (node (lf 7449862223) (lf 1112497968739041288) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202577) (lf 8707800028486463782924) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 126456924258400) (lf 2023591) (lf 2023591)) (node (lf 12618104422856248573974) (lf 13154803780) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693423836756623476) (lf 8781641049076476379150) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85232590957988797898440714) (lf 1026927927893983260) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021021) (lf 9297969746852769595420) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 8117233999950018412552) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 882790193923702810) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12953297049) (lf 900827139535339566) (lf 12953297049) (lf 12953297049)) (node (lf 98530627489893313900199942) (lf 7822320306140008218676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 6936615359831718608908) (lf 7449976939) (lf 7449976939)) (node (lf 3211529) (lf 1153035862406725674) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143286557491204) (lf 3391829) (lf 129756331606096) (lf 9740205143286557491204)) (node (lf 925743) (lf 1144021520621748288) (lf 925743) (lf 925743)) (node (lf 62128917192783) (lf 12013633548) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007733) (lf 7231790287708884205582) (lf 1007733) (lf 1007733))) (node (node (lf 117110136316053) (lf 125353654517827) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 1135032463510175844) (lf 16711622837) (lf 16711622837)) (node (lf 16711868569) (lf 999913478498795600) (lf 16711868569) (lf 16711868569)) (node (lf 8255266875) (lf 84672327663636) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237020685) (lf 878307491057238046) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341807) (lf 1080949679992864796) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088606) (lf 846751500763217928) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 8707745992987516633114) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 98967322116228) (lf 1144009972192886830) (lf 98967322116228) (lf 98967322116228)) (node (lf 44535120453641) (lf 7822320312737077985344) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930661) (lf 8117234002149041668108) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277077) (lf 107764756545596) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 8191291225207982391364) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1116999922052169780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 1117002666804510792) (lf 1695939) (lf 1695939)) (node (lf 69826572574823) (lf 999876089398771724) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1206980094170578948) (lf 3391845) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11363716797751741530132) (lf 1026937272601968724) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51132995625029) (lf 1112511164086730778) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131109) (lf 936826793187688462) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 1026904287253135384) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1144050657881211000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853203) (lf 17181892736) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792886373586534460) (lf 8117450179329202356244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386137229) (lf 878297596123529256) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 864783493874843688) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 130852219371546) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 9445795923012080205892) (lf 4630618117)) (node (lf 892971) (lf 1035930178205564986) (lf 892971) (lf 892971)) (node (lf 15906611405) (lf 1135039055815114848) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452495) (lf 8781532961585907662860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1712265) (lf 3359091) (lf 1712265) (lf 1712265)) (node (lf 1515699) (lf 1035945575126450262) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 1466410) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 8781532962685419290638) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253525) (lf 810733704162213916) (lf 1253525) (lf 1253525)) (node (lf 68723839311925) (lf 756690505747988508) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861204) (lf 639585916695986184) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104127525053) (lf 8707854076080038838292) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819095695) (lf 1116985075893731368) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565910847266882) (lf 9371846805035894243374) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 61029808136231) (lf 9445723832432693313544) (lf 61029808136231) (lf 61029808136231)) (node (lf 1157564759124345024) (lf 1153029265336860714) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 130855172161606) (lf 4764852231)) (node (lf 61026049810447) (lf 107215269396544) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966989007) (lf 806222408020246540) (lf 14966989007) (lf 14966989007)) (node (lf 7584194641) (lf 120955675049996) (lf 7584194641) (lf 7584194641))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 136348770959456) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 1153029268759904324) (lf 14967038151) (lf 14967038151)) (node (lf 1693423836756623416) (lf 9445732842930482954254) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905971869) (lf 9297996768450533867548) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701855) (lf 8781316786604770230280) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985951) (lf 10335109146) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1335331) (lf 963877534318641198) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 8855392017465150701620) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960547) (lf 8117206980551277395980) (lf 7449960547) (lf 7449960547)) (node (lf 3195149) (lf 1071977664975962154) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10268778631) (lf 3424599) (lf 9445795929609149972560) (lf 10268778631)) (node (lf 532521) (lf 109964249792584) (lf 532521) (lf 532521)) (node (lf 1513271052884099144) (lf 135799215833102) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 111830139851395718072385586) (lf 81373390077966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309074) (lf 756688309610414104) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 1080990367493259366) (lf 12416524441) (lf 12416524441)) (node (lf 16711753881) (lf 1071971072536854608) (lf 16711753881) (lf 16711753881)) (node (lf 16980598971) (lf 846758097832984596) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164998020038606860) (lf 954870333990141982) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 9150666010240467468316) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 990866690986557448) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 108861986488346) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125356406489220) (lf 864790093830291508) (lf 125356406489220) (lf 125356406489220)) (node (lf 110514274869385) (lf 9371846814931498893376) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 9445399575458545303564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490073) (lf 108864268189756) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 122058407919676) (lf 90119)) (node (lf 6912532515) (lf 954870335466537012) (lf 6912532515) (lf 6912532515)) (node (lf 14027399305) (lf 1080969471202164800) (lf 14027399305) (lf 14027399305)) (node (lf 132507057823949) (lf 7674539165976971395084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490266249) (lf 3277149) (lf 130856648556636) (lf 13490266249)) (node (lf 483379) (lf 1080973871060746312) (lf 483379) (lf 483379)) (node (lf 1080978823360118984) (lf 16577052686) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056439) (lf 6936669404126758780942) (lf 2056439) (lf 2056439))) (node (node (lf 2080579607) (lf 878300893584719896) (lf 2080579607) (lf 2080579607)) (node (lf 33539064422427) (lf 1144040758518464614) (lf 33539064422427) (lf 33539064422427)) (node (lf 136353804779672) (lf 14899142750) (lf 136353804779672) (lf 136353804779672)) (node (lf 16846119099) (lf 999880487445282836) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 1026927928028200990) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114341567) (lf 9372080982320913285148) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088922192) (lf 1152996279987814408) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70927023743073) (lf 8781587012478017601562) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335435) (lf 3522869) (lf 120959433146436) (lf 1335435)) (node (lf 11342766217) (lf 864793392365174842) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 9372081006510169096264) (lf 1925315) (lf 1925315)) (node (lf 110620845065368920025317422) (lf 7231970430594467725324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105864873598986) (lf 3424615) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443220149) (lf 1117009265149542484) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262509879316) (lf 103366105989162) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566517) (lf 1152999578522697742) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261021641035644936) (lf 1080971123154092056) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575931) (lf 7379562404179991855128) (lf 4362575931) (lf 4362575931)) (node (lf 14967070875) (lf 6936606350433440595976) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180221) (lf 108861583835156) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1302559) (lf 900812293779554344) (lf 1302559) (lf 1302559)) (node (lf 17248559289) (lf 1080956277062631464) (lf 17248559289) (lf 17248559289)) (node (lf 1603345246266892356) (lf 8707754990291166740488) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 141304359002305) (lf 990895278289027114) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 8781587036667273412678) (lf 10000375941)) (node (lf 892989) (lf 1135009370007896122) (lf 892989) (lf 892989)) (node (lf 5436465223) (lf 9298276037806919712880) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 108861046964236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 1135024763170685014) (lf 1564851) (lf 1564851)) (node (lf 134704470204565) (lf 1112511166368432188) (lf 134704470204565) (lf 134704470204565)) (node (lf 974951) (lf 8707754993589701623822) (lf 974951) (lf 974951))) (node (node (lf 1253513) (lf 900805696709787676) (lf 1253513) (lf 1253513)) (node (lf 8389107765) (lf 783712103512260636) (lf 8389107765) (lf 8389107765)) (node (lf 139103053717661) (lf 9445372551661757775880) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 9445732846229017837588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140077751713934) (lf 1144021519011135528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 9372026949020989390894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 130851011411976) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227907) (lf 1071965570347876394) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3342667) (lf 8707854109065387671632) (lf 10134610055)) (node (lf 130854635823270) (lf 1080969473014235200) (lf 130854635823270) (lf 130854635823270)) (node (lf 13893165199) (lf 1112497969007476748) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363537) (lf 9445732841830971326476) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 139651063988320) (lf 8120705081) (lf 8120705081)) (node (lf 118211661586583) (lf 1112511167039520838) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 9445804900524521013262) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 756691608145297438) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135011022429913244) (lf 8855337961075482624028) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 105784551419033653416149022) (lf 7674539163777948139528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 8191201130125690634266) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12148088995) (lf 1035935128356700206) (lf 12148088995) (lf 12148088995)) (node (lf 7896134315035445444742) (lf 9298239976024551850036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 9445372553860781031436) (lf 16040960235) (lf 16040960235)) (node (lf 3162383) (lf 15838576682) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3391779) (lf 7674737355146901635140) (lf 548883)) (node (lf 11342766215) (lf 1026919680415924276) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 9150666030031676768320) (lf 876635) (lf 876635)) (node (lf 1135039063399416036) (lf 8781343810401557757964) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 122891) (lf 3318163) (lf 130856782774366) (lf 122891)) (node (lf 1532083) (lf 1135017066589290568) (lf 1532083) (lf 1532083)) (node (lf 14698586323) (lf 98416223141908) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 84671925010446) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 1135039056821846128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869907) (lf 15839158380) (lf 6241869907) (lf 6241869907)) (node (lf 70926889492541) (lf 1153002877057581076) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719730843) (lf 1116979578335592478) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 7379535385880762466334) (lf 12819226783) (lf 12819226783)) (node (lf 7181475939) (lf 103363220307976) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590881) (lf 8707854079378573721626) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597603) (lf 3473719) (lf 8707863109667572662340) (lf 1597603)) (node (lf 3959775267) (lf 954870335869190202) (lf 3959775267) (lf 3959775267)) (node (lf 8634058124478226382986) (lf 9372026969911710318676) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735787) (lf 8781496932788888633356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171597) (lf 3441003) (lf 1171597) (lf 1171597)) (node (lf 466983) (lf 1144030862913814612) (lf 466983) (lf 466983)) (node (lf 14295916693) (lf 135802974158890) (lf 14295916693) (lf 14295916693)) (node (lf 16980582645) (lf 103363622961166) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038683667202056) (lf 1135014318682636312) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 33539064504349) (lf 9372026936926361485336) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 8117197971152999383048) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 8191291198819703324692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960982613777367054) (lf 92368305651752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 9372026945722454507560) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 8707800026287440527368) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751857) (lf 891820483057057834) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 8707854103567829532742) (lf 13221666949)) (node (lf 3154468903) (lf 900825487919087680) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 98415417835528) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 8117504218126684389388) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 1564823) (lf 125353654517856) (lf 1564823) (lf 1564823)) (node (lf 52232641372183) (lf 999906881429028932) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 114358739402766) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 85771235885084) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472891) (lf 7084360458003596869660) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616763637916) (lf 7231790284410349322248) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70927023726687) (lf 8781713109969049321492) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12953313433) (lf 864786795295408174) (lf 12953313433) (lf 12953313433)) (node (lf 1630279) (lf 864790090944610356) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 5460875833932270125068) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 13959299114) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3260753) (lf 8707863116264642429008) (lf 13356032135)) (node (lf 1071961176664227982) (lf 1135012668542779456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125265038) (lf 1112503466565697548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 5682263785514463297550) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 99516339658901) (lf 3309953) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 1117018061242564708) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 1112519963132674118) (lf 14430150809) (lf 14430150809)) (node (lf 8389615675) (lf 7674539170375017906196) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 878300893987373086) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592303) (lf 963856088607408156) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 8707556831907562078216) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106302) (lf 8117450182627737239578) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15369412777) (lf 1116999921649516590) (lf 15369412777) (lf 15369412777)) (node (lf 1646665) (lf 9298023806540972556346) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 7231790286609372577804) (lf 16846282987) (lf 16846282987)) (node (lf 3293455) (lf 1153051255569743914) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8781541999571487998020) (lf 1204357)) (node (lf 11745419399) (lf 1080962875944468532) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 9372062987713613070400) (lf 1794253) (lf 1794253)) (node (lf 1135039063399366860) (lf 891789696731267084) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1171595) (lf 3514795) (lf 140753327095916) (lf 1171595)) (node (lf 11363464596172608782356) (lf 963886881576763476) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14698569875) (lf 16577101844) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 846754799298101262) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 14429642899) (lf 14429642899)) (node (lf 138001528610971) (lf 1135043454868357240) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087579) (lf 16577839214) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419772) (lf 103364025614356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684861581) (lf 1144001176099864606) (lf 12684861581) (lf 12684861581)) (node (lf 1581121) (lf 1080950779504492574) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 8191237149027105013768) (lf 15772475619) (lf 15772475619)) (node (lf 70926889394241) (lf 8781650062872800903194) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 130855037943876) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 107214866743354) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738501) (lf 1080989262411497568) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735727) (lf 8191237151226128269324) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155209) (lf 3309935) (lf 1155209) (lf 1155209)) (node (lf 516119) (lf 1026938372113596502) (lf 516119) (lf 516119)) (node (lf 14832804037) (lf 120958292295722) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 8117450176030667472910) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253527) (lf 756690508633669660) (lf 1253527) (lf 1253527)) (node (lf 68723570860061) (lf 6862945485923151052828) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 9445363544462503018504) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 9445669795834234535956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966579355) (lf 1035935127954047016) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 864786792409727022) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260036) (lf 120955406614536) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1157564759124410608) (lf 13153894442) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 8781650087062056714310) (lf 2617319431)) (node (lf 7449468967) (lf 963875882702389312) (lf 7449468967) (lf 7449468967)) (node (lf 6375989263) (lf 16577003528) (lf 6375989263) (lf 6375989263)) (node (lf 8657969263) (lf 8781587004781436207116) (lf 8657969263) (lf 8657969263))) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361316282518) (lf 131950724382816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038163) (lf 16577495108) (lf 14967038163) (lf 14967038163)) (node (lf 13872528070710259515448) (lf 9445723835731228196878) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102815008792731) (lf 1035935127148740636) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138589) (lf 7084387479601361141788) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690001999) (lf 8191020976244990836744) (lf 53332690001999) (lf 53332690001999)) (node (lf 115457138711704186634616894) (lf 936833390257455130) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1581213) (lf 954858787842981934) (lf 1581213) (lf 1581213)) (node (lf 98531217785703672605851654) (lf 900818887963639860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742819) (lf 7231763265011608305676) (lf 7315742819) (lf 7315742819)) (node (lf 3227913) (lf 999920069864292394) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 130855843250256) (lf 9740205152082650513412)) (node (lf 4362461225) (lf 954873085252239432) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192777) (lf 9396215820) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 7305577264003856629774) (lf 958547) (lf 958547))) (node (node (lf 117110136348821) (lf 702645114081869848) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 1144039659006836836) (lf 12953526441) (lf 12953526441)) (node (lf 16711852233) (lf 13960110160) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 8707556838504631844884) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569877) (lf 900806796221415454) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341791) (lf 1116978477548699676) (lf 4228341791) (lf 4228341791)) (node (lf 1144036915530023070) (lf 882780298319052808) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 2105473) (lf 8781532969282489057306) (lf 2105473) (lf 2105473))) (node (node (lf 125356406538402) (lf 1144021519413788718) (lf 125356406538402) (lf 125356406538402)) (node (lf 44535120437257) (lf 900825485033406528) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 8191020978444014092300) (lf 7584194661) (lf 7584194661)) (node (lf 3375385) (lf 8781532987974186729532) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 114362363281476) (lf 1204359)) (node (lf 1384489) (lf 1135006071473012788) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 1135017065582428232) (lf 1794255) (lf 1794255)) (node (lf 62129856897071) (lf 9395585036) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918820095354028164) (lf 3457381) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12685090997) (lf 1026937276360065108) (lf 12685090997) (lf 12685090997)) (node (lf 64327672045637) (lf 12013748250) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 990869989521440782) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 1026927927625547800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 1144052853146370172) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846135515) (lf 1153057310131617900) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768237) (lf 107762072190996) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572181645) (lf 810740301231980584) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575613) (lf 9150449844055423057960) (lf 12953575613) (lf 12953575613)) (node (lf 59930162520133) (lf 7674737322161552801800) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926084087873) (lf 140747824168986) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8117504250012521594950) (lf 4630683653)) (node (lf 4093992973) (lf 1035935129162006586) (lf 4093992973) (lf 4093992973)) (node (lf 14832738445) (lf 1144046255204073568) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 9445615748240659480588) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114358739894408) (lf 3391859) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564857) (lf 1080981567642140758) (lf 1564857) (lf 1564857)) (node (lf 14295802005) (lf 135805524607018) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 9445615749340171108366) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 878300893853155356) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575901) (lf 9150341751067296202780) (lf 4362575901) (lf 4362575901)) (node (lf 12839366271999406669852) (lf 6936615357632695353352) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 8781641052375011262484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966579343) (lf 1116999921246863400) (lf 14966579343) (lf 14966579343)) (node (lf 11953868501719538221060) (lf 1080959575597514798) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400242012121219110) (lf 122054918258696) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 1157564758855909568) (lf 936857579513495594) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 140750776959046) (lf 9597689991)) (node (lf 61027123585039) (lf 1026926277485690944) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040730831) (lf 806229005090111500) (lf 16040730831) (lf 16040730831)) (node (lf 8657969233) (lf 8781641047976964751372) (lf 8657969233) (lf 8657969233))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 136352529055840) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 1153057307447263300) (lf 14967038103) (lf 14967038103)) (node (lf 17249018101) (lf 129751902421006) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618172539944263818) (lf 1116999920441557020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864795044787683484) (lf 7379562406379015110684) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 69825364451415) (lf 9445399573259522048008) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358985919) (lf 1062934181702877210) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 2886000675) (lf 95666840535086) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497927) (lf 1080962874132398132) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255299691) (lf 8190993956846249820172) (lf 8255299691) (lf 8255299691)) (node (lf 3244301) (lf 1153042459476590634) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520455) (lf 3473751) (lf 122060555403356) (lf 11342520455)) (node (lf 925737) (lf 1026930675532202056) (lf 925737) (lf 925737)) (node (lf 1513271053890756686) (lf 936847138313863182) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056437) (lf 8707529813608332689422) (lf 2056437) (lf 2056437))) (node (node (lf 7822230218758660702340) (lf 878294296514854936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 1117019160754192486) (lf 16711622825) (lf 16711622825)) (node (lf 136353804878024) (lf 14764703795) (lf 136353804878024) (lf 136353804878024)) (node (lf 17114816747) (lf 882786895388819476) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361557) (lf 963877533244899358) (lf 10537361557) (lf 10537361557)) (node (lf 8523341855) (lf 9298239962830412316700) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329693) (lf 999873890375516168) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 8781541976481743814682) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125356406538372) (lf 878307492533633076) (lf 125356406538372) (lf 125356406538372)) (node (lf 14027399367) (lf 954868680561950784) (lf 14027399367) (lf 14027399367)) (node (lf 132507057873125) (lf 693631311247785996) (lf 132507057873125) (lf 132507057873125)) (node (lf 3522841) (lf 8781541995173441486908) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 129754989428796) (lf 155655)) (node (lf 6912598055) (lf 963869285632622644) (lf 6912598055) (lf 6912598055)) (node (lf 936859236700815496) (lf 1116998268757999680) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091597) (lf 8117261023746805940236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7379454317793297612932) (lf 3342685) (lf 140752253354076) (lf 7379454317793297612932)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 1062927584633184270) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7231817309306648477710) (lf 2023635) (lf 2023635))) (node (node (lf 5838675991) (lf 837753102903230488) (lf 5838675991) (lf 5838675991)) (node (lf 34638576050203) (lf 1144040762276560998) (lf 34638576050203) (lf 34638576050203)) (node (lf 136353670561944) (lf 16577708126) (lf 136353670561944) (lf 136353670561944)) (node (lf 9372081034554964132026) (lf 9932455956) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186389) (lf 1035914785042776094) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325103) (lf 8855220868584682405918) (lf 12819325103) (lf 12819325103)) (node (lf 1585337444088905808) (lf 7231970428395444469768) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70927023743041) (lf 9445669799132769419290) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597579) (lf 3359031) (lf 8707854102468317904964) (lf 1597579)) (node (lf 12416524425) (lf 878307492936286266) (lf 12416524425) (lf 12416524425)) (node (lf 1925339) (lf 1080980466318442580) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567638062) (lf 7305757406889440149516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11745222791) (lf 3457383) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 1117009268907638868) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308434414017740820) (lf 135802302988330) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 7231970431693979353102) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261038683667218452) (lf 1116976279800709144) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738222026781) (lf 864774697781821464) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 7231754255613330292744) (lf 14698569883) (lf 14698569883)) (node (lf 139105067049149) (lf 8781541973183208931348) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915343) (lf 900827139132686376) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027620231151800) (lf 1116985074618466344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497681093) (lf 9445624753240890982408) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358969585) (lf 12616957994) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1155205) (lf 3547567) (lf 9445669823322025230406) (lf 1155205)) (node (lf 892941) (lf 1135014320964337722) (lf 892941) (lf 892941)) (node (lf 6376005711) (lf 9372063014101892137072) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 8707754992490189996044) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 1466535) (lf 1135024766928781398) (lf 1466535) (lf 1466535)) (node (lf 9003002017000365523092) (lf 12617932860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974935) (lf 8781541969884674048014) (lf 974935) (lf 974935))) (node (node (lf 1515673) (lf 900827138327379996) (lf 1515673) (lf 1515673)) (node (lf 68723570810909) (lf 9150368772665060474908) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703500) (lf 5682263782215928414216) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445872510601273245884) (lf 129752305074196) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302685) (lf 810743599766863918) (lf 1302685) (lf 1302685)) (node (lf 7822338331541218279556) (lf 7084387492795500675124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 140746616209416) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326211) (lf 1153030364848504874) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 8781641085360360095824) (lf 11208351879)) (node (lf 130853629116558) (lf 1080971125838446656) (lf 130853629116558) (lf 130853629116558)) (node (lf 16040845519) (lf 936825693676134412) (lf 16040845519) (lf 16040845519)) (node (lf 141303419347153) (lf 129751768203276) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 1035953271707844708) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 13289021510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 693635709294297108) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025429) (lf 783713205909569566) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898681500) (lf 9150485866255372320796) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 105785658228184424664121374) (lf 8117261021547782684680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824383) (lf 103364428267546) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15369314467) (lf 1080959575597277230) (lf 15369314467) (lf 15369314467)) (node (lf 8486430125394151096454) (lf 9372026952319524274228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 5682263784414951669772) (lf 15906726115) (lf 15906726115)) (node (lf 3211535) (lf 15972810794) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457315) (lf 8117459212916736180292) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1026927929504596020) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063621130) (lf 9298239982621621616704) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1080994218402152652) (lf 9445426597056309575692) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 221195) (lf 3342687) (lf 140752387571806) (lf 221195)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 936847138716516372) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 8707556835206096961550) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 900803497686532120) (lf 10268893319) (lf 10268893319)) (node (lf 105016045559963) (lf 1135039060579942512) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255152219) (lf 15838666860) (lf 8255152219) (lf 8255152219)) (node (lf 70926889361469) (lf 7231970434992514236436) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10537312397) (lf 1116999920575774750) (lf 10537312397) (lf 10537312397)) (node (lf 17114325167) (lf 7379562407478526738462) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 8781496930589865377800) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590849) (lf 8781641055673546145818) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 8781650085962545086532) (lf 7158066364012550996100)) (node (lf 7181131819) (lf 963872584167505978) (lf 7181131819) (lf 7181131819)) (node (lf 14027432133) (lf 9298276022413756923988) (lf 14027432133) (lf 14027432133)) (node (lf 140203907735783) (lf 7305793435686459179020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171593) (lf 3178861) (lf 1171593) (lf 1171593)) (node (lf 466967) (lf 1144030866671910996) (lf 466967) (lf 466967)) (node (lf 121510330785989) (lf 114361222430762) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 8781496933888400261134) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 1143997877564981272) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 7895918118056491204636) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 8190984947447971807240) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 114359142055956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671579287) (lf 107213658783784) (lf 10671579287) (lf 10671579287)) (node (lf 1614019) (lf 9298275998224501112872) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 8781587002582412951560) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751809) (lf 936856480001851434) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1613957) (lf 3260741) (lf 8781641079862801956934) (lf 1613957)) (node (lf 3154468879) (lf 900827140743299136) (lf 3154468879) (lf 3154468879)) (node (lf 7449731143) (lf 1112496869227397128) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946257) (lf 8191291194421656813580) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 125357412614240) (lf 2023615) (lf 2023615)) (node (lf 12618104422856248672278) (lf 1112511166905303108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 120955809267726) (lf 2023639) (lf 2023639))) (node (node (lf 50031738740763) (lf 107212853477404) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399665309) (lf 7379508363183486566428) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298154428528259072156) (lf 7305577260705321746440) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023595583) (lf 9445795896623801139220) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 1581215) (lf 878307492130979886) (lf 1581215) (lf 1581215)) (node (lf 56630687899719) (lf 8855301945472603127860) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 5682236762817187397644) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 1062963868517138474) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3293521) (lf 8781650092559614853200) (lf 1122313)) (node (lf 385065) (lf 1135014321366990912) (lf 385065) (lf 385065)) (node (lf 1712209) (lf 999897532962947084) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 666610812995141646) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 117108525703317) (lf 107214463729675) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 1117018065000661092) (lf 12416622761) (lf 12416622761)) (node (lf 16711868617) (lf 1153057307581481030) (lf 16711868617) (lf 16711868617)) (node (lf 8523833435) (lf 8117261028144852451348) (lf 8523833435) (lf 8523833435))) (node (node (lf 51131384569883) (lf 878304192522305566) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592287) (lf 9371909845535072895004) (lf 4362592287) (lf 4362592287)) (node (lf 1144036915530088654) (lf 8781343808202534502408) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099733975230) (lf 8191237158922709663770) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369314437) (lf 1135002772938129454) (lf 15369314437) (lf 15369314437)) (node (lf 44535120453701) (lf 9371846811632964010042) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7305577262904345001996) (lf 1941613) (lf 1941613)) (node (lf 3326223) (lf 7305793462074738245692) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 9445624786226239815748) (lf 1335429)) (node (lf 15503581351) (lf 1080971125033140276) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 9372081002112122585152) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 936825693676060684) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 3539297) (lf 140753461313646) (lf 1269899)) (node (lf 11363716799950966136882) (lf 116557561462868) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8043744303020015894674) (lf 1153019920830693396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 882783596853936142) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 83572212629528) (lf 10671546503) (lf 10671546503)) (node (lf 855787295844221082) (lf 1135043458626453624) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107586587) (lf 17180917811) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792889672658288700) (lf 8781496937186935144468) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 1144021518340046878) (lf 14832345229) (lf 14832345229)) (node (lf 8657575997) (lf 783718700582027304) (lf 8657575997) (lf 8657575997)) (node (lf 15504007331) (lf 107761266884616) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089889) (lf 9445732849527552720922) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 140750642741316) (lf 4630585349)) (node (lf 499755) (lf 1026922978950807610) (lf 499755) (lf 499755)) (node (lf 15906480325) (lf 1080990361923141728) (lf 15906480325) (lf 15906480325)) (node (lf 131407411994799) (lf 107761535320076) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026907785) (lf 3457393) (lf 14026907785) (lf 14026907785)) (node (lf 319511) (lf 1026938375871692886) (lf 319511) (lf 319511)) (node (lf 16443482325) (lf 135804584968234) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 8191237152325639897102) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876937) (lf 878294296783290396) (lf 10268876937) (lf 10268876937)) (node (lf 4362575925) (lf 7084306414808068325404) (lf 4362575925) (lf 4362575925)) (node (lf 68725987057693) (lf 5460875831733246869512) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 8191345242015231868948) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546511) (lf 1080956278874701864) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8707854069482969071624) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700928) (lf 1062957271447273514) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 9445732873716808532038) (lf 4764803079)) (node (lf 4228243471) (lf 963877535526600768) (lf 4228243471) (lf 4228243471)) (node (lf 7449731087) (lf 1153019920025387016) (lf 7449731087) (lf 7449731087)) (node (lf 7584211025) (lf 9445669791436188024844) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 131948912312387) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 1062957276212330564) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 122055320911886) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102814874558611) (lf 1080949681804935196) (lf 102814874558611) (lf 102814874558611)) (node (lf 139101174472885) (lf 837755299040804892) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701911) (lf 81372987424776) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711701987074490430) (lf 990876586591207450) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1581209) (lf 954870335063883822) (lf 1581209) (lf 1581209)) (node (lf 98531217821735768159698950) (lf 9298059832039456702516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255283307) (lf 7305550241306580729868) (lf 8255283307) (lf 8255283307)) (node (lf 3326217) (lf 14764703786) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152083657170950) (lf 3359063) (lf 140751448047696) (lf 9740205152083657170950)) (node (lf 7583686697) (lf 963880284506996808) (lf 7583686697) (lf 7583686697)) (node (lf 12396716473473078771784) (lf 16577036300) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1007715) (lf 8117234003248553295886) (lf 1007715) (lf 1007715))) (node (node (lf 6641530511650192507012) (lf 878287699444989976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 1144039662764933220) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 16577593424) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 8781343814799604269076) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 900827138461597726) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341883) (lf 1134992876326617116) (lf 8523341883) (lf 8523341883)) (node (lf 1144036915261587614) (lf 891787497708011528) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70927023841401) (lf 9445615755937240875034) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125355601182852) (lf 837768496066019380) (lf 125355601182852) (lf 125355601182852)) (node (lf 114912455614661) (lf 8855337980866691924032) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389533805) (lf 81373255860236) (lf 8389533805) (lf 8389533805)) (node (lf 3408153) (lf 9445615774628938547260) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 8707800059272789360708) (lf 1335431)) (node (lf 2751782921) (lf 1135014320561684532) (lf 2751782921) (lf 2751782921)) (node (lf 1925327) (lf 1144024264971386952) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 1062926485121482764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 3539301) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1035944475614822484) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 16577151002) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 9529802766) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1035911486507892760) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 1144052856904466556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853147) (lf 5460866824533992112136) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768221) (lf 8707745989688981749780) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730837) (lf 837761898996252712) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559295) (lf 9371810772940340330536) (lf 17248559295) (lf 17248559295)) (node (lf 64328745918533) (lf 8117459179931387346952) (lf 64328745918533) (lf 64328745918533)) (node (lf 116061638510497148122693696) (lf 8781713113267584204826) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 8191291226307494019142) (lf 10000343173)) (node (lf 7315365931) (lf 1080971125435793466) (lf 7315365931) (lf 7315365931)) (node (lf 15906480269) (lf 1135043453861691488) (lf 15906480269) (lf 15906480269)) (node (lf 140203773255855) (lf 7674737324360576057356) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 1515687) (lf 1080981571400237142) (lf 1515687) (lf 1515687)) (node (lf 16443416725) (lf 130849870561322) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 7674737325460087685134) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 878304192388087836) (lf 10268876937) (lf 10268876937)) (node (lf 8389140541) (lf 9297915703657241051164) (lf 8389140541) (lf 8389140541)) (node (lf 12839492374438441861148) (lf 7231763262812585050120) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131196) (lf 9445723839029763080212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966841503) (lf 1134999474403246120) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 1116988373153349678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400238163494748198) (lf 8707863076682223829000) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 1157563659344281792) (lf 990900775847247914) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 8781713137456840015942) (lf 10134560903)) (node (lf 131403384938639) (lf 1026927930309902400) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448463) (lf 98415686270988) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161132323242064) (lf 9445723834631716569100) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 46731190509573) (lf 3441021) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120639541) (lf 138547794247776) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 936857586157355078) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 130851414065166) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730676) (lf 864776896805077020) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 52232909938719) (lf 693629112224530440) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358887647) (lf 1153006175592464410) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10699552943005631823907) (lf 107214061436974) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 127008023109831) (lf 1116991671688233012) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960491) (lf 78074720927756) (lf 7449960491) (lf 7449960491)) (node (lf 3260685) (lf 14898937898) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13490004103) (lf 3490135) (lf 8707863122861712195676) (lf 13490004103)) (node (lf 925761) (lf 1026930679290298440) (lf 925761) (lf 925761)) (node (lf 1513271053890756680) (lf 990890333842407438) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007267) (lf 8781316789903305113614) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957683957892) (lf 783709907374686232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 1117019164512288870) (lf 16711622809) (lf 16711622809)) (node (lf 117661972889752) (lf 14765416540) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114816731) (lf 891794094777778196) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361549) (lf 86870747512862) (lf 10537361549) (lf 10537361549)) (node (lf 12953575611) (lf 9372026939125384740892) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329681) (lf 9127149576) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808625) (lf 8117504225823265783834) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1368103) (lf 900818890849321012) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8855392024062220468288) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 6936669403027247153164) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162395) (lf 114361826410556) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p38672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c00d8013010e261c36486e305e60bfc011801301fa25e45048a97122e26ac53c49798d921b8c17f84ff05e60be416082bd012e02544c8897913f6240c3c48105144244344b549798026008c36486e305e60bfc07e82f912f229444858a4d135703744d549798026008c36486e305e60bfc07e82c1057a025c04a8789149204144d98979221a2ab2524c7890f3a0bfc15e86c911ff248c49786f50eda18d413a88fe9143239445049b3820a03744d989ab152126ce37a876f0ada26ac4ba49918046004c07e84290832025c04a892b0a8e04145038a2f01ba26cc53689910f1207142b68b1c93671e5429989b3149928be554879514a1281e50e879513f5276601286b30026275635781f8936701c46a949a9804a006c3b6876f0c6a18bc26e91128ff71b2426982bd05f21fec4c3c4eb123f2954558879d0f2a1e2455e8ac515921bd43b6863504ea27623fdc4d3123e0be415e86c90ff6294454b879d0f2a1e245508aa9155a1bd43b6863504ea275248fc2f305fe0be416b82bd05761b2404b890313f6281c27789ff141201c43ce87950f12285450e8a2102561bd43fa831f0eda1f3c4fb86350c5e209c142836b138e284410089078d8a0ae23fdc02300260bcc17f80fd0ff61b1448f80dd19251fee17c82bf057a134c04a89870ff6295451789a90402276413686310c7a2af43c38ac88ff7134c483891f01ba008c00982f305fe03f417c801b09de021c4d9801300360bfc277808709a6261c483891f01ba1aac01182f301fa0b5c16082bf057a1b242108097012a009c3fd868b0b96172487281c514921e743ca8a290dea18bc5864a4994f2430c4bf4a298f2a1e243e586fb1639261e483802300260bcc17f80fd05820af404b8095145207144c347fb857a0aec04b831f09a6241c48f80dd0d560b5c15f809515721f2c5718a330f0e26a456a820113ba18c413647cb85061e24524812706461fec14c87cb10452ae615e82bb00260bcc36f86c9004a1dbc26a86951503164c0fc491f85fe0be415e86c91216247c4ddc91712561e743c48923125e1bd4317876c920f008c00982f305fe03f417c82bd0576025c10189bb1352241c517c2bd0576025c517831f0e021bec564877d1589261e00d8013123e2ae44c380dd09de021c54090c380e2446a514c02300260bcc17f80fd003628a448f8ab901ba13bc04389ab150128a6011801305e60bfc07e82f9057a0aec04b8203137626a486189079452241c49586fb063d28a606e8a28a1870af415d84290842025c517831f0e0215ba514c2ff057a0aec04b801b002613bc04389ab14f228a43c4831f0e022a424ddc2ff05f2006c0098a55121613bc06e8087136729344d5c0711aad26a6355828305ae0dac19182b9104e1f3c40d829689a7025c4dd86c9224e26dc4d6912d1342441c3c486ad13861b8c37a82bb057a0b5c17f82f30ede1db418f88fb133a154c31a862f133e0a0c4cc89b306d61b1410384d3135613ac2b689a912ca037408289a5824e20be15c90c30fe9134e3628107057220bc3e5887f2162134c4d483cf09ea2692896c9ad224e26dc3648097004a006c17c86e30cfa1a0c34b86af0d5a1ac435989b1137e26a44ce877b0506270c1c2876f0eda0c7c2a986350c5e267c4d9821b0dda1b142c582d5020613744d5912b890e21e643c90b0a2531fe44668840a24f26b4364879d0f2226844df82f913e71ab437148b7917222da4cac09712c226544f98a49224b05341988f5184563d42347c68f05a94486011801b09ba4482891c2d509aa44860dc811ca23f1bd434a511d885210840e68570a237025c04a8d371aaa069c6a35119828a021a88bca690f3a2b6a88ac11d05a9444e10d82d4a2231f2c3fd510f962a43c4520510d8ada0712885cadb0852108453490dd0f2a1b2c88550ad851a42b2885cb150dea1dac3b683910ae1442614686cb0e021a52883c9bf13421e544d6492b922e24ac3ca890aa20b04fc0435103962a2c643be8a68a20308ac87fc6ed06170a1418550ad8e0242b287ec795162943ee04a8093028a02f287cc8a111ca1fd287bc8e510ed09a637a876c84cf099c1658268a1eb078410d47f391661fca879c51f02b51d1e0d981af02be0a3418c868505a91d0e3a3867d0e8543c614686fb063943be1468316973f1b3410985970b912e765cf8b9b0f022e72876cc0b187a1e646204c45981a31143be8c46a1d7064c2618548a1d31aec2da50e785f608a2872c4db07c92136462884ca1c70bd411490e185960e9a852c0492149437e466882a87cf0ec41f350dd96322b6c3c48a68a1b71f7c86cc8b31109435e2f2842ca1ab04dc07b50d38a421a52868c6630bca183a40ac8d71029433e12c80a2a19b149421650cb88ba1912051c08d0145432626788798cf621e4863c8dd1179214e46a8852a18b0ae440d90c391ca209a860c05b014542fe3ec90bd91aa1f92099c13305a942ee46a87fea173200446b87e6a16f0abc15a839aa16b14cc35187169127225444950b386d60a141158325061542c624384cea15f1b3410782d4a15b0e2c18f50ab87161c0418d50a988d602aa853c1e703de00ba852c4390791173e10b85cea147083c2e4411189ce044428350a1841e0f6c2e5509f8b16168284ec2d905060cdc14b509b8b1616f2369c6c10da52c8e16c82e31645) (ReplayFast.packedGroup 6 0x24aa548c419004e004c30186630796101a495ca69222e4374885892b1611292618484d306e629244ad81d504f629a2546c4e915112a160e48a849493249c50c82db02c603645248295103a1f243fb8127020e0414560898d039e2a1686e8a078722281a14ac32105b60a0c14a4a4992b6286404b8a49068e0cb48874a4992b6286404b80930046004c49380f701b237ac501cee902da3c4a1b9c309012e024c501895b14920dcc0d1835b06aa2c54534879515b50dce52483091406256c1b9828b0852106401280130332151c35c82ab05da445c86e8b0915031bd44dd873e94930c24501895b03260c24501895b032207545244a798d721d02524cadb14d243743ca8b150d721bd43a04a2f8f9a2112501c3730046004c0b18a03145304ec07c4a0382c60dcc21484190a920c241b98a03154928460b28e589357152429a89aa940726ac29a8ada9367256c20c8aa508522c542a785391357025c0498f391f16059472d49a98b2616d2483d12902551fe646687f88ff70dfc18b43738612134c56d89b3161226ac560837314d243743ca8b150dea241c1c787fa920f1b3c495876c86e7134c18489ab158213b449382e709d22a2403886cf13662c2456d86bf05160bb45018b150ef62c641c289a90e022904503898d020a04ac3fa87cf104e241c3b8862f0c6a2bf44f586c506e5241e3808a41140e26341ba82850d161b3c26d84dd0eca171c16a8afd03fe241a503c097012a04648864a0385da1afc14580250026280a4d5c30913662c2456d828b0852108404b84c913560b3c34286cb063e15bc58c90dd14821dec2ab8b15196e326c1ab8305198926ce56d86bf05161e443c29117162a2c6417683570dea0aac25c874093570c2456d86bf0516134c012801313560bb44d98b190ef62c54501c357055612e44eac7431377180c0fb49b38d8e1afc04a83851366249c08389d50eda1c04520837304ce27aa1b9c28505ce0bb4145820106e60ae441388290f9e1f243fa883513760aac4f1c0d3024d275631a826f13d526ee1b9832106ae440458a49b3870a0bb426486bf05161084013801b01e613dc88e82ab15120f943b8834b0c5e18d45208afd13d608ac1e78fc09357132453490dd221624ae31a87fb84ea27aa184c4d30842009c00d80130d921fec264830911fe24ac27a84f90d620f944ff8903010e1b8c5048071057e0be44d589fb14221e743c485cd142a18bc510492b91fe0c243fd86c909a6282449586af0dc60be44fd8a070f3a1e2450a8a210c061bd439e89230e7d24ae47f8a091406132401380230852125c364842b004a283449584fb1206041c4d986e305760af417c89fb140e1e743c48a1514421bd434a876d0c5e16624d9c6c70d9219f43568a07143a1e443bd8a1514420e143b6876f0c2e18bc2a98a112162080c84d892f90fa229e45c88a6925723fc50680270832004c1e58a0914061b2421484ff13fe0bfc1dc86e30d5a28742a389178a664092485c6c90d5e293415f86e291ff1b2435982f30dc50c26012829300261b2418489d50dc522ee4ec812689a323743fb430989a60b6c14987fb0d8e1b240118013057a0be436f82ff11fe13d407e830914a2296448580dd020e134453888bb0dea1dbc2a990b110ef21dc3e787f5024d22ee5288a59085210642a38a6d0a663ce2268c4c9085210843a485570ade3d02184c4c9004e008c214849700260a4c07e82c1057a0aec3638917020e134454b84870d560374184868b117628cc37d910915be1df457148bb8d560b6c14186c7012e025419182991cf63bcc40d87cf10ee42c42a981a7038a25fa184c2db0506025c18f86951466162419182991e0e3bcc40d83090f971f3c45d867a89a3041c15f82bd05760b6c36384c9012e1e743c4892b09a20c7c3e58aa1155a18bc4c847cb820e1b1c35580dd024e1f2c3fa876f0f9e154c43b90b089a3041c363868b1366172c24380dd079a049c26890f70fe924ae3c48027004610a424b82db12561a2c4d986ab01ba24bc8848a28936728bc37a8aac925f1e5416d82830d56037409387cb0fea1bd43e78b01148a209c10189e2925710843c4842905b6025c18f892b0ae21dbc4d9492b8f2a0a4c4958a45145e0c8c06e81c706c23c52495c429083224ac3a081c70a9124ae0e3835c924710a420c8a48922f009c0118429092e10ac20c80251256245c4dd879d0f12248c49786f50d2a1664301873d0e7e29260cc854893c70dac15c49d9930e1fda4d9caad0d5603743e54991857e0af43b6868b0b9123fe17f82f9057e0af414987fb0d8e132436484d30842009c012801b0026021c1f288ff020e264403889ab1366276453049b380e2108400d802707ca0afc4f189b3149229345688789160929362c985ca94930a4c51dc025002607e24f1c4210832009c009848513c61e745688da31b56172c1f785930792365a4f1c293004a004c57c89d99502172a4d9c2bf057a0aec16d8283012e26cc568879502562c043fa86f50f9e0c7c3b68827147618d41b589e304020ae24d9c62f0b9926ae1e78da29323293453c87950f3a1e245468a8515221bd43b6863504ea274247fc90b1256245c3ce878911fd261e46e881c92f31c043b7491f8f9e209c15c47fb8d92276437182f9057a134c3fd84ef123d1fee36489d90dc61fec17f82f9057a)) (q (ReplayFast.packedGroup 6 0x82c136432d865a23fc14a832d05160bbc35c82ab085210644b086f514ca1d024caca41144a1e6c5194961865a0a5414582ef0d720aac04b90f1085210842c483a702760b341678383070215d44b080f503262ab44bfc68d0e81258621084290aea025c4ca8ab1144225843c0897f224a2772558ca410f0228ca510c09715b626344ad833114412ab6283850109ce0ffc8714a65897229660c98548865b0a541968a558d920bf44f949cd871e1912196c295065a248c17a8a5914aa2b6c3c289cd1631295614a832d12460bd452a4a59852a0cb449182f5161229564e689b29247248c56a8b090f362992491d11712461e5c52c49238f321e6c56a432d852a248c52a832d15230b2c15e8228865b0cb437a8923085210640128013152215243a086b503f52a4619686f50d961db43b78295124629540e885070a02136c548899c94ab05144b8c0850a0d0cb64918295004a004c2c4832d03a6141c871840509e219c2196c589012e43c421484190a920cb452a87428b13162486e4923804a004c35b89230a8a1d043a186850dea2ac44b88aac936726cc3cb878116212ac65588294955b00940098adb16321e142788b0892471adc04b90f1052a00940098923155a1bd439f8abd09e22c2451d9116957b1b2c5584aad852a2ab486e8ab98d922ac617e86e2955b0a5417a832d14a31b24371432d85ea10a4210809715b6290450c895b16320cb41d38383131a15d4510c55b029a3d924a0c13b01ed248e14a86b712820bd404b90f114a21bd44b08a21155a28cc1968922955b0bd43c083a707060e044ca4a518d6e250439f8a5114a92886504878114412956012801312e325c43cb878109e22c424b8c02500262b8c3bf897094a30a5451dc2f5139b0e141d349ab94121e6c4fd49418b121bd439f80250026250452c879912e313c456a4941804a004c3cb879b14ca13c630181fa852b0a54556858909e226b452c879915aa09d454089dc89e30a543cd8aad09e228ec2c4897109da294409d81d1135625024b8c9a105d21bd436586c10852108452a81d1039625044b885710ab204243b7836907160e3c51289cd050a053410089c783560ae486f8808935710a420c8163135516264e38588955b075c2784aa982ee3c52552c1751c0d28ee278829503ae0b6a412c38b14751f363e6882485330a0c14c4aa18d961bd43b54a8d91ba21ca544c9c302512a16145835705da1ae41554a618d9a29323e4c7c9106a0c2a409c8b9102528ee04b8827851a1c0418f47cf8572209c3e788c70db1287607087f78a6a053477744f1852a1fdc4e384f10b1329c43cd8ae289e31fdc278858914392756420881d919a232a2c4c29505b6025c3cb879b14ca26842c489fb09a60c8419590f11449162617486f50d961b04214842105161ae439e85ef0c06297434d86d911921f2444d85a10b12162c34a8a610c5e1db43b5839109aa15c23fbc295103a1fdc4ea8ae30eee2b7a4eac78d0f022c723fbc9d50fee28ec3c68a8104de27ba540c095136d28ee04a826f136e27724eac9d515aa1e3458649d58f161e5c56f481d852a13c440e802500260d5c0f94961929a1e044b0481d903a1e5c3c687811476009400989d5070a0e9c17681f293ab009400989d5163928ee215841916222c343a186f50c1e26ee35a8740903b075440e49b395aa1dfc571481d950228cc04b894d066220741768923874e0e0c1c0897f13ba05347a844f1852a13c420c84290a92248c0ea89c6924710642148547124615244dd89ad1366106421481d50a91285609589c3a22223424ddc7970f3626ec37a81d514e126ee0128013138607544dd8a6493871cfc35c881d804a004c0f944f1852a12e425b8a3b033213c4393873b103a07644e389c2940f09bc4e649c78f021e0c52c49c3852a1b444e38a5915c61e6450389c315a9271e14a86d10f2e1e6c5328a71140e270e282899d890619c240ec32106ae0d341ce83a1052a270c4ce8781103a26b24e1c27d0f2e26b24cec095133a09bc2698a151442271c4dbc63504cd2676012801b11f6267c4ce89b7138624d4365876f01b21db4890862f0c6a086c4cc82d50456323251dc025002628ec49581f29503025c3fdc28d0ff5292637a873e94770b6c50e802500261e5c3c0879b14e22a045324a1d935a26ce13d8a5892570a2c17682aa903b134c50444f1864210a420c854d05b61fdc1aa84f08fef26b43c689be89e3134c504878d1439134e17486c105061a7c1b9c6d9052e0c264c388c885b70b6c56f878f14b10b6e3c6879b14d90a56269830906e62864278829503a22b6c49382db01ba2a942a287f685b72b6c16d87f7962a1e540ea8a6885b7249c0cc82db0506025c2a290f1154a140452086ab150a263408281270fee1f2440e832b05310a5627884d306120dcc50c82db085210644ad892b0a9215344d9892701b228ec14a881d0f921fdc093812d020e01c45468ac09477286406c809721e229041968f14936713c420c84290a920c2456d8421004e006c27684f715820f9454481d70396445c88590dd131a15c4584862f0ab22bf41e790529257008c00984b901fd13c61b983090832009c0098adb149204ec49584ed09e20f1c51d89b3152e2c240eb911693672c543ca8a6903a626ca54bc6b50c0616d4345873c9257292418484d303ae) (q (ReplayFast.packedGroup 6 0x112c20a841308222b7c58c8c7f1bb6320426d83f915b615c42b783e300da01ac0df8c930c5e0b540a381c709fe2d9425e81651ced2b7e5718ac915a201a456dc413082232da564cad1088e112c81584150822136c2b881bd1d712b165688ac9088e11cc2388449089614b42c08ac515be2b6a562cac5193532de1fc90e4958b423c20a84111589326e21c8415082610446f28ee51db6136c1fc85710ade0f8c0da862f1d2605b40e38b6495a32b242228ad10b024172568cad1088a326c809900f087a091c7174c9b95a2111421c8435209a326c7204b15806601d2564cad115c62b2458a8439088a11242258415082232dc6eb8c8b1c9132de65b8cc520bd3b160e88506998b09047e24cb7882a10443af8575196e06f47624cb7882210543af8575048206f474c4c9b84823efa58acac915c61114224844b082a10447588c8b2029200e459880295932c545644c93837a06d47454ac995c6136c57184490896105420984110ae215bc3af8ac90872378c1fc806907c92b26224844b1591322e0de8b1d8ebe15d258acae315a211242258b1516391cb6390872d0d293226131864a963b1054209841109b615bc3af8b1900d243941fc903496333aec21a8ed2962b0264224844b08de105420984110a5a110426d83f90ade0f8c1f286cb0ebe1d8c10c806900d6322416a8147161b1b842824ae395a2111c5868ae2962304ec25e80c7009a03e2586c43915f92c261cf83a505a92c16209841916030a44147802e95fb422c1238e6095f306dc8544ae3888e40aa56ac7bf0c6a1ee2568c447086e40ac5718437088a112c20b841508222b4456a86610ebe15d432380a909b63ac2571c43b086e1114223844b082a104456d8adf1d6a2b148074adf888a112c20a84110b023af4562901695b740c42c090229033223440c4ad5888a112426d901495a310dc224844b082a10442b8856f0ebe2b260de8eba958b136c560c1bd0ae1232e01d88ca957b008c00a843f013906de0db81bb05a92ac6101909a955b10e404e45738aee10742b94a71883e109c2b8462d8c6618b421649798d960e2c4bc476f8d961dba536c2fd045129a614580ed05e20aaa532c097062f0a3418b4a4da2062934536877714e129363c1878f1639259603987e58fca23543e842db92ca0b6c87e8ada948b0b0415e81c490cb21942074a41909621a2519c47914531f8c41d8870862f0e2418b4a2591fe03da504c09512c11f5646287d493df098c10b864084571dd411549eb8f4e14124e5c50509fe1e9c4dfc6b115710c36142814d061926b6142830c933f2394471496585b629a249dc515034e054249ac7e71097235c42548cb9196026a47dc4b90a91232e1de88458fc620ec428483390ae23143f4426d91122354433424d84da0a545408845104a272c126827b133109d623780bc849b025413a899f050a0ca4376893b12ca26b40a6893503a223ec171839b108220f446688e5105620cc185824d049e322c46582b8935b025c04a8e93049e3d7a49dc429083202540e3854d126a26b429b8ed5049e3f72465c105029a23ec0e88934908b26fc13a89ee8dc7211442388e084db09b436582fd0dc61abc00988ff1275207e466881e8daf037414c426d8dae09b236dc8e5106509b604a826d04e227aa36bc2e50d82209404a826d1396282436b8a45064a0e6c42088cd11961b6a36bc2e50d821a6436b88cb119a210419f839a93970dac1b689ca94331b0436d4a09872a0b6a4fbc38d04c527ce0b68eea938f083c2e549ab8046004c51449618702289245dc30905310dce0d3902a865b22ec14c422b852a08ac1968a5512450cb6115829505ea0cb435a8a5106e62c244b089b286e70a5417a832d0d6a2944115896113660dca4b0c2f50856108404a802700361b2c37a83850ede09a45128645041e293487283ff04510cb64b0832c931b197432c865520f125860098357127700940fd49038d9227ca278cb0906e72c643c28ada84570cb4012801312c20d5c11584f10cd108ae196896106ae009400984f1065a25841ab8359069a0a5417a822b064210ac2108671073a02ec11481ff05a6082c107864b0dea1dbc2a981d7039e2634142890306e624ea4c6c9f712d70a0c1b94903850a240c4c6837312d526361428375029a2632481c90306e71a7c1b9498d8d820bac08289c692c308ac14a8a55065a16244b082cb072226ac4c649fb89b615c24d5c35b03b2439c4cac14503b1258614a8a550b121bd4365822b065a10ac2148421012a024c01380250eda1dbc31789fb0ae206e44c6828b05de1ae41ad89ab05aa258439e8663044a02f24c6ca550b1220944ca8285131927ee14a8a550b121bd4365876d0c5e1dbc4128995050a08ac196842b004e009426a89ab131b0c844c649ab8dea1b2c14586b90d2a07b42cc498d93561e6c4c689fa935728244c6c69f1355249e254869484570a5452a822b012a162413689eb04e229a2115c29514aa0cb41a6835906ae290411581d71432256c0118013124e03dc06c81cf131928961058262931b2c6456d84290842025c2ba898d0ab60534778422b94aa28644ad8097012a09b44f5822b1442075c49380d91dce05340e7898c935726ac1b9c6c105be0dca510c023002625024b0c429083225824eec50509fa04fc263496189521522136c38f0c6a) (ReplayFast.packedGroup 6 0xfc43e38851077946262348574a30f17a42f39185895612ec34a51838a22054a099c1430265460642887e38fc6026a8bfc853109145f626f811ca2f710dc2d686130d6e0f2a8bcc8550fb6026a8bbc6b70e8145d63098545079545ae8b59170a2e71d7c2b75171818205a40a841178226045c017516fa17a0282476c1b311da057a8b6c6bb098d45ae3ff9150a2d321242888828a19b119c866516780c600ba8b2c4db07c5458e3e38864a2c3014c867489b9136228a8afc17d22050f5e26483d6a2bb142c432515b83c200ba8acc4b30d29455e02683ca991705f464551558b5616cc34a51538a4a23320d4c1a91061454624f83c0a29b012c8a65135916a1892897c511221f03040a95103818e056a880c0330135439621a804d09860f2a858c0530141426e097813905a93f7623183e49ea3014c0514e9388ca01a40554c8b818e03e258ec51b0a3a16ac34a4af983be0ae256fc70107160c62558c2592181001e0d388c1000e02824c8c02901ed24ee2e982590c4d23b614691028e8f025c3a348e5812a2be246ec6852201232e04588ca82231b3c08848db888a44d246bc445225d2356122910e919b119c58e48c588d6322a461c4671ea12306047893a917f1b1455848bd8d96264245cc46121c915de22d8576915b1b1484d45bf8d8a16fa2e0c6c50b8116f636285bc877b0eac1de4235812208d21e0c3ab07810eee1d583ba877f0eac1df44cf8d8e133a44ac6c721611b5636086d48db31b0436c47558d861d523abc6c30ead1d4636187508ea71b0c3a943d7875a0f5a0a9c08f02a50f461d683d087ab0eb41ea4151811e0542052c08d01490a5e141829685370a0c14d40a1811a02821e9c3ad07a5026e045809a90e705f456f485f851a3a4a423cfdd088a21ca406c84710191ff642387fc9077233442f4811919a20423e3c83b0f8d1fbe41d87ee905b235c416400f91ae003a43fc89510fd21d644a8874900b225440241df9172077a44ec8b91139226e46e88bc8f8723743e1488d91ba236a444c8dd113520d646e8834900f23944034863911a23b23e2c8c50f89215e46288569053235441447c191aa1f02430c8d5111119ee461867a90bf22fc33d485d918219ea2f1c8ad0bc5103e430840e90b7217c207482d90ba103a415c863081d20a642d840e857320b415c481190560ae2407c8290571077e40781de901b20440ef47c3901a077a007c7c3001d1f1e3e3800e8f8b1f1400747c18f82003a860c451011a43028a5c04307912ab60498aac938f1b344e342698d9609a251dc7ab1475057604b815c82b3025c0ac415f812e057a0b0c09702c10fae1d883ea87c70ec41f150a9812a42a2055c09501551dae365876a96470b94591431f851a0c7a18ec28d06391dce36587728edb1b2c3b6415b812e056a24bc3b3092d0276049809c878f0ebc1e347718d961dc2068c29101a10aae14582aa8b971b342e545cf8d9a173a2e3c6cd0b8d4276354909ca1471b3485145c98d9a17222e6c6cd0b990fa61d883e887cb0ec41f24599876a16621e2c3af07890f2e1d783ca87930ebc1e450a18d9e4282273c6cf09cd2b261d7914a8d131a24564514f8f5a295214ac775052942961d790a4916712642a4488b9166222a8a6c2d502720a8407b514b809e10d426085b307954526231842ca0df14748374c7f886a31fa8a3c46113f52b7e04a8adea28b104420e8548916b223445a5143886a0ebc25a83caa2831d34313513f88d21464560513d808610d41d784b508060f1a89dc05f227544d60459134a277018416a51398ba6189a89bc4670a3215c2898c3ef007644c423d5135806644d23ebc83b0fad44d6898912ea267132408f84fea26321a43ed809aa25f0fcc23d512da00a15fc7ff5129875e10d425a804f078d431e02b8b1483fb0ae433d90c7105107d60fe801703e9449e17682f701ed41be28d86949fbb3f74226844f20dd20c615c884710611d163dd87450f79200646b8800a24b00a407e512191d2447640e86d2a2370ebc21783c6a21f091c88747db91ae1f6a88bc3b308593ea612382391f51444e1d7804f07913fde7f8870b1fed443e11d8e10a1570a34855510d94b629cc3c08a6a881300f42058409093e15041de8885910a22cc427510b8a321522471c8e311ca22442c24f899f1239640b78e089f1305ac0bb8f8895bf06c456f4bb18dfe1dba5d7cbaf17521e045d851079e8e127c81951039d26153218dc28d07120c6a880c68b0bda172c32550fd851a0c6a452c8cd114943ce2458694917b22f433d50eb808a061406380fea1bf007c0f9480b912a202a86ec53d0fe3220c434407991ae1fc203bc079000201da3ffc7ff11aa212243dc8cd10f5430e105826486330a3418c508f8a32153282fc5ed0bd61a52826c011003e07da809c4eb0f71403e1d7804308060f227eec873208a114c81f48738892111c82a44d189a221ca7b2c02b08593d7e08f80f89ea31da42ba4ee99266073c4a147458d5a1d12769c43521d53a4e37d83189cef0ed434a4cc58afa14fa65bc4c301f1326e17a83a6992704f416a4c81848a090c72347e390761f8a63fc4b50a91220e46b88829633075c2834ae3812e2b7e06390f295b710542088ad18d9e1b2c2b74ac9858e1a4c2e44ac58d961b844c8447395c62b2421a8439158a2b4423984710892)))) (q (q (ReplayFast.packedGroup 6 0x4c3e0cf80faa61b1a7436a530b8d820bac082881098df455402783ca98bb0cf41a18331178d2e360d383051719316e62e8c6f034e316a980c28d05164c02984c19906c5043e67b83ef19d5042e087810b005d4c1e1fa803700e54c1622580a292cb014c4b280a2a6070664399854aa60306641d1873306c14bfe433847aa5fb219c23e4007a17642f422a8006a5f71f6c97cc86908f54bde3309268a5070bac06e9282a5eb014c02d8d28a3af00ec8eb52f3822a00ba978c6cd0d96192a977c55711294bb64cf8890a5d7112c05252e9889611ea973c03d07794b9623d803d254d4b8e21384150cc2182a90cc69f24311f363e688e0a5c3111423d52df884e107496ec6cd0d96190296cc05300e9340e03583e6993b331c64e8c831a064b6464852db809603da96cc0c102ce4b5296bd0bd21814b568ed88c1a172230289ac04b01f603e41459134a5a744ec04352d189ce0f6c28352cf88ba199424252cd8ba6112441452cb834a13242b452c9834a15c2963c3a303b1436e0b992ab21b614f2962c4df215d4b0e28584471059487e048921ea583196c23e52bf89d60f9295ec4990a95154602d83d48a97152c20a8550a577016c1e952b98a4a06d42b852b7a25e039419785408e231c442a051718a2245c295ac3f523454ace4428540a5630ef4957c8850a7928a6514847c91db23b40ad52ad80a63d441378b14853f0a7c07b52ab807205cc04d52a980ae0f4a953ca4107794a960b692a38076026a950c3ff010e13cc1f2529f8406088a94ec8ff03e5185634d86d28c1b183420b8614a53718c410b85c8a53304ac2c287fd112d4a5e292815c842300bc580821105a94a56082812aa5271bdc37c842ca3eb01341fc91f4a5230dec3a9528f8022007c0fd528d87de11e2945c43d032e1522944c69f0db14a1e37889aca50b1a8c171833b0dad4a0e34e812713861b52940c77d24ff0dc41cd527d8c5e1dc293dc36f073549e6316876c94d30d6c53452778d7229a293ac10524e70374093431b82aa0c6a938c44708ee09b42b1526f86de27563c782e50daa27541cd526d8cb6235a935c44b08f6490c05152698bca1842933c6f50edd49962198484998b142c662522d811a069c28a922d0141498e28c926188ce10b292fc57b08ed497691b88d68ee70e443b9525b8ba21c243085259914a21ec2de8679099d495e20f8a710ade0e443b65255913622fa864c0570a164322929c8131041484e9099102a4a314bc1de524f884e183a926c1830a3e1522925c4270a910676022819d0139492625484b723a945662629158a48f48fc23c5245828e04d416a517388ce45ca8e9c17d036a440a8e6c6150c1e1bdc8e947c58a4a4732260c7c50fb912be2f485e7098212bc34a516fa2de219a921c7ef10e149064148866a47f1f5c438523d8ebe15ca91dc72f0a8d48e642f8160a46f215c435523588d215c2919c511105946260de9188902f42f440b5231803a021a917c5e50c8d48b63f78864a45724d41df5135818a0b52415d1351055103e2078152a4531c2430950fd8df643f28e1c44f2385489e3eb8074a2ff45fc1df52258a46148490752238bb220a2910c05b08a202828fbc4df07c93d7e01b83bd1ebe01ca864c50f0a1a00dc1f883d300e6041c8644f5f89323d7a3e5c7cb23ed43261de83bf07a60f5424e858b2191487e2ec882ca43b0964052521b80c60ec41ff88b8a19f115c867521985be1b5290bc2d104c94856380838b0ed9484e1c4815ea34700f48d152118a52149c907c5a70b5a1a52906c625241722d43f65209896a0fe41e351ff80860ebc21b914b078e169c8c391ff2309481e2298828a40b0bc415552038772297a900c25f04c20b528ffc529085947f6216815f0e060c628fdc5190a8d47e63e987db220147de46c871490eb07a4017406789be0b52032c06500ce0b5233dc8750cf547d621b84bd078d47ce00f81f8a3bf0ec48ef51f1834a0282882c03f220947be09882d4a3db01b416a51eb807e12e409f80f8a3d3135424b51e7814242fc04d50cd8bca025c86651d7a3ae026a8f2c20b070e09aa8f1c43f23c3011c04e51df8bca4522422c84522a1477612c91db88aa069c05251d9812e031c07b81e5005d475e42283bea3ab17a48e9c5e70d2946fe21d91bea3a3184421691cf8e1214242a051cd836a056a8e5c0c102ca23028e4c1f303ee16bc15551c787aa092c2db8644a38b41bc34a85e90859470e2ef882ca3830ebc21b842ca37f183c309872f0cdd46f610e8074906710dc41951ab88aa46aa8ddc02903ed20ce2d8911282030f5441990c081f7040400a80faa35f10ec2d785a9235d46e63918694a36f06c405551b58a4e1a52444c58b040616f435388a31112168288bc7350e4641bc88b8694a36706c48af51b1809607dc01480f8a35f41bc2a685490e46249a8d6c173093e232a8d5c1a70141450e02785b1228546a61e483c7085a169c2d6848d0a461a528d3c7290d294696397860a87f710dc1fd85b12295468e24f83bca3430bbc155519f809e16c41e5519d8f7e1ef437a8772a337071c055519987161c043b9518d877e19348c651978b26172242ec5a1113a21728cac24f2181464e3d08740914f104420f860e8573229c15c5191897a0f2a8c7c7090a81458622b9160881f200c207518d8b36183a8c5c3ab00ae) (ReplayFast.packedGroup 6 0x155625c82aa8797093402a8af10f4a2bd41e58a3706ee0abc4738835250e073c0ea93cd13050f2e04b834d21e10abe126805515e21e9457a87b115d21dd41bb86f1073e1d4c4f7861f13c108b61b5805515e209343ba839b05ca2bb43d6827f15d1022602a8af1012e1bec18f838704e2278202ac24d0eea0abc02a8a5d0f522bb434c822d0112447446f422d855e20941998a3681130abc126805514ba1ea457686990f562ba44128a370dda1dd42fb871480ab0abc4128a370dda09343ba832906d601544f0808912360b8c1cd883d0db642ca044c2af104a28dc1b58329011227545764089959a0abc384824d0852106421087a709f213ec5748a9b0a8e29f4242853308ea418a02acacd055e1c2412684290832004c00d842111b21e9c5748055123613e427984fb028a0f2c54d854707ca29f4242853308ea406481e83f11b51015656682af049a23643d38ae9104a28dc1b583290dda0a143ba88f301120b8c1cd8841107a20fc42187f90db62234449830b135a42d454d84eb09ea2ad453e86c7020e11d448f81270256161c2c28055006a030428585550459236615783950e12093454087be855f26c452e833f049a26c438487b9159a297457a86e70eea282415782e3123613e42798a9b156a42d497790f711b1282650489b114ba4a0457a4a09849a26c438487b9159a2bd452e8371107a28244cf8a9b279213ac2ab8ab494132bd44d88a5d06e21b9c1268775107a20fc4cf888d279242d42ad83210652260c5328a36936326c474589e093632bd4373824d0eea025c04a8a09070226c49f187b315da099c131869905d2185c16886d5118e267c3a9875106fa154c9e153e3870227be2158421012a27bc1334e8b95ea3a2c1398ae89d171b9c384824d0f662bb434c8e8aa7b704640e24e8b849a1ecc57687751d1644849484e8b88561064049809504a209646e88613048e3a82126d3db04562bc41268af50ef62b32126d3db04560a5404a8825146e09344b089e115e210a420c8097012a07540e7895113062b342a6814d0a6e3a2c1278f56849b4f6c1158af114ba1e4c1268ae8920f0414171890724f54f8627c80f6a7bf041c09353dd8db6206a9edcfe9012608e473553d98d4a0a5c4c3883f07354f5e1c38262a7ab1a9414c53d385ca1a6419486ed07361b8e3718714a7a31a7c14b53cf9efe059479553cd829a25429e5c38f0ee14f263be93c78dce1d529e2c3870c8d4f0e0e2898292cf069c4b353c18daa1c5c44688c8a73b115c9ce51dba486476a9dfc72326fd275634c89d4a77b1cb43dc53bb8e66153265bc013004632da4d9c6f10ea913c64d984f0a3f300cc02991f900e94ee62cd91d6a76f0bcc15551c788a2471a9dac6bf01ea24aa8b1c42908321522116c22d045e458a9d9c73b0c214ec63b181bf0ae94ebe9ab88668f3f0e5c387879ea75b46547db53ab80820a7411381f2a75306848f050138e66404c98153a78e721a52061c0c3020a05429d2c069005d4e8e26f85c505a94c5622a9314a7431a5482f83b524c54dee212864aa47f015c1f9923f11ad188e034886f26f622d42068622a2cb11848b2539da73a028a99ec4db26791fc63f8853e934b3d441008053014200cc039810506f22692920c425005d11de9208476a73f0bfc4814bf98f122fe29cec7ed116a189a9cdc01f173e0f9a9ccc06307cd4e5e2c985c6a72b112c029847b247f48fc03a539388f648fc58a539187e6235c91f90c6a71f38e411c8fb6a71b1f9c3ed92aa82a70c140b78152a717032c0d7815aa7130a8c0f9538783220e8c1b35385844a07840f95383818a04c407e5381849e028a9bfc5af0b521a529beca2925554dee232886f10ce22d443085670ac6069426480ab07d6092c2db8628a6f306f426d80ab07d615cc12585b70e9218a29bbc57b088e11f2239c47b08e611fa9bac3a30cdd493e20a924ea6e70b7c14d5371850a0dd4418536f83c245323abc37d0ead4db62c585bea6d711ac03485c307cd3d9604b852906263d929abc45126ad4da63ee87d50fb2214c02b844f00e644cc1e9536788661cec0cc86130a9a16bc2d4906ea22710bc8895365889211ea9b1c5d30bba21728e3c05b217a214c8e380a2a6c307dc0fa81e3054a1a529afc29306061c241b2535d806e0fd41de535b80760ef29acc58b0bae226c456535790a642f402d92bb014213249645355886212122ffc43b084e17fc2a7535380ae0f52459c16311654d461de88850a75221e862928487ef10bc1fb83c68fc714fc3f1888691730ec41fc88b8a69f0ec445c534d8e6218329a5c519247710ec91d527385ba49ca096c1091129049609682af02494d263738750a3db01ac8f6534788720f1a9a2c2d104514d0e00387d8a683116422d84e6a5f7193497d533fa0e60fbc82c533d8a3211842b749a585ce269299dc0530896491e9238072a673044427e533780ae0fc40395335889e0f4a999c029002e03f2892c04b224a07ea998c3ed23ad129624384a4a65f494c14d532d90da11e2519ca33013545261d891488f9f087c3e7532b80d211941f24f659eca057a994c3f508f147ce00891f2a64f112432b847aa64b0c2414d53238a3e4a2a990c04b01fa4c7e01481f8a63b132498dc45125754c662258478a62f136c2805315834e42c2989c17101354c4639d87390b69)) (q (ReplayFast.packedGroup 6 0x38529b1c05726c5527e26d81bd0ae60fac31e80aaa903516c7335363806e01d495483d52786041ca4045db8bb64d8a92fc44724bd52761c083a6a937468c72d54998d921412a4bc03d1bed52561c08264a9270eac42990c9105152460cd948f85464e24a46c02925b5522e2e9844f105901de151819b008e03ec07f811f005201dc10e9388a9070e143b853a1895a520a987c4b9261d062e21e818b01392bd657a86408e571c7c39593a08e071c0c18e54898a8e521e27587b4a90b17141f5488980ae111401b886910ce21ac42588530faa4d741df9353111201d2a41c0c923d1520644a892f117d51fe0f18598a40f0244903547d89aa45caa3dc21f213d51ae047946aa8f301a426d83ea8cf7121c33d84a4a8ef1d9438354758b360eeaa39c0ff28e300a40fd546f843a07daa36c6a7213f427c45688a1113151763289074827b04f4a2e546b8a224b3290bc2cd242d103e28a840ea8d30cec18440cb819600baa33c28b051e07e2a32c75f0f79518e145828f0d061a4c2da81f8a8c3089c11282d4a8bf061c0af4b9784f609c45cb545d85424b6a0cfc19f0a91516e11d8e1ca8b3195c8495457870e0992a21c5df288551562b687b8a89301041139448a8a700a40f9530f85464c3aa28c2611d25400e2329002a89f0fbc722462784a2189aa26d2cd10cd512e0658160a8930a840f95447818e061c96d54458a3e0572a16c08f2859510e1288624a88341041f88daa8e732c042a4873920dd2c062a6854b096e41ba02ec09500ba0104580487583e221d28ddc015237550fe145828f03f546f602891bd209950f620a84270c21400e36686cf00d20faa7c7c1b102b93da67b4816b02ee3e3a7b4cf6902da400a2ffc43b0c1a17fc30952af893e4abc8d1543ba3461ffc8b854398af616046e054378ada1402a1ac6cd07d5471621d91c4a86710ec30584270a8d4fde20893f6a863113c954542f9afe08f46c6542d8a2a20a2903c50b0bbe481a7c0c5110a163e02a15c28b051a0d92a14c291051a057a086c113021a4b6aa13c3ef08f550961f792e0a847063439d843b0a3e1532a10c0c7030e012c15180fea36b14a48da541f84863ffaa0ec3bd1483290423f541b83f600a409d92daa8331054a0bc4270c2550564349376945328a404d541389ae1a52a08c019005a07caa07c29d03e9107e208841f0c2550361bf885ea817060418f54098d9e046416a54078e62499aa02c43b0e760664847514188a645029f9c03b07de4fcc9705403a07a219aa00c3bf27ff29048cf53fd854607d2371c77d0dc548b622a922ca31700dc8c5516b807a45aa31fcaa10c7d20fe350883ea7a71e3c9e952a180c64a8293ac2dd24e949be34c926ea38702448e1493b8ca224ea540c45115010c2616f8308849b1a8412641538a22054a989c03d26254fee34d86d8a35b0eac8d6480d850e20320efc28703bd1f0e14387c2a2a300f48a85383807e4e0a9e8c2df27a14e160209384a7930dc49e4455188a215424d9c37713654dce34f9372a5130b7c94451e98a4247a28a9c1b522a544be0b4912e838711a40e1838f0155067621e819ca75310f49d453b586aa4ed29a3c049268d29a635c8a68a7f31abc55c53f7883e184265cc23919714fd69f9847aa76710ec9d953f394820efa9f8c51f03061532977c38104d5476639d92ee8acb142c2b2429f80c60ffc1d891d8851305b4144414182820a7a9f7c17d036627841bf81d8a7db1af42da51d9807e04dc0be91d9010d4fae01f813719150a2614482852305130614482870076130495149cd939a19029f4c849077d4f9e2c990a2a7cb0ffc882538980964e22422c03b108a4aaa9f1c58108f94f3684d92da91674d6c45992a290e30eac46547c788960eac0468289050e014c1fa803708f61f1c4384aad80922ab2571c18915c54f0e02b9306a65b11141f99352a5df147c0c6854ea577060418781b302b14a1e0da85250302056a93bc50b21b50f5e2db83d70ae1489e12c92d4a413212442890bd0fae4ab28e9c0e7005d467e223857b08f139de1d98e76830b06140638f5ea323102c23c515ba38e1f4288ec069117142ce224864f08f540f61d6850b089a20a2745c04d232131fe29291d295eb16dc9a94af18a3e060c63f4aed8a7a111c86c932c95d310dc8cf4acd886a482255ac84910a2213485e87d710d6028c03a827784ee11ea54dd1a3024d2a061f892ba94fb136c27f4a6588aa028252ec49926b528de022809c941b489c428464988c2119c2e346438c92107c3214309a7a20c2490c4a09887e0272207c08f060a177c20749e1818e05624d8c3b100da456a4c1c17302e2362a4a8c4dd0ae10f0e1e185b50876131a31fc77112f20e141b146398c7218fc21646e38dce1b8c940491b8dda1c5a044c6a1011123ce2ac812c91b31afc0799204907f0cfc41ec5f90e290abe34d82e90da909361a28296811317e437683330e29015604b824d0eea01545788089064243c451b832506560cc452e8a0d12a21ebc15793b524ee2bb44748a9b123620741e5c2eb26190abe04b805515e2022419090f1055e28da116c841103a2862044c24d079629743ba8095011228dc1b5822d107a1b6c4cf883f15ea1bc418587530c2e099c12889e0907f0f2c52e8089146e08b4420881d00aa2bc412687750f422bb4412c2e51431) (q (ReplayFast.packedGroup 6 0x31765bf8b7b0f022dca5aacc5d16aa2d2c1928b4c96ab0cdc1958b54ab3b5674acf8c070f0e3102acfc7850f3a3052acec7990f2e1dfc605559b8096566615181fa8b33179c2cc52bf89ea4afaacbc657219e490c23f55958b62013c0fb5593808207dc17794612276032aac8c43b0e5e4bdaac7c16d01350456249811501a129960298a64ab1b17947dc525da4ba4cb2ac5c417082a0e141bf8706ab1301a423283e6a74b064c09d93a482a320040a8553d807e0a2c14881372a79313616382bb04523132ac2c19523c5232eac288cb19a5561e14582911281560e01f90d4a74b12e407d48cb9196339eabf82c7057608a46268c7299771ceca614c5b8452316a64ec1bd1d25316e147828b009607e2626c28f0516011c0f94c4b87ea4c9c4ffd24322c12746625823918991286250909e92eb0254147829107624e92465c0411195243e2f2843b24c5232e46580af1905232e05a828b0522232c09b80f70322317a465cd0d119602d4147828b2b0207ec2cd8c731922211467f48cb816a232c6398c912b06331c98987d9217a430467348cb993a0b1c04f82c504c602d41d582c90516459c04b89d119760ffc90d814513fe071448780dd12ea03644658c5a9977093c64649d1a2ce0ffc4e84c9d813e11bca8c8cbb22ce093c90d809719395616abc8d0caafb0b1c15d828f2af9560e1278cbaab030a34145873b03320d9293bc57b24ed329646f881d2431318e029938098bf317c11c82431949317e16382c505760b2462f823718c555fe11c8cbaaaf3013cabc557d851608a40f9557b897a4d1a85fd0bf254555e6147828b0b6207eaabbc049159955d621d91deaae71d7c3dd4a33807228ca8b3c28f05220ec48b3557196c60cbc5aa556f8d4a246a966c51f28510bc607c82f101fd0016002800b259955b60278acc8b2b16542e4556b8d7a1a52ab4c3911d25559e3ea9234a2ff45fc9545565a8d6219aab1c5b1086e3a2a91ac0330546012c02b90c700e6087408f899193224e220e0c525038248d2a19c86910d61f6c42587d522024d7406d93c2a4931cbc21d94332492182aab0c3f32039517e063945e8ad30c7c1b1426d84da15a2aafc7490add55761f7905a98c3177c70e4c5f98c2317c16a544fa89e3942aadc449088e398a4bfc68112fd556636785009407280c0b581771ddd17fe01d87db1096026c1df83bd02c617faaabc72f0f75555625c923aa74f05840ad818106311c9e39393a68d1f2d7c5bb877d16f11a16342868eaaa70644151835c896312c406480f8a8e70a8c0259472a9eb064439d94d4916710c4a7a87d9109222caa7dc1f5237653eaaa8c519228d51ce1df83bd0b361264a39554f82764c3aaa6c5110a8117fe2cd84990bfd4a36222928c8423084410a82d4a92700a40ad53b988761834a1e93b90a9922262229329088a00ec045886910ce21ac42587d511120efc1de94932a971a9c24d85daaa93036c1de554780c60ffc0438ab90a0d547e22c951ea9eb116ca7a5439818e05f40af4db3a87236cc2bf8dba8e8f1d1c0ad4a598a322962aa2c7fd024d18669708445265a4d8c30c9492aa87109c2a7553ba17a214ca9d49fb88b227ea268c4d1024d550660c879317e94ee60b193b8aa7f031ca9ec17d01ed54eea9288f2aa730a8c9c4802921a9290652083beaa6f1cec21d8612aa6b42f47a855338ca64d92a98cba517561e1c5cd53e58e7617fa497c06327c923ce2a8931b2442430410388ad125e23caa97c3850c8d177614885dcaa5b061c881552b863e0d7aa94c28b051e07caa93c1a524415496860861d0aa1548622c9520aa47057c0678694aa430ff49aa551f87fa1212a5fc28b297d54764cf8754aa37546c82383f11b61546e1f783f51b4d546667a83ef19cd545e0bb816b1efd54566bf83f11f8153de0be94f6aa270ff41f355118c4a22d443790b2aa1f371ca86c3f120b9542e0da9146aa1336341f88ffaaa0f23fc0fc52058d7a4812a82c06307d145a68b491a2aa0710c42a6550182e24002554caa91e7153fe3658642a9fb142c29d544da89a42caa7dc35102bd005e014801701fd53e63e987e7255953de063914ca9eb14649ab54f38932322aa78c6c90d961ef29d1c4630f7e1eec370876123da0f949d183e6a9df47b49a754ed89ea1efaa75d1b502c1226e377889aa9d31264953d2a708f5539e42f8adf0f75539609d8990a9c71dcc0ec54e18fb6212c4594927896e249aa23c2a3288d537e8018ce2a9bb059404d54db841629b2a6cc1832889535e1d1818103b107f61b581fca9ab12e42a554d386fe0d3442f41df840a077aa68c1830a3e3e3aa55c13b097252aaa67c3f1218d53361da81e3005d177614580fc8a2717742898828a99708e47e754c98916139a976c75525da160a312c4490c49531e1f783f51b45531609f930ea98306dc74954b1a962091ca6054c38332152aa60d4bb296152fe17682d4a97b08e46c04fc384723f0aa5dc2391fc942462239090a2d714448b5542d88a650b2a5cc519118518962e98624a96f15ec442d1a3110a52d6288849f02d214f2a59c2a101f552c60569480a95f1b3c3658572a95b20b4458549f80d2527a911c09124452a6e44087fd153552ae0c980f8a953098447254a7827652960c882a301f543e645f90f91535528e11d8e18a6f311949bc54a18476) (ReplayFast.packedGroup 6 0xecc1d784130a9a131a5becb7d16ea55845b94b7d96fa2e043c88b7aacc32d145a4878d168d49060f881e90d7a0a2c43a92412cae597a5bec79716f9597e3838e76a8bf1494a2f565d870a1dbaad0c5e52b41596e37f90d2ac57380471981691bd92e8e5d18561175530be020962a8cf330fc29a8c2e8947233c464889d151a168c33c84a2acb31184203524188564902b2bc429084600bab2ad44f1c6d58ae112962aaca70454068848f09f95946b28816d02d237eab28ce5f02ca3cfab27c4190856184ab26c413084a184aa0bc41f2c66505c2ba564b891e131a106c41908260832b24c55b1f114bb6373855b06fa4bb2186c37506192d0e2ad837d278d2ce659c826f1685591e4a98055005d59164a28947005d4dee20d937aac8708dc1218e1cac8308e47d34b5996b20ccc5c0563f8d3a1a8c5c0563d933e26cab1dc78d0ef62e0ab1cd007046e387ab1bc1e30d2958d67ff817502de3bb2b19c411082a15d27c4cf89200944b6896900a842b0e0410a94be970b1e045c2563196ea2ddc3bb8b78a90b01b4231948496fb1e345be55618f165582b17c3b1075e101ab16ce0b1c5605bc72d562b83c207dab14c41308461522b13c16b02ee3e2a501ca032c4b3c5471581732001588e0b98f0eaa87105caa156218ac204b2b0fc1731e39587669883f51ca15416a8283e508c62e7ab0dc6c90d961ed2b0cd6191fee401ab0cc70f0e1a409aab0cb810f2e2dda5b7d44116de5584808561793621722b0ac3af154b180c2da4a0394062a946f3816f1be52a960b38aa4940705c450156138eee2eaab08c1711e35581e29c853715312dbea208d9696db14cc8424b338c2216d2598c37f06312cbe5978b3116da15845bc4b318ab615645b74b2f96622cbc2ab8b32a3a7187484f40f181e2474a106c20d2c0d203e10580a92ba91f263e4880e934b00dc22a91f9235a026c3ee87d50fb242f44d249cb939615baafbc16d2bed497e285903d8af657fa2f8c50b0af6127c8d18849109e213481e90d910d614ec2f8925eac1f18d4132560d8bda10b2519c3f314654b2604690bd1052028428492c8a43b114498d95db0992109c8b948b38a3222ca54dc445006e0fc402b928d243a21a4433886b1096214c3ea83bd255201d424d810705ce2a6c2674f9d8a3e3e72080c05b08a20402b05c11f0a0958262258849109a42f4429886b24424c6c2ac8478ac0f082401756058dfa1daab01c43b0a321cbc9a5854d0932058c43851a98cce547a2cac46111720fe48d4806d0b2a4592b00c3ab240d57fe24f90daabfb198c93250d7812a11ac86b55fb8e5e152a925c41724953e761d88459085928de8058f9d060a3fa20cdc19b146d57de222803b0116563c854c87123ae44c43ed90a92bed57e69109243251957de434928cabeb06e40df9460a2f300cc8bc8550a383179423391c0a39723fc28350b9a39642e498a55f382e628caa85c5252a1557c621391c6abdf116c24255ed88be4d52af5c07329c21f4aa9dc4e70a0942a6a9d87d884c309848544a37887e28daae8d58f02da4d0a38dc20b2ba11c6638c86730e3515561798554abd30a2c17782d4a1ff0dd487f55e78f422a825e5c7a72bad0cc6198832b068a0d0c5ad433186622d2c1a48bca86630ccc1988b52978f0d141998bc6abcb117c24255cd8d3e22ec90c4c49864a0cfc19b8bca988b5674ae68c4518923042ae9c19723c53ea61218fa8ab9b1d24ae955c78f065732ad2c43b2b8d55be197956ea9bb0b8c93d54c780725372a4fc461293d517632d945ca8b3196ca2c5441a98e51029e9c36b27a5470e1d691c29277115c49d45998b521662ad1c2f92b49484e0639212a9ab1aacad154b9837e52e20efc59103bd33e60c994d48f9f232c67c46c18d821f3a9acc59f26b147f604b91fc8c47114c3115361a8ce4d82af1c6fd08595506aa08c1ca253100489455e18fb24a8a96ac0c102d24b52aefc519251523ce85e885311e54ca60228c8aa2df112c029916f265157762ac9004abb7016c3af84670203191c320824b0b6e0402312c64f0c49576611c8d728b33078c2e18598a48f0fe4419521d888a0fcc92350c9939a098a618c641139a2ec2616c3ad006e0fc41de83bf2192126c24e85db10c930ae333926490bb0fc48e3404d809a2172601c3ed2359300622b921c97ff2ffc6008c030f2630c2600c7790f0e30025ffcc2b17fe1df461655d78c6a0e3c3b655d3abae311462495d2abaf1dfc3c38779182557561c6826a98931e643c18c48aba71dfc3bb8c0e98931e3c62455d1871a5022ae7c77b180d57363bb87811811572e17a949ca30300ec8c083c090bb100442e55c9834e45c485c922090bb12f488d46378c6e085c2ca458d8b1a2172ae3c72f0a9957160ca8aacab871c7430855c18e5e50f42a655bf88ce192c322875f0ce156f62c99184ab7752c405e55b98b3618328d4c3af0022006c8d455b784fa431a52cc4b914b12af629281b502fe2af40ad55b5a17a433a8ffc09723fd56ce01d83ab0116144441487d92b1d56c63ec90bd22c11cae28c91730ebe13543959488ab5f04ec53e55ad8e624bdaad5c16d220156a64708714ab4f195c224847c8b2f084c2cb85caab4b1ecc528537381b24dca929c29724a6088aad1c2dd01ba0a6a92ac6c50b164952ad0d3f70c8d567e21984830c21))))) (q (q (q (ReplayFast.packedGroup 6 0x166c31d94e703e2012c023801516aa068c29281b5274d18ee7f990011c56211478a46398dea1b2c0258047002a18e4af38aa10ee646643ba87310e5e1e94a758b4e8c73012c02080470032004c86590fd0eea1cc439787610f4a1e8431c863b10be10b42938b4f83462d3a31cd1c10c72149c0d190ab169f280c5b38b5506122d3a8e0c64508d602f287ec6f5002232bc1c882610179432e22e95fc996b0e3c1658019002600441f68cb52cfa33fc5b785cb219533fe009801108c60f9424891de996b0fb416587692d2a17245b784e107d132be933801900261b2c3b6965b24c12eb61ca8bad0f1254c2626c06f05760b1c62682292a52012c6398cd3191b08e462f8c8d2766211465a4ca598d2309611c8cae984733fc6488c73235a334a5fdc6cf0df25a4a5cfd1c1086e0f22456cb9f232e07e241dc0630432172a158c58b114a20ec15888ac942b1bd435687a10e7d1c4e464888d119e22743ba85f30e2620fe33b85a08d5315148bb42af8bf21a8415788cf1192227444685a10cee20fa15bc9f10f1e27b215ad449005204f214dc69913aa1b5415a8a148197025c02f80ca82470b74354829b21fa208c15b911102452fbe082836f123d2eee17393fa865b0b7406c86a5068e0cb25d0c20723a52e4e1aa892a96d71ebcb414b298f9a0a5a0aac155063d278e652956e904b278c61196d917b220944698a2f17f6307c3cd82e52db60cfc19e8c2514d22daa4f1cbfb13c609ec5d049e3983e2fec5948c232db22f6441288d3145e2344888828b0f360b9417789e3073653741b68b9317761c6c28249e385ca0c8419f8bef184a2e4c35c810513c60aaab6ec6bf0a0d20965fd8c1f0f362092b6ccc2317f65b6460f56dba4f6072c5c956d9866e1a7c3cd82e5243223244c3829697df0cfc6128325067a2fbc5b5835382aa0e241a955a38d5e568a25ac4b50a955b5e0ea81cf165d30a608282dd18515b568f683eaa4f31ac4b414eefabc649e2703c023002603da402c6ed2d9905ee77781651c0d05e6402817902ca05eab69c2eb0db1202e0a6880a985330a43fa812a80cb0194055525380e2494a9eac2dd27a9270e0a689c2ada3038406d890498531b1461456cf8d62568a614c20718515b363c685372d09270e082880a8db3285436c4127a512270c09356cb8d9a085c16a56c987fa136c9a7806d2d9253bc92282f90a095b260df83850ae55b1e32082170c8d5b1621b85b10c1d5b0e21b83c6ad83165c2e583b5005d5afe7058e2b288e37da47dc43111f55af6333860ea41b458412c845724195aee3f292d8ac7b093c96a5499849e3ed2448d63d11214e1e12782591f714d062188546a3b7139c9a08574937f13fc4df8504a1cb1b3ca4c4ed3a3b64dda58ec73105464e1a564d0e51da62b2458e56b98a3a4a4c2a740178546005cacd56b78e4a1cdc57485b1096658dcacd56b5987230ec3c78c04ad670ffc2e19398a6cf18bc3dc416582ca328611c8f5a801742f42e988290016433a64fc16502e2327c7b3473996021ce42548726993f0594b5782471942327c9b34ca1ab0232829b3c16302ca5abc1238f990e764d9c2139502ad631b3c36683e2ad5f05cc0b28f8aad5b196c4654c43813256ea620cc4118861e3c60556ab81c20a6217dc2fb05fa1412912c6010c1210b28dcc5dd20de10ec25891b90a9d470691291c0ad53149c9bf55cd85be5732b53c71d0e5239dab52c7250e6e39da8c6c3f5156a46349ca52b78d720aaa0d0c1a127c926b60608511093e468c424884f21761fcc86c92b6887b10f404e480b86ea26b40d5880b10715a8e42f8adf0f715a861b689d4a323213c42690d910d6464429d525b910620b492d853ead3f15ec2858476ad3314940ad4aed8af6142c57655f188ce2124af89698ad3b15ec9be4ab580a6112c01b83f5156918661fa919f10a61862b4dc6ed061926de05489b682a34c540d38515018205443f3569987de4d5c42447ffa25e1ffc8a856978d2a033ca75569588b61484216569389224dfab48c40110655a3eb478b830f122dd2b47c7830f362de2314c45504b21d3431450d188664342b46c06d0b8a0f9ab45d327213e4cb2b44c05325b21f94867515b80ae456c03a52b1807605b428892b0a5db14cc3bd92ecad0f036409389c324315a1617593c18d324f02b41c2f914a15a061c28bb0a9ab1a9419d829693b353544ec9272acff148c2b753b786b629e2997c1070255048e0388122a5e71acc9db482182aa0c5a08dc11b25e5168e35394d50b46227441050fd8d524cbc111435386a643f2b3ed60515421842b3dc4490ca64f8a6f1c44b0892378ab3cc3f126a5219604885df089e2192abfc5d308ae2192673c50b0af61f8a3a2c75f0e890a3e16382bb0452518a05bcce7016e3434123828f18e502de2f788cb2afe33d405b8c72851f0b1c15d828f016a08a2147c6930d060a3c14581f303ea013c2da5677973a2ebc3be878f0f2a3102929c20324a52efe3bb877b177d59d61fa9394ace70104a3355b580b656d2ac1c28b0522560a116c22d073559c62f7966cacdf06642a6566d919633d2b35c51508ed59a663e824f195d599e2b6839102321dbc34684e698530de4082891e8cf3599c33c8539185115ae2b58bb0accf599c621877f1875599e3bb878b187959963c68a18acc708ec1238e12aac3) (ReplayFast.packedGroup 6 0x36f48e8845b07bd18e62d88cd300621c2475c809b0fbe56c486c9035198a18e48154caf87da475c8124c8d8a1615f49a846898032004c30086090d11313637c96a897f73cd42be8f2c96cf3cfc2bf8f3687bf16c402380410c922d9c203801108c2136c1ef83ea93e75abc4f98f1a97d35b1c53086408d135a5422d929326fd1926134804b0082011c01885b10c12180c2cd86890c912f7e8318f2f203a41ac0b989d1893e142c22f46498c92274472d8df71c6e39448a895e5090a21246ef845908ba42f47228ab11cd127464e895e5090a110c22c845d17d24094767904b07e22f7a5f4cbe91e3a40d475c9011255656d43ec4be9908a323473d8bdfa4120efa5a7ce5113a3418c797884520391a26134804b0082011c0188011002a16c42cd85ef11961a2431c864913a22d3c6fb8e371cd2127c1fa8449175b195c9534b4f8c9227442378b4f1e3a40d495587db10d24d3c5b79326969f0fd442291d702da2aa49438ef293a3409472d8f3907ea475c0b187c52d5d1a2638486490c76409472d8f3920fa0fd422383bf23ae21340b8886b200211e4398857f210d18ee31d8df71c6e398424f915107ea15ec8c8463b8d1240ac31d8f1c8d130fd442283bf27fe3d02324cdb51a62365c4228d568c7308bc300860307be18e231dc17319cd18e6233864088bf4acc8a843df8d9a006400985a90c021824324842d25260d0e290937e85ff148c9bf426984d21c8c397804b0082011c00c8013002a16a42d886010c12180c17f85192bde498c216846113a22d9c9bf892723d10bfe17f82690e4616a430086090d6a180c2f783430d9a117c31c83df08c61a245a746398032004c21684852cda41ba22fc34308be08bc02080470b52180430185cb272e5b1c22e80bc86870bfc22f82690e461cbc39d822f009601040238019002616a42d886010c12180c2cd83430c7618e421684850c82146c5b389d126fd18e60258041008e18e420e84430082011c0188bdf29c22eb45f494f91d852fa620e803117f6015c264960b2bd52f7e6398c771a6239145fd84c9169f249c27e463b84d21c8c023801107ce0fa422c86cf16ce135c9bf434384d21c8c00885ef06860f9c1f484590d9e135cb36937e8687117c391804b0082011c2d485b10c120d0c31cccd519a6249c5a7434380820bfc22f87230e5e1cec11781f10096011c30486032a123234a878be90d5212a41a18c5d02e231cc63b937e86870d0c31d863886871dfc3c28bdf06862dd217fc45f04d21c8c397873b0096010402380190062004c00a85a90b62180430486b50b361b2448182bb05fe46bc837937f124e13fc0b1842d23d2132426b8c4d169d32366ab83f11e4931365f48bad17f6475c7224bfb888645fa5a7ce371b2e49345a74be997d23b0c7228da31e4a414c85c924d1ef52fa61f88bada85e34c22a1d3871d75117e13480190026180430486030bde57b422f842d2cda150c2d486b517f641bc5cec6c909f9117e30182692bda1c8c397804b0082011c2d485b108d611945b3845f13a2249a5b3c5ef1196329222fc46b08ca180c13495ed08d21c8c397873b08bd28ce121900a88bf16c40208b6f083a110c0258047006200542cd89d126fe125c2648b671466402c81b845f1e952d9e7228d3122fe38da519cb6f08862d9c8159011203a3fcc6cb8f1d0afe05c45194b67a3ae058c8a249d196de315466a8cf71a3631dc64a8d1519d650cca994773a3ae404231dc79717d20d0c5c1463997c60d0c5bc445f82e2475a204c45f08ca101a134c015008e09a43b9863b059e18e420447738e4616a435a86c909ea4dfc837876389de125a31dc73b008e09a43978409074e0b0c31cc1d5235d102639d8603008e1cbc11781ef2c86402cace840904f63034602878118211026ace8bad173909a639d8c5e845f16c430086030b3608bc0208047189a2742117c26907da1bd436581f10096010402380190062004c00885a90b62180430486b50b364dfc31d86390ec61074293822f17625a048378979072209843a0835d0096058c1f680410b6210243b98b4f1a7e35346ca8d611aea58f46c94b4f9d7240ac78e90b91ee11dce02385b11c6d10260258041008e006401880130c021824301859b23ae10241df8849109e42f486c91d1093e347c6e68df5262a379a204c0471cb508be38487310e5e1e940d18a0321562d54802822f1e1e3d847f88e251b0e42e46738ea701663ffa117ca030756475c7148dff1c2237ac204808f0ffe08bc8b44763885a452422e84068c731bd4365804b008e0054550877323321cc439787a529d6068c5aa8ff30c7238aa31dc6cb2cb65a54b2c842c8c731cbc39886f50d96012c02380150ee64664a758a0323ad09a637a86cb03e2012c02380150b5216c435a86030b3609a43b187310e5e1e943d08639233a1dcc8cc82c529d6068c5aa863a8c731d8c30485ef259e59b43b18609259e09a437a86cb03e201042d485b10c021ad4301937f0c7233fc5b7476384d21bd436581f1008216a42d886010c121ad4301876f058a4dfc65a863884d31bd402580470b5216c430086090d6a180c2cd85ef04d2119c3b4875f2bfa32bc4658c69191a332a134c6010c12006400986f50d96010402380110ec609a416281c326fe5a5405e47638ec61e9439787310dea012c02385b10c06)) (q (ReplayFast.packedGroup 6 0x16d23ffcc9f1df114f623480950a46583222fc10705d62a2436a43139c0a37c40b48e4c860f55c4191833b16b506b604b851f2ae9030e0618e610b6238dc1d5859b027e37dc0d68e5b22a221243448e1d240e39a42f2849f109e436422f884d10d6218428585af0b520c4c63b83070822105421986051ca2111c2bd94b50a7a382c0b183df02b606940d885670e925684b6389f688bf142c38487310a7615f47354307a4d2193433193771ca106b62d886890b524c4463b85af18e6166c09f8313124e530a061c0c31c161a2463b859b0b6216bc2d4813f06260f7c94340c381860c0c344813f1bee16c471b859b0ffe501472d40c38aa61a2419085b11c6e04fc6fb803d075631d4638859b1c3a02444368e0b0182501472d849f22a21ffc8b5851102d22124427830708be42ec3f980e301ca030c16e86a5052e206c403891f035a01640ee87c090db264434443139c6e37dc2f487251c3a0244189886d1cb64544424884f0fe643644458e610a461c1c3ad87651cd639a42ef888f1c1626460c081b5252d223e24f803d075631dc63980c10a2252d40b480e510521604149844f1ca20d7cb648e44911721842f496011cd2222c38384150a524bdc7058e6b0afa52d2445c50b093e1d2437f87591cd615f4a5a853d1c16058c7c7815d1bbe069422a856690db31dc639906f10d90c4e6fb8e3706061c141898e0b0ffe396c436c19908761c8c2a646899c5608dc70e4639828a101a2fec04b054606444c844818cba39aa226c1c11c1504fe2d88e37027e34c401b859b089a19342408e6b0cce1984728961d1cd211249fa4481827e34c409d85af0b5231dc02586011cb6113432685fd0c06181424085b11c6e00dc2cd87750c7212644368689077d21b669885b11c6e0fb4b0e83f10cc6391428384592736216e9fc929c8d1316bc2d48c770096180472d813b0b3616c471b813f089a1814698864d0bfa180c24086390932322c70585112c5a38ac3878849109e42f486c853f0b021a2472846399a6200dc1e08849109e42f486c86392c3a1a2605986631bbe18ee8b08e68890316c471b80370096034c1d58c7718e6166c19082a303220d94b5f80f71c0e03ec04785110056032424c937f07821c144268e1d085a21ac221885b0bbe39a4231845d1c8a235c728444d8b6238dc2d785a918ee012c3008e5b027e120422646399cb638ac3878c8d1cc231fc705962d2a99180609d8600890334c4b0e83f10866547c722444d8b6238dc2408e6b027e34c401b8c7718e6166c1df8849217a113473093a126fe148c31c8e510b02197452046398866116c059951f1bbe4d5c722444d8aca3944219951f016639146ef8057089a4e0470e4481827616c471b813f1a6200dc0258c7718e6166c2408e610c724dfc06484ad295603e46458e5b02c6382c2b28e51086602cc8d48ddf1c8a0fc400393e88c731204730813f1a621c7467c8e5b0b6238dc01b859b0aca394421980b32352377c722845500b638741f8922b2701159601b83f52801120658e8c7718e616bc9d08c7f23aa4dfc291871d0eb61c1c3dd839f21dd04fe63b8c730b5e04fc9d0921b0aca47549bf8e451cb6148c24080bb015e39446ef84450c721604735863b2bb639a45589243264d19263ad8523276259fc26e84ef28c24b4a31dc4450c9a198423d8e692b6a219a31cc0af1bbe016c31c84672b2e39a231cc0af1bbe4ebc98c413f815e04fa1f4d25b10d104fe05d8ddf1cc204fc31c8e5a827f39442d8813f009638dc2cd84810af60fa472295f92c12069c1dd94f31c150fa6497806307fe0fa231ccc77027e16bc02585a90c0312e40c991b88acb12e421d93a1277e47ea240c5b10902486c05d965489030fb42d88e61015e02ec6ef8e512caa24bc03183e9853e089470581a709020fa41f28463232d12062bd845518ee31cc26484df09ae1594a30937f111e222c3f7886d1802029423e8e69049619342318767245d1026b008e1c87bf0a44067937e84d308e4780422f835e512a018c4090e621924134804b0b62166c31c80311e7240040b88cae806318e420487310c9209a402585b10b3600c478e8aa9266100c631c84090e6219240258041008e00c42d887090b3605cc1ef86891806365c7f9902b0c7640742408cd30026180400c8609085a102438e873104d208bc0f8804b008e4dfc293849121e2068cb6b8b548d1305cc9988cd487bf18e432483ed04d2012c02385b10b360f7c611884519aa1a2231cc4090e3a1cc4134804b008e006400985b10c021824384859b18e6396c63b8df71c6e38ac9bf849f02ea117c2858e612d2a0f7a204c64907da09a40258047006216c4384840918e6396c63b8df71c6e39ac24f8c8d1cc21a241ef44098c920fb4134804b008e00c400a85b10b3632d4611840902c618e48128f391a020efcb578849189a056c0da90bd034a06c483e8a651d9d18e6023804b04d219241f685b1184600640188013002a180430487090b3605cc0b68c9515523bcc9438c4d0c762f7c240842c881319241f685b1008e012c1348cb51846010400c80130c021824384859b23ae409466a8f1d206e4aac31c87df081243642169293198a4dfc290902a996b19241f682690096010400c8031002616c430086090c061c242cd8db51b2e355c6e383bf02e6127c4278c8d21b2) (q (ReplayFast.packedGroup 6 0x4d5c1b99220a1fb478c05e50978a8609941d78cd3084a104c20d86630c8a425c30842658a860a043ff83af206a1954132918d1d7209644f4866f075e075c24180bb120243f44e9518d84ca32242a14265875e334c66a8543084a104c1c0826704ca4224b528611016619ba8bfd17f231a2b943bb8ae0a31b1e043c68b1ea2ff2c5c58d877b15b9270e4c0894f146a270c48c50e183aa02726d8c6b7098d150e2a190e1050208743ff83af016e3354b528a6f1b623b922a1c3af0a8545ae1da83b10c62173a854d0a9163e1e24570499b933642c28a8c4250826184287ec0711b2d438613d8280a1531e543be8ae490330bac9fd48179196332a140c8171032593468d87ff050242a44e08a6f05fa42c658b879b15c142a64cd8ee594d633fe3c68a5a93371e3c3ca8adc90330a0417a82ed28210a061408817875e334c66a96a50a873fcc11b8fb4856f299c535879714b50a063ff828119fe3372140c3af0ffe19342a1899b0cc6407415b82810c6a2062140c395075e0ec4808844519123ae402d8fb529324e0440b82809913008420d81cf01550ade2a1899b0cc6322431a8ee5056e09c44f85061815e3ae215bc5431336198c6448635075e3b943ff879520c23ae4a4c82b727f25932830c3af076202bc6f38b6f14f53b961d783b1139e526475c80af1bce2dbc5274c89875e150c4cd8663203a193464487ff26f620661058229015e092c1d783b12022334c66a842508460ecc75c805b260a1fb440c964d05024dfc1cb87071fe60c4413149b594e629bc3bd8a5a933719bc1d780b91c6e239611c8fb48a871ffc4e0854313461e544d7454399121ffc2a188e50c6a42a44e248e5875e334c66a802d0042266c10d88e529323ae22a1cc890a861ffc4da89c50eda19f45288ee4936b42a43ff4543936a0ebc010841b07020e141c1899b138a4dec05586210a8532261da83b1138e172c15f8c89138241843ff89b919fe1e2c4de5061876a0ec44e38c891382171c2db87ff0c5e4184854c77b135d32262db83af19a633543ff96a5212e3fcc1cb8c88a13318bc2e35097876a0ec436685cb2d4a422615f90e0a0c30ed41d88b07138e2712644c3b5076232245314fed8d961bd473b4f6185b253527a5d5cb14764dea796c0bb21c53c565358a3b16353b964de878d135d3b26299894e9bff3eb411c8e2e9beb28ec6f5c1d506c9379e1d783b1010a101a15bc2b7139d372e58b833f14d536c60168019253935161d78cd29a3b0ebc66a4d1b805a006442d4d19a7f207ca68bc61b2069340681a8fb504b63ae267fc4250826240c52886af0c151a0e15d868314a1339e56383cf202132d637a8cb499bb337456e8ae10f162b6266eccdd161e1e5c58b4cdd8f221e345854cdb8dea32d45898783161533165058789144532d665a87870f322c6a65aca730efe29aa657c79915b9327e0b68f60992f08dc7114c8d857216f2645d0bd10a654924b2c03312c932264e389a298b31ae40fc4c5793fa0cbc5134bdfa406294a5adc325066629ba4c8c325065627f249ac32b068a291a45fc6cd059e0b4c3658c888fff0ec43ff899116b624d445f8a89015a3b82544cb5b1cd524d6a8d80b51cae0fbc72548bf96b639ac4c88a89016a22fc6e38037156a0efc2cd8037084a104c016801928de463245fc0b5117e372c11d8d84917f2f7c4c88a89126a109420d8037117e4b649ca87d10c9a196c8e39098917f00dc55a83bd077e1a9c02d844b043e06a484f932d1fda21643f793808353087c1108037156a0ef41df805b0896196c93687c724ba49ac433886b0d8a22fc12b90bd10a61f549b188ab035242c249ac7ff126a458485e8867264e41da49ac45716b626443ff8935156242f44338c4d1b6202d472b4c4d8cae509a616c3ef08a200ec1de92a7109209cc96b4c0387de114404590a925452f7e1d8905c96b708e47f44a898ffe41da4d6c49f25c924d61d88e4b016a369a447c2391fa5222e32b90968fff222c059899101760ec444787ff07da371c82e90970116108c209844f1a32345c77091610fce1fa43f7884b29c21f5442b8c2d210d1ffe05d8dc7076241741d880bb0ffe2644059888f126a543453d8a750076425c9b492a3146614d465d9086926b00ec1d889351512015c1f88a7514f626b43e9885500e6047c27f84c9263650c47724a89848e418249ac2471b95223e4478934935b108c20987db29c2091c9518535211124d61239094911f106c1d895fd07da24d43e987e7111e369c6a291951b09223e01d83b1111e4174770826f218124d601d884b077e166c868488fa5b2431c76447ff8ffe222e05c8e6a90db059c43647ff89321ffc0158019295628cc21181992a061cec1da83b311161c9c1238d1c9117108c0cc9503111e02ec9668c57192e327c445488f876a0ebc1d98cdb19ba1c9a3ffc9911466026424c80bb084600ac1d8888f02c626b43ff905107e24d6c42490bd126a59447c8815b016606949108ed4926b00640158a888fff058c00c802b02e605b449a87ff151304ec15180f6926b1264211802b0762056c05981a514ca3ca474083f1244224d49ad4a658276511a4d6c163084a104c20d8dbb18b2315c0b9816d1aba35c425f8f651ced223e24c888f10e126461d79036911f02ec1d8950e91170ec4a86887090db00f44d648078d6a) (ReplayFast.packedGroup 6 0x339e6738d1b159d339e2cd802d0032541a54bc36d0ffe1e5407083b507624fe447f8ab9138e2b3c50586b115a60a0c16c8a990d8a081c1dc8a7b09f624649428105218926d61d783b116dd26164c283b912f51cf61da83b11506271c4d3455587722b3a29ccaeb07722a8a140c3af07661afc263418dada2281406c891281c31ffc14080e1031a099685489b4831b14e454b86c9031a058c2118413076a0ebc00c83b300561ab413280b71cee1c9c37d815f013a1552385c5a314e61e1453345558aaa059471281671c0115567878eeb02d637b2132c413075e0634212816308362a5c35682650e7a1d0c7b2853923c20dca29ccce7152e06340b18019005614e2070ca9711fe2a5c0c68163003200ac0708539a7c203fa070c2810e1603844fe8a6f152e06340b182650ffe0ed41d783b323a258641b091090d62294c29c85548e172a5c356854f8d063fb2070ca97031a058c132842308260ebc00c802b19ce33fc27c854f01fe1c2c0c681630032339c0158a9719fe13e407f84130846153c1d78a1f1556038478d8ff78a6a2b8267fcce7031a058c13283af003200ac07b8ff7125a287c67f80d91e3d3fde0c6816319ce006401580f723a209941d7870ba0661ffc385818d06820ebc78d922b1fed33fe0c6816319ce006401580f7125a287c06c91d299cf23fc54b4cb5996a2c3c3ce8ae0952f1ffc67f899b19fe06346738a970ffd339e67f910d24b6481c673828b0d723fb292dccff1dcb266c3ff4cff85021ffc5358cff050229ac88680b71fda1ae47725207831a058c00c802b240e496a886c7ff0502336e66d910c99ff33fc537520785021ffc14586b91fda481c14586b91fda336a772c18d02c600640158ee524b703fc25c818d02c6006401580ff0d6e0a0413287ff0e7a1bd466d92069dcb06341408265075e0ecc67389fd05be1a7c772874306424a2446489872d5636c45294ee58ffe0a040c680b71dca481e539878114b53b9637a86cb02c6108c2098e770d6e1522673c7ff076a0ebc1d9878319ce1adc2638cdb0d961bd405b892699cf06341328ee50e86481c673922b831a058c1328423005648ac0af928712f148ae1d7922b0476409c0b48f72a4573ec40b48f52a40f09941d78f1f031a058c20980191dfa02741208deca3a70ebc11d8efc9dcb06340b1962899cf2abc0708a22952f058c2118413075e00640158cdb15ba1b2c37a80b71cee1adc35c854901fe2a9c50d85350aab038478d418d84ca0ebc3ff8555031a0ed42da86b51dc906360c68a49805a00640fd49b9876a0ebc9f6418d8ffe155413291d3031a29244cd455584ca00b400c85552a0e1e1e1da83af19cd168e4dc879d0f0e2b922aac7ff152e063410e85550b4632d63c9879515b12a5e54b84230826453c65a4d19805a006468c81fa94931ffc1ad86b91492336a772c99b031932be7728caf15b13b963ce879b1615336e66d8ae50f062b7266dc79b0f122c6a2aac18d0ffe29542aa49b996261e2456c455593721e744d744a3959e1e6c577418da3a600b40c6801909460a0452f8265075e40cc2aa81fa996b2ae435885468aab0d6c2fc8a6e89470a043ff84a314de3b94251818d152e108c209802d0032151c35885550e1b2ae40fc44a3831a2a5c29691d30502151452d8a530502297c0168019094629ac52a950689471a9c14082650ffe1e0453984a30dea4a2439f86b913f9063613283b5075e0634403828104ca1ffc53783af20661c347f9418da3a62a5c0c6828104ca0ed41d78cb519b60a942da4cdb94de1ffc016801906be07cc9fc8a6b0eee42b45394cb5876a0ebc9884a97a3a60a0413287ff075e00b400c8cdb240e29bc3a1835b03e607ec35a8a9727f21cf465a8a6699b7481c66d5209879e2bea903c2650ffe0ebc819870b21630ebc8124cdba3a60a0413287ff075e00b400c920721621d0c1ad81fb0d6a2a5c66d873ca163481c85887fe8b4709941da83af0b46339e35785b48b4700b400c88ff03f20ed41d783b11572271c3588b030b4613ec2798ce7151d168e579858b1556287c2d1892ca40f00b400c8d1b11fe07ea901c3af206547a61da83af0b69474e14082650ffe250c8e991e912ba253c3ca878912be258c35686f50e7947a6140894323d21ffa8e9c28112861ffc8e9895d23d31e6c4a751d38502250c8e882650ffe0ed41d986c9129e1e244b180b70e4e28528e8c42308261532093c98b124a2c2c5518a17020a0b7c06e8126a3831e0458551b988461ac4ab05191acc64e3a62cc02d00321ad462c518d870254ba87ec0190042075c04350e18702098a84cc4130032438284bc10513b13d2e4af895d0f1a253a644c3b5076242624f9c3b50762271c7a586688a872bac2fc8b0e86e727ccb15428184ca104c1d780192066075404e966284cb1ffc1d7854306e6407413283af19a63354b5284230826006401581d5039e28242a6815b1c6e40947b8858102da253a132c7ff075e0dcc80e865d0a860a040eb8265084600640158ff3293a07540e782f905da03dc0ad8f1d1ee2059c4ac895d129e18d43c0896286e7150c140838104ca0dcc84480b304c50dce33183af19a63354b52915085030ebc1d890110a860a0410e87ff08460064010841b0056322475c81d5039e075c0ad8f71212e407432e90fd010e0fb49708867217a)))) (q (q (ReplayFast.packedGroup 6 0x190453a861b16d94a465478a93221a1dd453d8a8b0d321b4c463899f168644860e789768e7b2a3c54986e7221a1dd453d821d05ea535454380b70f661cf4545869922424d24463899f25222d0c4e9871b12ed4d2698894c2a2432a2c34c910d0eea29dc2ab91210dce44343ba9291278e4d244e989770c2e203aa6aca8f221a1094209841b0c9a12143da881b25ca190430593a2a987075c48853c786fa15849e354b5954e526654583b915dd522e48883b9123951be35a86b9141d51761da9614a8ab0a2ca13c6b90d2948663649558a3271bd43569192995f155c55f4a4ba4321b5434e8a048e170c94525454581ea151215bccaf056d168e38585a314b54ffe51a8a310aae292a9fdca570aae29ca9f6c0190056252407c8a02a24f0064015912692830ebc00c83b30056250426351c1a3821e143bf8adca383470456c53e98d5a3fb29f0c0ef0d6e15129efc6b71fd915161d783b30a8a131a44ad0f711294f563bf879715c94a1e1da83b126f2171a552c6b51549187e30f92871625187e30f862115f54efe16982c72d4d4ebe50d89d912514e8ea2c945d20e54e3e2a98557266e2aea9c3c5530ab6155c4c99337158d4dee2f99369066a28e2992c69f26494de62128019004e008420d802b07625b1cb608640a6d300b400c80210056591c2f98958a6c707b42a15359876a0ecc145956a98af4a1462b53518d921b2c3db47fd84b2094474d465f88ea197a33ac1070fea1ff487b88d3099e19d4988534585824d12992c2df264a486299bc3b3076204642734751924224c448c875112514c4617586d492030bac1718a6a91f31a9434c8a1a8ea31a64886877522421b9c8868775168623e4948890126221c6c30b89150aae1d42948c62125212b0e99b8a5715864f4c5185337a65e243448493d312514cc6376836b06520c2a988c20b2ba94c2e41783b307620464a2a84e6905f20bc8868a6e84cb44341328b1ea5cb109420983b5075e1abc59945438a8617d62fb85f515e54b5e5878425082618444dc8a17068a0c22959c55915954a1e30e8b0693cb186c4f2528586760ca44fc483d8d4220f292bc42724ad33fe0458cfe871f0e3cb07470d870a1c3293ec037266d49ce0cc93baa4c31aacb5546d785ba1b5a432c3ad10c9496e21f8612a4a7018ca8251a9886646a2915c2eb27bd2f1e19f8bc6833f14640cf520780760efa5a1c77b168547fe23196b2a3a71164a89517f866a5a6a885c43122152dae3568b6aa263118cb46510d8e120e0a444c3ef111143161459592a15353c49d146c184421b02787c06926f13bae22895da881f114c2074ee58ba64d62260c3ab0981346620191fe99ff11148984ce7887657020cfc431033d144e2298512996b557483a49c3875a522a1e1c6bb0785206e1da83b1138d15562aa8a98870720bc2118413039a0e0c52d8cb51036153447f89c29037073447f882f039a0e0c52d8cb513fa206c4e14cb59a36297c07084f914a60ee427d8a4e938727f400c802b121a270c52980fd0a66037479c49c39a36297c1d783b30d6213d42638ab9149e034c4d1812380e2048a40dc82f070607343ff8a5b0f22299c68d8a5f0d4209945398c8914c6108c20985470332060c27c86b109ea42ac4868ab9149e289c16e89a3065e494a1c1c1cd04ca108c1d9841b0762206c16682c5070a0e0c1bf870d073a2b9452589970aea1acc2738a2315960cbcaee481b839a0be41d381d51035209e1d783b30d62131a40dc1cd103623fc1b2481b865a34621bac423083606e44a8433386920ccc49f41cd8ffe07343c6882f14b61ffc0e6878d084600ac1a3816322fe33741c281cf03ae26040ad89190692074c51a82850dda0dd4b4d89c3106e154c985948324fa18d4569820713bd0d1e0ea894e865b0dfc176834b074d0736132882f14d62c6c1c281cd05da0e9c84c835512ba00ac211834b02be290c20981cf15ba15344c78537029a0a8c0bd41cd943620bc53581cd068e206a0e6c82f14d6286c0e6832d12524f5406c881b83aa2572196c82f03ae29aa0e9c385104d07364178a6b04ca2c6c1c284230056206c36d832d125207340e9898f02b62574b4d882714850cb61328b1b07620cb40828107131e599c561432d905e29ac50d81d5065a2572132c7ff0e9209948bf4bcb86964902386c42508460b3c1bf965e84cb099438684fb09ea24b42778ae111fe2aac5638a1f0aae041c06e82dd10ef21dc44a470d9a3609943868a8e84cb346c3ff877b159e1ffc3bd82650e92108c2098019083600ac5e584fb09ea246427788ff1532151c559856f141603f406e8f411e721584b0389810392253a5e5c7ff0ef609945e5927915312f2e3ff877b01c20ee453d42658e9209943ff482f8ffe0e54417874904c9221e55583b915e520be7728d1b0ffe32d44438b1f19122c0c36288ff143e0a0c16c870d151e13d45558a97157213bc27d867d158e24b45e5810713e249cc1b68207105d2a5e016801903f11c3647f8af301c200b400c83b915561ac438648878ffe1e547728887215232d4aeb867d1572339a443cee5110e2a5a557ca9315ee0ee455748878ffe1e5407083b5076242a44ef966706da2acc3638ce727f223fc55c89c7159e282c3588ad305060b6454c8207077229ec27d8919020e221a54bcee50ffe1e544ef8981152e) (q (ReplayFast.packedGroup 6 0x261c0aa91090d762aac56f83210dad055614987ab221a24d46fa84d3138103be04487ab221a075c08880ef125a2c5c579881907722324555898702aa287c9b9824d83aa257a0aac7ab070a108c17693b50d7e0e9c151956081df02240eb80b702223fb49ef86970d7252d4a6988e101de0ee4a45946f25120bac06e832b117503be502832b12d502261268089067e093408880b701120dec19c815501de51a450542b38d765582077c0890222093419c80ef02aa0b942118413016e0dec3ff87a30a9a23e432683a90762286446388c911a222844468893067a23bc49e853713aa5a842c38717056627241f784710cee1ba43758ad50b7e20ac827433d822202dc044837b049a0ce4a348155816e0dec50d82d902aa49ec1cd898f06da26dc4f641559082207c7b040ef849a0ce408880b701120dec1da83b31d8a03bc50d82d9067a290c88486bb15de05541cd8841103e42720aac38b0e0202241b78155131d0cf616c836b27b103be126833911f2044405b808906f60b9436a8ec5049a0ce447c8111016e02241bd86cb076a0ebc1d988c911a6261c4468a2f067a1aec88486950dca1c5c2968f61098e27e4077836b11b2241219ec8c9111a233c44e8089049a0ce447c8111016e0dec19e8a0f0bf220fc38a433d9192261c7b04339849a044405b808906f6185419c833d0aaa1a7455382e50d321b5446388c911a61b6c4468a2f11d62384380891a8d3b0444a4c869d05ca1b5446388c911a61b6c4468a2f11d642d447086e512370d3c18d927b130923ae376933104761c52470ca2d077228e219ec7ff0d960ed41d986bf01ea1a5414086e50eba1d64296833d05ca4f0219ec02d003207dc861827113d90ce630a824d022202dc044837b0ffe1e8c21184130a9a0cf456e895d0672290ca4c8aef0a6e0dac55386a1123603cc4708929145e2366480839a867b044405b808906f61ffc3d18615049a0b9434c86d511a628bc19e96dd016e1b2c1da83b322121a5437288d8867b0b9421184130a9a0444079927b0679239e4a483b912a503ce079828091b3239c46c8a3491cf1a641728a191192223438b8537127e23661b589d48c2b0224126861503da1ec613d89bc8c2b1b2c9ac86e5022202dc1bd82e50d321b54464888d0e2a17bc4dc424d822202dc044837b0ffe1e8c58b82e5143223244698987145e1ec446c824d0c2a291a126c2e50ffe1e8c36583b507661c0488493590d2e1aec50f8aab24c21b5c126895e91b31e8c1908b5b148e0e2cb5147b1822202dc1bd87ff0f462c5c1728a1911a628bc46489870d960ed41d983b115e60ee4555909d143e1afc8848695148e1d6c30a8321064e23644af80f505560b04a9d461586d60e6a126c1d11259022605b8111011229bc9ef835317bd022652d811114d61e343d88a5f0c2a23244c3888d049a0224513424d94be0ee452983b50766442435f89fd05be09323d8ca5b0f1a1a6438486cb0da623244c3888d0f621c041c5935913fa4f4419083188f6329bc34c882f0eea289c3d88b5b0dda42d448d8a530a5a14dc14080f512851ec64fe8c5727a1128e10594568437086c099433d867a26121bdc99b1fda4f7c35a84a307722a643cd8aa686a71ad47f643398d960ed41d9870122124d6435f94b4845b02dc19c41118b9e02dc1bd8111045a0ce63d393e9105d08b61bd85cf0222293c53d8a8b0f360b943ff87a3151e08b419c966511a628bc1a9897724f60c8419d88d914010d4e1bd85cf0222072c116433995162a3c52782e514f61e6c53a8533261a23444498338867b4c2c27e433994f60ecc1d885830aa64ce2116c507149e29ec545879b0ffe1e8c54783b5076608b419d8329140228ac35f9108845b29ec5458a4f0f361ffc3d18a8f24de5a844bb89b713a504465278a7b15261e241b887ff0f622a2c3dc82e5045a29ec54987b115160b943c480b708460ecc20d83b111ce0ce453a930d118e43dc19e8a6914020c8c51583530aea25dc088962114ed0cf60168019004200ac19e964486730c840168019004200ac9f088d92c8a0ce450048e7876a00b400c83b3004200ac28386b721ca1a5437d8a2b06460c9c50085452c891ec63c487ff0f5a2a3c19f87890ffe1eb454787b111d628bc473888d0dce42d453a928105c613e448847b1a7922d0c2a985570eaf25dc99b8a768b9f0dec527827f150d0dee1bd85cf03ae02dc7f686b70d5a141a2e7c37b14f62a4c2e787b10ffe1e045b58a8a8b9f2a4c54385cf04e6274a2e7ca870b9e0dec3ab8a7a8b9f0ed41d886170c36173c54147578f0a1ffc3d78a8b03ae24440e782eb143225dc463855b133e1d5a1bdca8f221a0dec3d48a8b0d321dd44d381d712224c4446386db084600b400c80210056073c0ea89772c8a056c8bf90ab1455269e54783a322191cf60eb850486f72a3c88687750846106c549873d134e2db42b78a7706f64a4454586990da6231c4cf93c722414a465418a9314f6155c212841b0f662a1c320861b21190dee5b68a8f221a4a445498a7b14ee155c54786e7221a1dd454587b505d245acb3289d3118e0deca8e4b6d951e2a4c373910d0eea29ec5b68a8325222a2c3da82e922d659944e988c706f6267c3aa8b430aa64cdc4bb52918f664a1a5b6ca93151e443453d84250846104c20d85b725221ecc2758a872912) (ReplayFast.packedGroup 6 0x1c5c07b8b6f03aa03cc8dc84230056073c0ad84130a9a044405a92e51406239a38bc39f0746073c0ea81d701e60be436481110032008401583b105161acc15580f909d60474a20946121f91abe211802b03aa073c0ad81d701e64434132899311fe2b844af84230826153407983b500320ecc01580f7143e46e43578aab2212287452346af81e6044435686af110d1b6e3648425082600b400c8027004200ac30891c903e61e9c1a792408cef03cc2f783b10222510403787750826206c0f6808125ca4bdc3d395a3196a11d433b8b1f160629bc4968621120e27c440789928cef19dc36d8a231426241431089071392203c4b646db8d4a3d843e687148cef27f448686a505ba2ca438a447588ea29bc1a289fc88eb0cfc19b8a1e86734e8c4f441558f122aba079c3b5075e03cc19c8aa509a603cc044841b08ea30ac4dc8019005605543dc447588ea044400c802107624464a20447581e607b4088833901e60ec426984750cce043ca208081016e022433b850708260ed41d783b30d761b6c26346778762510404087750b36108c00c802b01a6555407e80f709321aec0b186770e2e066c34e8dcb264a287c19f89fc8e2f0ec48c0944e88eb0ebc07983b509a6022487484748cef07544a04659858a1c3219cc4d301121ed426980f30222104c1da83af08360ec435a85b50cb20ce4b534659875e0ed407986b50b6a1964088802d003200841d882c30e2e472488286768e2f0b4c16186cf0452020428246eb9372504232cc4d3011219643da42b385662c5a373c027004200ac5e594108cb3134c07983b5075e1ad439885b489a702243ff854501e60224132833d8d6a5172079c0f30176022419e87ff19b6099432c8111076219dc269873c867b02dc32c8111067a022420983b5076219dc493871f0db71ee435ec1d5160119de67583f118a919660798111067a02241da83b3076219dc1f886db016e315432c86671b861b9c3dc872d0d791b9e3338dc307620e8c05c9509049234c232ccc55016e0ed41d983b10ffe099466d86b70d2a19643929509213235fc11e8d308db703cc36bc4130836121233bc0f302220cf40448413083612141d88ceb016e00b400c86770cce1ffc1328cdb2d4a3cb40fb46778762416433b86bd848a542233bc02d0032566c14081fa8cb31ffc1328cdb0d6e1d0c1ac8357128115168e08b1b27aa2c4a269c423076a0ecc20d83b1016e1c9c0e7857509ce0b0416683a685270adc3de87fe81e70cf407986b707620444a8c83b50766043c34a8089084a104c0168019004e106c14984d30a8a12e488b871f0ffe4f5466d892b03f227cc8e08b128a8b0ec4088833d01e6043c269869d082600642a2809d0486513a2a2c3af0d6e0ecc263802d003203d40fd44d38762546435b83b5075e00b400c83b30e4e5664263429382220cf407986b7082600641d882931436151404e944f048e090c99f869d0e761b5a079c0f305270a4c52440f387620444269869d01120cf432c944100de09943ba86771636288c34d86d30d7a234414080f32222034c09289308cef0ec408884d30d3a022419e867714361af436bc2a3050119de1d8811109a61a74044833d0cb2510403782650eea1a6c36988d1222219dc50f86bd050203cc069812512591af6132842308264eec9da87b88d3b3ffc1f78ffa8cef0224132877502220cf426986590d361b4c464888d0dce20f232cc2650eea2bdc5778af30d321b4c37388c9111a1c5c2968659141e0a0407980f5123a254cb668ace8cb30ec4a2095cd108a02d4a2746158b7e2b9495989968b7f16fc4c0855712f916fe2ad8561156514e612c8ed289a7022413281110846104c1d9841b07621ed43dc81cf03ae07542ba854d0a0a139c08184d315c224b458b8af3163e4e1c175869b0db20fd41f8903e89a7108c20d8089039e15d40ea802b02b60e54190838b21fa02d42698f1515ba263cb24895c89a70e9405b83b5076201bc05790fd138e1a641d883b30846106c04481cf0aea075c28284e702065b4c3a8447596321ee219ec08907660ec499c8423083615d40e58506829b522c4894089829a022419e84250826182c20d848502220ec42a1933e871726d4088437b86f60fc41f78dac86f736941fa9042867b0dec1ca814d01121b2c0888413076a0ecc20d8485056e1ffc1c5833d27be1cb429c855508ea3ffc1918adf11c10e2e36586f508e2053408883b1141e0ee4502951927bd0dee1bd838a88e30ed41d994548717053404484250826106c58594b514d64f7c3d287ff0cb2121430787ce86f705340448111067a4f7c29c8bdf0f4a1ffc3cb855486a704441d89518829b05341a9833d81120444209841b07620ce62429518856717dc585414d829a022466e87ff0f7e0a4c00c802b02ab075c0ea80f702aa141a0bcc3a30f7d055621182b2829b02240888155221a1dd40bc814d142e23e45058a1b08ea1b4c4688893221a1dd419c81d512790ce629b8586829b02240a64179811205543df910c82ab022450f814d8d7a03be2128413076a0ebc59940898d961094209841b016e02241c287ab03ae1ffc88680ef06a624b458b8155143e0bb41969359074e291c37281cf03aa0c847b28ae11326257c082814d061a202c41c857d02f105563d581d7221a02dc1a9892d076a0ecc34f92891192))) (q (ReplayFast.packedGroup 6 0x106c04484050846006410093b509d202742b781cf107108063d2842307660ec49a281d70a02073c8ed4155811204a452441238112048c094c3b5075e201a091c35300e203cc24187ff0a8a1b2c37a8471149101c65b5838b056e1ffc2d182b70ffe0ac441586c906a60ed400c83b3004202dc241914f1a361c9c088815509f213ac413808701a601c45398af71262271409188ff198901c6211841b0ade1b0c1938a3514b62acc48c89af050a0ddc03882e3020e04a43fa891f0402080c4ef916b15a50c9e3c489a3121a4fec0388dbc82ab055408842b785621b240448353076a0ecc3d6872d0826106c24283af0032101414742b190561ab4044835308de104c20d8a15056e1dd43d6848523d213d427784fb08be0ac43858a7285634de494386c309a60c9c51a8a99159e2acc56983770de2121c353861b056223a43a943278846106c2b7854f0c2a4ffc2ab93fb064e071c4a5454fa11a186c51e88910b09134e3618ad9147e2bac5518925157e2bec14286f10d4e162c08385572255117e211841b0ade4de4803900508be1944804445f95b232bc58942b781121ffc50a85a3229e346c54b80890e86006401594ab25e5049e9c78ad28113117c1c584d30ffe117c37a86cb08e20d4c212842308260ed4013841b0056022424182b7070a02dc9ef91172d4a02e40ea81d7039e0e9c893815b024e280c4a7879712b9134e22f86f50d9611c41da83b30f4a1ca439896a7221219dc663445f86a6104c00c841b08be199c38e8485277e134c35782bb080a13d427d8a6d0bba1ad4a3344d386a6117c33382930826106c24283ed0e5e0ebc00c84d32d4e02e40ea95871845134e149841b08461b3c5688d07039e185222fc3530ffe117c26984830a89117e3ff8353005a006420d845f24ca180c8a7950688bf120c3e64353805a00642a7881f06a61ffc66d85a3229e346ca834353903e153c390829329e2117c41583530bde1c74b538471119619dc7ff43538a9e207c390829306a658bc35691e9010a1c5a41cc61515f920ae14686fb0d5d117e40f87210a9e0a4c22f802d00320d6c398878703f51c8619e872106a5207e0ea845e8f9b2dac2d141a9835248fa22fc3af07620d4c22f8751816a101a22fc35308be58a427a845f0ea20d4c2a784230826207c3e687ff24e60d4c2a787cd0ffe0214b1486b7005a006401591eb10560b0c35a92b703f11f363e68cda9057109420983b5004e106c88b8e770e3e1ffc4ce8544903f021423a47cd8eea151405b899d084a104c1da80270836445c39d87a385860b3c1d34751ac5e0d4a22fc54f06a6117c3ff875103ae13ec66d475186a60ebc1d8840706a6153c22f87510f4607643ff802d003202145b5854528ba07da3d1c7ff08460ebc20d802b0762073c66d80b714a21abc277840705820af437d856f015e057c0e247518a9e117c3ff842308361ab466d81cf0aea153c3ff86ad0a8a336c35b83b30762140427382c1059a0e9c39b867088bf0d4c6f38c5908be0d4ca2e87219bce1c5e016801903ed117e2a784250846106c38b845f0bde1c7439887290e420a4c0e78575016e5a9c36786cd25ba18547c48d0912c6256430d89548e43006436486af08e2232cac38941191e33c4501849f12911c5e211802b2852057c0ad86fb039e1abc149445f8a9e1c5c1a995bb010601bc3ba854f07da0ed41d783b326f24e8c39086b709ea131c27490e91616034c55f8aeb0d36117c4924721876a0ebc00c83b30056486407c8a0318461cb238bc95926f24e8a186c7b114d50a6614c93dd06191ad635a83b5075e00b400c85b50e624722357c6c90d5a39da33bc991144e0cdc4fc411987660ec428081d9023250dc273454f8d961bd41a98de708ea316473b4475875e006467a88cb0bde518a1c5c6ad0f42153a1a9c111076251041a980f30032008405a8145010e0bf407986ad0d9239dc08883b114a2513c39096a70f4505562aa815517bd0dbe07986af105e0e2c00c80210e2e0744043881b0d920444212842308260ed41d9841b0762546436e86950cee11d4a3081ed0eba184c3dd87070cd60e1c325436d86de0db44b4464997de1fd2141c90d13fa273c5318973050630a223ac6770d5e20bc1c583b1022203cc36486dd076a0ecca8c86950032008438b81d1010e0bf40e384250846106ca3086490eba139c3838615062211d4802433b925a0cec482467781e61b24357882f02220ec436e83b50766546434a86e507160064010871703a2021c0e3806f0eea00ac08e84eb0ea211d43e686770f0d1f36088898517be241c0a6475182220ec40798717038e0744010802b023a13ac357882f0716006404380b5289e01bc3ba8425082607b44c28bdf029a184c4838249267d1c5e357838b01e61b24212842308260ed400c83b300421c5c14586b30d2a15344ca8145010e1d4438383890f9a0a04a30811909fd1f361c5811107621c5c2128019004205140438413016a513c15181ed0c261e8e99f82490d391d46357882f0716006401081110762051404380f30e2e109420987a725ca182c9b1933e8e7b108c20d875b0add1c5e1c581450d5e20bc1c580f30d9204441da80190766008420d802b076203dc8e88827010e0bf4a8c86dd09fe1a540ec8649266d1abe0798111075e006401583b103ae075435787b30746) (q (ReplayFast.packedGroup 6 0xa0607984831bce0ebc1d8840700de020c04e8071105e1ee46448123049a24041408a6b14a60ccc27488d10506295a140c0f30906379c04e8071105e1ee4644809d1202048c1d783b101e6101c037811900e20a0498584e912f62a7455381050d361b62140c09d120203cc1d783b1080e01bc0418123049a01c441787b905021ec2141d111265d0a06038809d105e1dd4199829b11a20c84194834122224cbc94a8a31129625f4380831a849b03cc08c809d00e229bc55589c1162e24b457984e905c21a6c56381070db1048e04e8071105e1ee407983af0762101c041806f0232126428082b7024629bc4e08b17125a2bcc5dd82e1049a2342091c0f3075e0ec42038083013a01c441787b909320adc28084230826151c03787750246240412688d1079629ac4de8add131e2bfc29992950d8a080c67e8648849b224c8888071013a20bc3ba83b3076204ac0928103020a127c27389810aa6160a091c0f3075e0ec42038083013a01c441781190eea24a4486891d055e23f208cc071013a20bc1d783b30762048c1268281050602dc2418119080e020c90c87b90ebe1d6c9bf866a85070a04038809d0f7e20ba08cc24d04ca09341f6859b0232058c8eb80c3023209341d783b10906101c041806f00e20274417828102461dd41d9866b1372071c3dc850115aa3224273828306da040c591833514964ebc553433580e20274417877511a2234c8888a2f02560cec1cd4119849a0ebc1d88483080e020c140812300e2027441781190f710a0612683ed00e2027441781230846104c2a3859b084a00b400c841b00560ec436486dd23d213ec27782811bce0cd432680b7045a198473b856f03e6211c1bb80f903a6478c9798f65070639346f9803d27e90e0e01d91d727ea4f3a1bbc071013a20bc36e824d23d20a046f386e107da1b6c0c7859b02c6475c09f433580e2027441786dd01dd0a061268071013a20bc36e91e9084a567a126c071013a20bc1da83af083603cc1b786dd185616d2091c3af076a43a4038809d105e106c0918c2b0cce53b2091c3af076a43a42f786bb0932166c038809d105e1dd4016801907660ec41b784f71bce101c27a84e900de1ee43df84750d96442432686611cee07cc372875b108e048c07a84c70a5a09341408a271212290c19f9684850301c404e882f0eea2d6c38c88df0ff20a02199c071013a20bc3ba869926221b54172890c85032b0c480892927a62432126c071013a29bc13d89c0824701c41b783ed013a0d8c1dd884d10d611ec7ff833316b6291a04ec1d5013a443412687b30f56048c079848309ee0ebc1d8840709d2108c03884130a9a108c20d856f00de1dd401581cf074602d430a815b1f12252c4ae88f705d619d4997424d83aa048c03883b5075e09348a890e8849b108c03884130a9a048c1a984f709d20274886824d0f6a10943058377074644343ba9007066a252c4ae88f70d324c444689111070642ac49f832f050224f21c1c42300562b7c0af4335884600ac19a81cf02b50cd680383350846106c8558a31146a073c29b857112de156483f437782460d4c27b84e900e20274886824d0f6a108c015832726d2073c1d1815b21560ddc2f98ad9157e28fc4c581070dda0cd42ac880a86ef4da45678aeb15de28e49bd8804849b13d4091409d824601c404e8b17049a13d41a9c0710826106c242836e849b5b3c091409d80e2048c36880f3049a120c6f384f7138224b41748353013a2bcc5dd88d1222213dc49683af0762101c274806f265e2b1a04ec4831bce108c20983af005a00641d9841b07621aec2038659098e13a4a24938903e603d41d3895f013a1eac0e7915f0ade18547c4435380e2108c2098346849b1b44079812300e2108c2098cdd09ee24b41758a19049a0d1e0ea854c849b01c409186d101e613dc49684e9158e2344888824d143e0a0614080d32455093603886d101e6048c2748ac709ee24b40838cdd049a0bacb4340dd9292063447b80dd12790c9e49285f312390ade2809437266d0ac6105864483a7074c5558ff712bd074eb038ec9129107363289084824701c42118413003200ac0eb81d50a8e03e409183a3221a2aac496895f15c2036c29a8f3882470754211802b039e056c00c81d701f201c42098547039a048c1ca81d301e6099450193ed1e960d1c774895f11ee2574b1f85330ffe04141e587ab0562256438989b912a5074e0ea84230056073c0ad90ab0032075c07c87a925e60e0c0e941cd824601c40e64265875e0ec405c875083a7108c015815b0826151c555895f148e2b844c98a1d143d07360ea84230056073c0ad801903ae03e42098547084a184430987ab03a6568c3ff81cd1e962aac4968a4715c2264c06d87f682ab08ec781412380e20994209841b024603cc1b787b30909048e1d783b102aa18e40aa80710846104c2a383af003200ac1d881d501f2048c20342b192ba23dc4a49283127908062ba921709cd048e1328395084600ac05a83a303aa073c0ad8a0327da0d1c0918ee881131b242128423003200ac14586b31cee1c1c1a5808925e5055603884230826151c1328423003200ac05c81d7074607540e780f902b6280c9f68933129e048e4b192ed12bd02260ea80f880e302240948019005a07dc0aa835300e203cc24186b905163fb414984130246) (ReplayFast.packedGroup 6 0x156481289772956071c0e6402780e20ebc815846f07660ec40798a7b1566139c16682d1004e0ec430b8071075e2dbc0578eb904d609644ef4027813a01c407083af004e40cc3309034804f03cc1d983b11566139c09a8919266e2604168810311e229ec223807101c21dd41d4821b25820adc43488670a1620b443085d50bae158c1be875311d222943fc8071075e0064013802100560ec480896c107e62b4c09582ad0b7903ce03883af0af603cc819821b056d073621184130399086e03880e10846104c93983af03ff3fcc11f8fb4839b15340e6962881e715ec03880e10846104c1d7902524e656947f98197048638da04ec09d00e2038408c820101e60a0c36e8e7703fe1d7438687ba83ff0ed41d8809d0232104c20d8485040201c407082830dba39dc09185c70b9e0a4c1d78b6f00420a6c126875b043613fc99b81ff0156340419c421b805a0084040821a8537027408c841308361214100807101c20a0c36e8e7702460ec41d785cf16de0064010829b0266430c043429b8826106c24283b1075e173c5b780190042082c88c428380e2038404e8119040203cc28381d70f7d08060388d4482331b3c5ce40f38826106c24285cf013a0ebc1d880f30d5e0a0c28340f3876601c407096a70826106c24285cf013a108c1d7801900420ec437a811916de4de494380f309fe021c149824d101e0802126c61f049a27a2149c071075e40d2126c61f13ca27d2079c3b1075e01c4279901d202240cc81a864f01e5046604e850703ae0a4a04ec07101c21dd41268a87013a1a5c35b86dd0d761afc5478a8b14fe280416f86d50be6233c44e85a4813b04641268a870dae027473b8071075e29ec18d93df0df62a4c515829b0666406c2ab855b0ead0cce03880e10eea154c39e89b309d613b44748a8b12222074199429b849a046454386d7013a39dc18d86fb14564f7c549807101c229ec14d87750af626cc474881d064e1cf427584ed15162444199c2eb14310c9e03883af20550c6e1268a7b02322a1c36b809d1cee0a6c03883af06360c9c2bd902a864f04641268a870dae027473b83af07660a6c29684c714f62a3c29b894701ea01c407081d502fa064452787bb21564a147ff431b80e2038439e875b290d0a6e14d82b780e242c214dc24d14f60a6c543807101c21dd41da83af07660ec425c871f151e048c15b84f909d6171c4888a770e7a2a0c363810706362a4c3d49109149e28ac171828506d60ca41cd8841102216ec81a431b80e20ebc2ab861b205d0ade1268a8f0846558403880e10eea0ed41d98a8b0f7e1ed45c991091402278c515429b80e20ebc1d89010850705145b7424d88260ebc20d83b1090a2dbc209841b090a0464038842508260ebc12686b70d76182c13cc543206509361d7807119a603841da83b3076239dc0ff90e92066150c3968ff3049202d4b2a41ff80e2038421284132b85073603880e1075e0ecc35b84c70e3e39da091c07101c21d649bc411980e23472079d209157d02c6193892c813b01c41d796ad199501c605880f300e202141a9407181620d4c07980b100e2027441784250836206c3df84f509de0a0ca6d8123039a19142998118839b02c4038809d14de2c3c13c89f0824702c404e8aa314a609e44eb4119823201c404e882f01621efc27a84230826151c842411981e602c4038809d105e1efca6d881b2c5e13d42778283076a1eec1d986dd221211bc27d84230826151c08c877505360c6c29982b7064e09341718a6d039a161c0ff8abf024628fc44b86c7020e0a14418431b95462a7c30e89d6853702c4038829b161d0ade038809d105e02c43df84f50846104c2a384250232182c841429b960618744f84283876a027403880b1105e1eec1d987bf0dba442408c8775159e2b6452d8ae115a62a645598a350d4217cc362858b090e0a1437683290f950a062bd95f8849b02c408c809d14ce17cc52f4123876a0ecc1b8836b1626442451f4111888a4a3491b83d4816302c4079c1190e2d02c6091811f00e20274079822d0846104c1d880b10a8e0534088836f049a074c27f842307660ec405d81c7268a476a126d04b01760fc46da414d8906379a058c071013a20bc079822d083613ac27a836f185604441da83b1138e04640588b1f15ee2c1c56583cf0bf24162058c07101e613d41b7846f016e1b243588e770dca13ac1da83b1138e027441787750162298c5698abb06e2155c4718754816301c404e882f01e6108c116841b09d615bc21280b70d921ac473b8707082613d41b792cf02220ec40588615101e053482d862113b6155c4ef414d813a03cc11683f1079e276c05d828081630ec484690530c420fc41e78dbd13b602c48f2412380e2027441780f3045a108c1da841b0762048c24186650222171c0a684f9123224c449084eb0ade093448a42818846106c2b783b50762171c6e28dbd0c42049c30a414d876a0ec4038809d105e048c33285c709060444079822d0232108c20d8aaf029a1554279856f05020ee454a824d153d0a061d88ab715ce09361e7855720a5048e038809d01e608b4211841308360dbc27d84ef09ea24b448c89310ade24542a389130a66155c83e40f380e2027441783af076203cc2418de7080e01bc04187b91912048c12682811252243447e892105ca0ccc4678813253d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48e0d3845502da479a079c6bf125503be248849323be585a070c6bb21e5037601b83c081634df420590da813b174c328920c811327848af8529166101c684492ee805b00641098219005d00ae00c8bb12bc61dba013c42f08024b3a010d3670f7d006600c802d075e104c211842500e20384010809d0d9200ac34b8089016e05343d687a71cee1c1c27a8547004e07ca044c02b0d2e01c41d780b10bde47a406e928726f202245758af71a2e2b9a044c0dd00e24de405883af206a194404440dd80561a5c010809d016217bc8f4807101c21ea43d094ed0056037457986a71555037601586a301e502c60158697013a1b24010807101c20ebc05880dd09de03bc39e8e7722a2335a077c071016203742128413075e03bc81640f38d422a7206ec09d0d92008403880e108460ebc20d87a109de15bc66696a7205902c604e807101c2037405887a126f102c606e802b0d2e02743648071084a104c1d780b10c16335c0918e7681bb0274364807101c2109420983af01ba40e466c96a701df02c430540dd81ba027403880e10f420ed41d885c7049a00841d784ef0c2a0e34054826b277e40ca06ec0b100e2109420983af025102c6058802b0d2e03ba058c09d00e203843d780f2811300ac04e80210d4e13d4551402b813a01c407083af005602243d087af0f5a29cc533928726f2345c5314089813a008403880e10162049c3d484f50112075406e4127805629bc04e802100e2108c20983af09ea151c529891714b502c604e84fb004100ae1ca802b05c20b8c093809d004202c427d88fc816302740108071084a104c1d7814d09f64b9405881298c1640ca015c02b072a049e04e807101c21e843d69379250e03cc01083af005a00640fb808529b6093481a40f3813a1ab441586c900e203848f4871d01e611c433b402b813a1b24010807101c210942118413075e049c14586b31cee04a43d3870709ea151c013c02b069e009a015c423013a008427784f509f6109414586c90d6639dc383801900564bcc07c8423083615bc03883af1042185480282371f6504a6093828b013a1b243598e770dca0e54010807101c2108c20983b5075e0ecc1d884f509de151c3dd873d024644242e381290d8e40446689035204a40ac22781d3099613340b1812b15a628d42dd85b903f904ae1d88071075e4044010857b0ab2407420280b90166365c71b8eb900ae00cc8f341298846104c2a38071075e2b1c54a89171565049e04e8071084a104c1d781270c221e1c13c412780420534a0840dd8056006407e84230826151c03883af01b9027604e8127025201c407087bf19121ee204ec12702520274010807101c21dd41d783b115fe2c0c531869905ca1efc24184070daa01bc04188d11242444494a932f13124c2c55d41278252049c04e80f30256298c09f828b051a284c1918a3c827f02740958ad3024e01c4070872908460ebc20d96a71fda1b3c5688b071576155c667412b824e01c409f80e08253049c03880e1025204ac09fc6cd027d04ae03880e102521e9404e8b07024e04ac09fc2012d4d04ae0388423075e106c3678ad1199e073c2df412980e2038409381290f564542094c021075e0ec409486390762049c04e807101c21dd41da91510cc2171c57f8b03160e248456986992622231c4cf8b43039e2622094c02100e2038424187b481bb03740e98f1a824f049c010814d005a006409581f6824f01c407083b5075e0ec409486eb027e049c66a94110a86171c943875908e104a604e80710846104c1da83af0762271c57d8ad3024e04a48748b030a8e2a7c2fb8533204d049e04e8afb027e049c2fa418d817238da09ac0ff09ee03da06ec18d01b9040e019915a813b00840168019013a040c09a813f0a8605340fb413f80e2480a09ac09d0206049e03880e1076a0ebc1d98cd519a640cc39681fe820701c4070842508260ebc2f796bd0c26205c081409d813a08740938135039a0c34a0885af084a104c308807101c21eac01083af19aa1b9c7f9892b0486099409f41cd824e027410e807101c20ebc00c83b3039904d6093809d0406087403880e1075e00641d98135039b1c74a948cd526fd04d6174802100e203843ba8425075e0ec4acf840700de286446788130445049e04e821d0dd5027604e8127025700840a686ea824f0274094807101c21dd41d7812703da40cc15992d70bee287c1228308824f1bac04ec07101c2109420983af013a1844669810399aa5a9a079c07101c21cc41d78cc119865a9a04ec02100e203843ba83af016e053419e89c1137a335434c86d3119222342f7807101c21dd41d9937f0dca1c5419f83491346075449b402783a64092010c0b700e2038421180190042106c01393b115a202741ba814528c2021a04ec071075e0274819812700e20ebcb31409d824e040c0798423004e106c03880e115a2027405b864d08260ebc1d896a720222dbc6cb8e37151e29ec46d81630a6e423c8124127804e03cc0818423083601c404e864d075e0ec4056901116de3ae4222935725fd03ce079809c804f009c081c09d00e20ebc80e80f380e203841d7866701724642013c027064e1324237809d00e203841da83af003200841d8901101e62dbc1e781450a0a021c3d9822d138e18540938b0681e70ebc0388cd5016e00640158a7b0af6) (ReplayFast.packedGroup 6 0x3040ee8d7a842702d46a94121833a11141d6821300ae00dc10d94b10942468c4248851109a214c3eb886b25524cb49838075251a1b1c08381210406160455a8e8f02d20932250d4b11cfa06a4784421b888a00dc02b83ad23c6058c056821b2346127c424885115da214c3eb8a9b25524cb498380750b021b1c08381210406093455a8e8c849b468c42790d90fe6212485d849f011e1444060943b10da45a4897854101ca4dc437986a52b51086e8f18163033a128410d81a91dcd086e21f82010c9a11141d6824d033a06a454d85811e0a17642fa4213833a111410994b10bba3bd42f98e8f007a127c1869609254e3e7c10d8f928bbb14442ee803d2346127c060816910da2124427900721761fcc86c8195225e03949af85408bbb06747a34213833a11148f18163032a02b405a861b1a8e084c69c803d093e582495385f70bb9186e222861b007a468c24f886d10924a9c5768d3d200a322c32695f11b1d186e2888d371a960c9c18683351aaa356c1998d5c8c2b067479c424d8a22023c12645f9815a12821a7c05b069d17de32688491a72322caf88d6e8943067473d41dd807a0c3402d808d075a46543f387e91096003c42b92e7077e077425085508beb3c2c1998f0c8be73bd48d18f8c8427351c8d18d66835300dc55a919526ba0efc3f490bd0d4e1f5442b886704264b620cec19d03511776802886d1ad1176e0bf87c48bb3195c10045cf9092468a2e3cab5234506a60d480b507da11bc1e6957b16dd12960568ece835312940d4818f155a02b475c45bfa43e3ed22c3c0ad1db9129625281a9204a161c2a290828b0f10e42d88e8a8a9f08ec7a944a58b6a1114252945908f6219c85e8ab1232a3f9a252c5b503521114252854f263211ec2c0864d0cb6161c84a454f888a11bc1d6886910ce42f442990c1232a154412585b71fbe31fcadf854f1eb512960c7805b233e219c85e919523563d6c5888fb484bb3ab411f8e9e835302d412e85b5210636d41db80d3296212940d48ece88ef52cc89a425d8b6a0edca5884771dba350c32d825d043111de0c785b508de0edc1e68407088a0eb404685bf006e171c335945916ca50949ca925d0f8e4fd4953853104061b1424d853508ee3b942d145c78c2e086432e864d0cb6168c84a919f0b0f161c84545bf9b8608ec6bf429388ce0a4a2ddc3330a7a1d022dac045031e28222d2ca7901f5168e01b886910ce212c85e885304024d741df90c10aa212745d045a1a32a36022c6d38b29ed0866222847b10ce214c954925d10d61f54434884b006e4f0c91f8107044208622c3c18f1dd6105c8f041a9847606a22c1d403233d14f6233853c89a3148c1be425d815a0fcc0c780d3094a04ec12e83ad07e60d24859886b0faa21a4425864f00ae011412284d1006e3d7c91f80c7043a524474244d19d0e511c75344a587e61114859886710a64aa443587d510d2212c32785831d6a00dc1de83bf278648fc35384a5020e0884268458387e627fc859455b8a2649722acc3ef07e634fa2abc26f1769155636580c729d62b7c8849421091a54b22a7c5d10835151611d8fd683533ec40d48d7a8a8714948b9453d8a4617b41be4537893a51ea289c03707e6111491f8203044514362ef841a89f71c2492d44f99c6e44f469844d38bca4692266d4b11db907fe01b81ff247d12d60478e8289071cbcb0d924887a31b1436383d0872b031c909839488eb119c96f8ad088e3178441641a9806e196c0d4445f802a48c2227c46707521092216c7492c65109623392dd21a60df2211c3bf077a1a9c24d858c8837023c91944138bb620b21e9c6571b71099632b908484bb174c327805b011a11141d690b3069249acb4f886910ce09744e190bd10a61434910826507a5032eb5b861280330064065440b803214f21f4c01924490f3e00c96b88797006477741178032045a108c0190421046e00c811a8217006408540f1803203c21ddc01921ad0ee600c90cc876b006486243b38032243a1d8c01910e9017600c805c875f00648e243a980324a4a1cdc01924c50e5600c91fc8717006431643838032429a1bec019085900be00c802e86ef100c419414d8032184c949814c86eb1cec1b74371807e54e21b7c5ff10d2509432693b886db56e48eb436b819a4dfa1a9c5970c950cf632b833c869f23048d54349aaca42ca186c44b06190d064938548867b0964935433b8fce465219cc00710cd0cce2f28332866b1c3c2c087f126310cce3308eea864f069c140431bacf61c3c2c087f0861b2ac49218c4c85d305d457642e58e0a0c72170c50b0af614fa16fc6cd29fd05460b38150856f1ccc25a42b3806a003a156c3850f4a499a14dc57b2be50a4e3af8be8850710ac20b872a84f31764048844507e60eb446b969f10d22a6c4259251243d099608481ab101221ec267424da33e15ec1f4422d8a2619ea111d3f528da4a9a10dc64d2be1086687c93f48427087cb454201806e11141f99425247e4fd4953925d10ce21ac353849f0b16214c3ea85a1255249f444f810705ce55120ffc44507e650949fa92a724ba219c43586a70b16080c42987d50b42427ca18927d1132041c44a41fd8d0214aa0e9c71d234d073628380e10a0905360fb81f503c61afc34a413f82fa2782095c5df04a252b48a04129841e2982093c72f2771)) (q (ReplayFast.packedGroup 6 0x129c0ce8ddf086e16c4745819d1bee0c3457484ab086e16c402785e5033a00d463b814d0c9a5b120a6d23f043a11ac04a85e50299129e2a18232889b0a8c0c892db01f600a424c94752b350c36186819d29010c36253844d061a015c1f9819d067a377a186c5e3033a377c1868e368bc706742d885d51a61176600a931e8b1f024401b884b08e24d74211852f105913462f484d08b07179ca3f444d8b1e0674734844d1cb6067423783cd00de450c71b8407006e0fcc2228657264e4a9c433886b0932214c3ea92a922664f0a226c19d1c3a02441f985df0b0639842f78445075a17649938e3710d220cc574841b09d211322eec5df0c4d163e05782328a1f163c96c402d805a5b02238c50f08e1175e1d9822b23f5175621b900e8af3119c2bc84270c9516f6330934c8b1f087414a44138936104a2c3c0c102ce03922acc133222913e60ce84f887af0f5c322437587de0dd22a7c0c1069d150e0ce80af1bbd14eea588de084470fbc222942510ce42f442990c10aa2094c11144cfa5865052253c19d1cd112960de923c849b19749f140df8fb24aaa06bc57b0a16016c0468445075a11e42c1886910ce220c85e8853014646542a8931b04a609342c784cb0ce61ba42de853b0a7e228c54684a701be035c3e187c086730674a2d433590d609e63ea825784fa2c52119c19d1a6106ae04f80bc833b02d40d580a0831708dc753414b9f76052c6c240a1808e02840c5833882972ad4973412d8b222be2090d4b11da102860a5812d024202840bf91e32105052e05080b50bad04b611d8fd7014302d4267814b0ab2052c050812d02fe478c266414b8142133c023819d088a052c1f983ef1a9a36648f184fb02fe35841198d74829704b40bf91e30142133c0ce82570296016c19e854f00b60cf42229039275a1fa485e885710ce4c6c23d919f0992197481685432075095e78f8d59061a12942c340a183560282007c0d5001d06ae26785d48143133c09680ad014206ac222865b08f621a442591a304763a5a0d5c19d1a6e39cc01b865b04f239ba050c0ad02961114046805b0bc617740508d010be2468c24f803d10924a9c32781aa8143016c2ee814b0c2e016c0468445075a196c11d825704a611ec434886710d6212c85e88530faa468c0508551263635d46558ca9021200d40d592d9066a5a7a2f1c05b067a067478e823b03ba35222eec65b24d5133e05a84ce819f033c0b044cf8bba133c1f683f31066370a2eec0b52b8a133c1f982451b19175e1f98db48ab302b42ac45d588de0f345b745c78a1615ec3f893768b4739fc73c91531d01161e2e38f4c8a9f468c424960903550cd61108334835742f442981aa8a2f0cf46e444a58c2e156c55a85a30cba468c25244cf867205fc55644a59e763d3c8cf91531e850ba624f82e889431f4493e443d8bd6249a0efc23b03bd0ce6090830b832e011c21e421b9b2a50146c34121816a0482109c53d0e890486090823b025a3f5a0efc03500ae03040478445075a49b432d886910ce21ac92e800f10a61f549548073020e077a090c12d1f1604b47eb86152106048409684a50182023c6da803500b60eb48ca87e70fd2003c3ea81db00ea0874aca41df8b22081404783ad03be203443e88ab0b7a174c4e1942d0a2e133a090c121204a04b61098121025a086c18595c51eb63e6411f8f668617153c7b9421ba3c602b40e38f711d1a478c0b18ae909322bb4222805b067a3d6c9c087e9217a215c433931b08f6132432696c50bca29c47ca412d843602d422280c10a220eb4185812d07aa5714803815310061fac8ca8586825b04b419c430b8a2211141d684a10182023c22283ad1aea3edc02b803524da196c1a48869247e497420d800f043e163c159c80d115616f210dc04709f602d4056844502d214441d682b30616086c3f38869232a11ec993864d2d8a179476f421b8a22220c20d85d104350c2e74f8ae909322bb402d833d06150ace2228fb51d7208ce060808f075a016c9c087e71002106c897815304660acc6c344fb832a2822250d03307ab196c90f92f8867302b474f43358baa3232185cfa71fce3f7c19a83331fd104b67f281692b92144402d833d088a0eb4096424da17a214c860855104a6163c2de88a50bc504b632d847b24d621a4433825304ae220c400841b10a645c489785d70baa154498d85bd114622a441a887f061604b4388421ba3c62ba42d881630932463c92d42138bf20674779819d0242144410d82131e8d086e0ce8f1d011a11141d691e315d216c40b184991e0e46543f38883105a15042e884fa84330ce48cf421384763c1a103c43f0c1d05562f2853d08ce184c1be835b0e6e1484b1b81fa8243081c090815504763d5a0aac5ef29623b3c1868155088a00f4060805b011e0eb432d821282ab06740aa42138476509493593f5254e21a443382530b3a23cc00790bd10a657e440691ab26362204096420782421114103803d093e196c9534207833a3bcc0908207075a0d240ee4207824217bc0ce94b1040e02d469b420782420c9c02d83ad069217bc0ce844508de196c11d942524d621a4433824b0836214c2e883d50b6e3c14adf8f0a83bb196c10c41aba44243042a8931b06f2081c08481ab24b22022090c12103ba02b476781a91fad07760ce8121042602b405a8d411ace) (q (ReplayFast.packedGroup 6 0x84609c812f006a14ec6da81772bb104e601a82470a7604e42998db4827300d41f7808b075a111495187d910e21f6c434928d0a5e20a401d84c110a60f443ee884d0a7632e421185e11afd04be24e803504f208b412b830d02c6232c29d8035033a05b4097919107e600d42228b1d246a1f5443584790b0229947bb412f809634fc6278d61012a06c48d980c7288e107495d812f027208440324257a04a587c01a422d84f2058c29d803507de00ec116825728e621443eb92351b69095e01a803b07de058c29d816d28e621443eb923514ca35aa116c279006a0a240908cb90b1e07fc326822d0c1a1cc432e9086845b015c1f780350b36095c90341ff80ae00d401d83ef011611141d6847b254e4fcc92e886728661a9c36285130b16214c0ff822d2669163e29d80350af308e46bd4289806a14ec1f791ad097a080465c8111822214d4144935a8223015c01a83ef02221b14444428980ae0fbc01a825790a21f5c12b4279851200d42af83f300ae440446d82790fb9157e29d8d96851300d41f788710932529c01a853b19fe0fbc8eb859b0c9a0a24090860d0e6214cc2adc65d1b7514ce01a92a30fba1f5467f83ef2b6d130622283ef006a4a8c3ec885307a21f6c43487dd109a1f548eb88710116015c2608618897b08e46a44289806a0fbc8d6844525461f6442983d10fb621a43ee884d0faa42ec8eb88710a76022c23783cd080e12f42998ef3051218646ab4533806a0fbc43892a30fb621a49468533233e16048d684450fb2214c1e887dd109a1f548eb853b011606042d18b6929621cc465c86191ab9154606683b08a870a8c0c892da8a7700d412381de89a70c44383449d848e00d20efc1df09390c9e81281771fe5077e26984a7298a0ddc0ef83ef064d131611c803483bf13140ef84a7006a08e47d8816d02ee3d4c19c8fa083bf00d401d8163094e077c2228657254e4fcc24c859b002e134e01a84af84865902253c4d3094e00d441983ed15d216c40ef8617119611bc993823910ce42f48df8ab1095e02bc63d44a789a6077c01a84a70a7605c40b2854328463fca2a1c03502ca147c21d844507de3134a7088688a77134c78e803506ea13e612182391df5129e01a84f9007200d404d87d9217a077c2538ab120c113e625e81de89a7134c01a84f902e60ccc01a44f9899600d2269c3770989132e11c8f06898b077c2538326897b129c01a82391df9129e01a865719fd077e0ef8377093b52ec01a449b955205cca8040cb95d2131425991d5086e16c406544818322566c1518137291911c6b478b5e889b090c11c8faa8447090c11c8fa483bf0c9c1118035089a52ec01a83ef06ea0dbc3978a33006a00ec0ef444d8446133401a8375048608e40578e948447088c193c8e50069088e1938035044630b424c83ef210657dc88393eb1f310ce609b9446844700d4601803b07de30b411182430c9a197413990c10fce42f44258867240e4a342cd85350c1a40043989086866708e47eb4327899a418401a83ef015e0c9c767865d235a3b8473d8b1d04863ab2193c0af006a00ec22292e1254e21a424c87db064e08e474e4327a54a46b411c8e6f27d63a0a186c2391f610a0639d860c84a710ec8ec42338eca23720eec6c30d8e49c20d4d1850eca59fa01ac035061a0c9c0d4865b03ba509443390bd244206941f788532636132489b823b033a386c1f7865b284a219c429931b0d8e42f491081a50aa221a402d926b04a602340ce8445075a46ac265855f105a31c47058ee515c6525c9fa41df8cba088a0d4c19d1cce00d418683270c2e06740ef83f303ba06a4061855b049a197471141dd83ba067471b41df86660fbc01a830d04660a040ef886685030674a1280c30501077e01a843b064e016c0ce90bd03be48848ca91ab034a37f428f818329b2508c2a6940d13290cce27c8034864f0c9c2f7819d08e10c9e2538035033a077429d830d0c2e38dc061855b05031204126c43b0cc2134a0efc30d033a42f44299221232a4c6c0d284c9226e386a0eec24d03ba00d40ce8c7315e20fcc0ce8c771c162b240ef8df6849b00d41db84f883bb00d40ce91431ccd04063b2810081af15eca7e4035833a035c14080351cb60fcc1868617033a093411d81dd1c2509361f9819d1c6e06a470e40d7833a396c01a8281033a516c186819d1cce0edc1f98617033a111470e9195217a035c4338e61049a0ccc73542818672067424d80351cb6067425e830d089a19746988e671c6e39ac0a283331cc258241408327234606947058df7288e05f40448994889b067425e844508f6219c85e91951c3e111423d886710a615442db931b099242f491081a52182092c8ca886f10c621a4425830d033a12746918e131bd205142268e110a86388c2c0879f0e9215842bc8e1a8a87179485e9221034a016c3308333238e386c20e91ab22be37f225ec46f079a595224ec19d088a11ec4348867109642f48d191951c25126e0ce8d311cce030c2ea4471a962377a01ac339006901d625e94a4806b067473388cb094e067401a8ddf1cb60fcc18685e50c2e067422283ad08d631d46388e371c3a156c326865d1cd601d4946919f0b1e398442a875f15e901d6048803700ae0fcc22283ad10d221ac42584710b1e1f549ae83bf022201d424e849b24a905363928366806b) (ReplayFast.packedGroup 6 0x33401742118876060c108455b875229e229bc60d249e48e2299c48b098d084628f88ec833b08448f18197033914be09d84a48a2f10ec52c451382de3812265d1770b49131604980bc898702d472844c184864ecc7ff44bd99f24e9409d84b90e5e472a23cc47922ad12ee43891f923ae14dc8bc44a58a8600a4acd413f836204fa24ec1bf118511e61d49158884b14f421244458afa395a06dc0db26b510d611e8fae879b2b7c91742b3886e17948bd860f0c261984159419d801e418c007819d04220f3402484fb012610dc2f288330b622ba4ab191e307da496c25d8f2f0b7605fc7e6906b2c7a3e0a108c00f04210f3600783cd0423102c10843cd801e0f34831901d23c6011c27d80b5031e05fc7ff8b6f1e5e21b47c14423846e3ebc7aa886d1e0106760ce800f081708e47e643f3810a02044df43ef84f6304cae78c14823345b49bf9219010604621e9c6b722ee066c2634375845649a21a1c0c9018e14aa19ad1c70b9d0c9e8648644843f04445d8419d864e087c05c819c83fb0ea40fe8740864f087c6ef42b7812e48441be42b387521d0213cc02f04ef1254068421f815a087a132c2371f91093611b8fae843f02cc108c00f1ca1076e1dd840b068506760078ecc827300dc50683be82230b2c53089cc81ab08dc70c40579ba208dc6e940359ca616f472b400f806a091c4658111001e015c0c9813b009e10d426184b1196e48648a283cf18dd015e02b8277001d015e0ce9082801f00d406a819d02220934a5d819d022216c48a18265006a04e4019805707e60444027808b088a0eb49c888db08f60874434886b03ee1f540ed800e81ab00d40ce8111049a035412190072286400206ac0350c2e0674088827902ca0354326821115e2420a06ac035027200cc02b83f3011611141d6939108f6497410f886710d608e43ea807301aa1f042c882b284f304e401a819d0222236c326865d0422420c84a8199056d093679c91431e8d067601a813907e611141268035048e09e401a819d02ee0444ab1836e84f3067401a817309950676465819d02720fcc222803500ae044488088db0fb20cd49938853233e4d4c2db8edf2126345484680950b622ba421b858308d213448c2419d806a091c09c83f3088a00d40ce824d864e09e423d419d833a00d40889563049a05dc1b7c075200d09360ce81112ac6093409c83f3088a00d402b91010fb20cd432e8853233e425495484c906e9093601a813907e6111446d847b02c605dc4359567200d067601a8139033a193446d84c502e63c1a0cec13907e6111401a8111033a09340b992ab053657cc3ec87df0b02214c86c92a926a613242db836f11960dd457484370bca160c24c860b07de1c74642918486eb422c2528edc86df42547708ae9086e12641f7424d82223d1c108c5e52d8906761e683f3088a16c47a3829b2be6422c76e858108d206f484a88cd0ebe109c5f441398a7635fc01a8241022204e41f68833042101d609d8074827312741268139033a016c088853b2286145a126c49d02720dbc01a92e1022214ec32e82110b6209341ba436f833a219c85e8111027214ec01a9195285e36042d885e52a6d04e624e813884ef558c0884139806a14eca17813925c2044429d83d304ed04e643390bd033a04e41b781110a763a2c2d88dc286df044429d84370b4104e643487db0a7600d409c92ab0af104e6088853b027200d20cec19d0fb621a4970865b0a76370c1b7914302210dbe29d8db50a76370c0888ae9093210dc2d88035033a1f6c434836f0fbe436429d93272ac6355c4c18dc51a860fbe2f283bb239e184a1b7c19d0fb621a4970865b033a1f6c43492e10c9a044429d83d304ee0dbc6e143d3806a4b84326844508f2044429d85811b8616c4306873106eb08e46c2436f8b620a0213bcdb70ab60f4c2d885bc827304e46ac420182da35aa0cec49d0a7600d4a5e81110a7600d409c92ab228615e209cc5b1086e3a2c25e4111806a091c09c8201033a09dc0889032801f003c039427984fa09cc86387e5218109de01a805707e611143ec87dd0fb642f43ea8869218209dc58a41118222067409c80350402015c1f984452202058c193847b0c9a339c326833d04721974121827920150c9e01a83f3088a219c43590bd0faa4ab20cec139206604e40ce8eb904020fcc22287db10d211ec3ec885325524d4c2db84c90272044489f864d064e4c9c81a432788761794ac8846b18620eea144c5e9124d06760ce8035027207fe12182391f410676100803502720fcc088819d088a07fc3ea886b08f619349938239232209e6ac693b283ff04e40ce9191040200d4880816307e648d411c8139022200d477e942302c904e601a8247027209e401a828904020fcc01a81110a5a32e41b781ff0e5e197451942898486401a13cc03502220dd410083f30a5a52c464381ff0cba09f42998ee3299e058c39987d30a96212c52e42578b36566a100c55f040200d429d822d8472091c6c042118a76370a100c111006a0dd429d942e8223044409cc09f0a76067413a412f847235d2088c111006a04bc1938111204a00d409c83f3088a44043ed886908f21f6442992a90992236c088919f0b02195c75c902b206e129481a41398abe044601a8247042204e4097803519720444111803482230fbc01a81110401)))) (q (q (ReplayFast.packedGroup 6 0x23fc15082a9016e1934025859901f214048d880c50192132454890e32bd2480434a90ef03b244c464e8707034a0fb43a481f9225a09b42898b590f861e6c3c68b6284db1f143e141f984da1bac25981f91f1109b67ff900503f311fc223826c827b1d54386813d009607e409b953f01ce1984231808503aa071c9cc86310c5e0e4c17290f1063a15d433e8ab90f970cac3e187c51ffe1f1e12184448f8b15fc2c082231cb11f0e8058a33192d0cae35b832a8f833e1c83492b11cad1d5602581f9026e1d523ded6310de358ec5c28b8085771bc41c981bf05751c3649781f8827b07e42f280ed016e04f44979461018a04dc031870c8ea7148ca3b41f983f2039c23180bd03a201a48cd86310ea51eae2bf858120f915ae231862f0ad60faa339c4630c5e19ca3a9c6bf224907e602581f915221d4a0fcc7ab0bca012c07680e70cc202dc3a881f921c602f43d8c0b71d26097c84d81d88f571eac0dd80bc8f5704342f2804b01da02dc3ab81fa8f5312fc07d4739816e0434374866108c617bc37880bd012a06f401582bb8d6e0aec259857f1f110aee39c82ba8eaf00a49b746e98096025c06389b129ed1ade62095c7187e1df460345d78d9e50d2195c6d520150aee3748ffe81db118c80188be81cf03b403182bb010a3f7407385e508c60cac1c6826102fa0b140b185992436074cb2184799ffe40148058ead0bae3d9a195c4630bca4b7407680630bde0aec1128227010a3f7426f966d05a90aee49780ed88c6179435b80ec82630c5435740ed8576039c23185e525ba1d5c09882a101d203b48f684630bca4b7405e83258656466a098c2bb08c61794025813b0f520c94536813126410c9615d80e702fa43bc23c8757064a1eaa3d4c2bf03c20ac40fc406b80d645f2192c49908c6179405e81d500d2466c35f863d0c1e58cc192432ba2fa4802192c60d0e1218543de87b10f520c945e7832b17d51ea6ace87a88f631b3480280d70f5f088c71446bf80d21afcac447ab827644923d4cfe9047a39aa15dc2c705750cdeb6382630c8d0c9619b832517911dfe1c08ffe8eaf071c0734745a5a214021c0c74520090aee15d8c5a826329b48f992be81cf118c2f292dd0b321d5c14582a902620e343bf80c901ce1a543b38647070207623d2d62d0f0f589c7b3816d20011dfe3ab85e50efe018c0258787125d1e863cf8e5110e240723cfc79f10e240ac57690248f3f39845768e5a8f0f079401784190c1d1dfe09885e50ebb118c35bc38d28a202f2098c75708c6179496e875d026224ba259c5131ffd04c6150828b23da012c0f294610262183c20c80c5022e45f223cc4630bca4b742cc843715d211e430584b30d6e27bc323475d8eae0a8414580bd0b8b118c2f292dd0dce031416a92010b8a1912373c095009626c40db86e685634d1415882288eaf012ca0d4755a8e24b6a09ec04b027a0894113872b05aa0a4486a472b80c61caa09ec04b28ce07e401481e101ee04f48f7439f873e52741c2922e8de3402c37887388ea753940fc438d87220e343234751805207849e6474383b2118c95f8742856342bc15847438bde232c23185e525ba166405e81cf015206f491786b70f7e1cf47c487450e861bc63a886f11cbd1d460bb816b1f211d163df900b0e8719742bf96b48d6f1adc88f473d8f7e2df48058739860e2d445a68b5327a62d2a395c0c509be04c4086811c8e4f166c5a747219cae41a479a88452041144ea8b85131c991c7e0d18fff03aa071ca7586d529ce1c6622287172032406c2be90208e2f418c4228bfa888b39342228e4e8e2b46d40ad4435886a38c2389c0c9095a03f2388c4ad26fd019e8f683ed2262019c7ee470f8c1200c44dd83a9004a07ca366c6cd1b191c360e3917c8e170754ace8c188df756748768c390f063012379cf971b8256ac73246f182de383a376cb750efe2de2375cb57064a2d7a374d005201615fc23846db809651c436d46e7809626c416a91ed09be426c08e46db80964b6c94780ff09da04d41f246d998922f1c5e8832b17d91b5e36b91d7206240a4790829b888e0a6a36bce651c7a397c69a803728011b5619f8be1066e30221a2c3450afe15ec81491d71cbd0d1636a8e5923ae408a19fc345067e2f3236ac5811e8a399442290308da74ccc9c18c928da350248f68fdc8d9b0fd47f946bf89d20faa35ac7370c251ace382831881af035c8cf46af95be4f1418c46a5837e1da42b946778cee2e6a351cb35167e2cdc59e878f146d1a861c892668d3346d48ef467b9d9a001c835467797521df45d54479886e11e4305467580d246da339c56d07d5074e26b84df03a5158e26485628cb30f6c31e8ba28c9322e41fc801100362e7a31cc1771e2118b6ac78f7a834f069c2bd916e8c4f0ffc7ee462187fe4e6230fd21b1d6d18762768fdc8c372e5413f8b908c3346b477f46159ffe17e61218e508bef066423183ff23fe5ac439c45f58a1657fa2f9c16d0be34d0c95245e3a90a0b522f0c1771451175e32e85d683a7118cb5891310cc22c240e990a88baf112c2bf800725f9173e32e8b728b4b3c9424f85a48b7715ec28590dd26ed169693b8f248b4705dc7fd45a18086100c25596c284230f7c10845918bca16f4330873117d20d9c1af87592815163e21d85d681af21a444180d68b17513c718455fa276) (q (ReplayFast.packedGroup 6 0xfaa02ac0e708c61794079870900aa058c0d18097019e04c430383b922920ea428493b70d521d040fa8ae90d5a25c43268463017a19d4318958907da057c3e187990646099412692af04d237c2191c47f10d21f6c441853f01aa4404a17415f9ffe40142e387ae8263039c02a81a3012e071c07985e502620104057815f044e493c95b81fb00521e4a09ecbf1180a0c8c5ee413188c6179496e80e700aa071c0d180f3017a19d43f8825f10be04c49a295e90a6e0054a384131ace2118c2f292dd0b3207d435c91bb29d5033e07380550346025c0e381d501e6166433094f10e521c74098804100c6033c04291670fe9033e2cc84630bca59cc8da86950d5e033a098c1d50cc253c40e381a30b32179405e87f129ce59c4b4b405581e6039c231813d00aa1984303914f026201041138085256e07ec01287c4873f11e4b1241318c0e198423180bd21c602541dd81d9037a06c40fe4055827a03cc23180550d9a089c04287a102620e7c1d341318082039c113822508c6179496e81311406025c8b3868e88f3126c6fb81751cb504c602080e7044e4adc2f2860f249e50fc20c813121e22d5490d84788f8b0ea48bb85068f43018c0428fdd08c64e6411385e500ba1fc496246cd81e604f402a8a5501ce118c2f285ef017a2a44871885f0d9a280cb3682b105de2d547ff900b0cba2d845bd8783293e499c5bf46cda1c606c40ec465f8d9a3ffa02ac13d01e6039c2cc84630bca1ca438e87c50082018c042822527323f743d08a030fee01548c98b6b0c8e27dc0ec40558082018c7ee85990bde185c02a916703a501563ba805512ae251447a895b1032233c45b865f12991fde113846325ba01743f8869509ca42ba3d0c463012e459c3d047c581e61c7439484630bca4b7409e80e70b3217bc05e8a9110be1f1450196c5249e59b4462869505620bbc17a8b551ffe1b343e582fd10051f2e3cf8ffe8f8b1e840d8829102b104f60798463027a198430381f514f20ea4009802503ed04f60af813c8f43179496e87290e3a46d43579522827b118c2f292dd01e6039c2cc85ef017a01a43f8885f027a280c3e284372cda07d497986b9150a1e8453c86f50f951e8623185e525ba166438e94650d2a1fdc1f687a11007135c3ffc4990a011fde2cc87f583a63f723e2c0bd01e6118c2f287c523262dac3e5c647015207623e2c09508c60ea42f291490b324b743f8885f027a1a8ca4f81fc8d4717bc394966d0d2a0ed6248848d0a0104f60d88f8f02b2149c37c8291284e1762079c0e708c617bc35180630bae183433080f3034607540e3815f010a4e647ee86310c5e505c1da87cb157213ac34b87c30f8a04f436a47c5a25a1f143e3cbcd17222ff484b8b268f8b09c41cc8bc10dc62f0a3c7cbf504e22ee21dac097008207941da802f02ae0e4a09ec7c50f8d03ce35180e7027a03cc0af806300820794042964f1fba0f3608a802e862f0c5c5a0826f166d03ce073813d25e6183433084630bca0f340e780f305da24ac19683a7293a1a0494b82cd070a1d163a2864a879b04f405b84630d46018c2eb83cd05de0214112868f8fee076218bc271168e1e3c5a4413d8c1a198435180e7015e1fd4501813d039e0f3451d87fb282e0cc423c413d81ce1fd450186a30c1a198405b846300c6175c0af8227010a08949cc862f03b20c5c368813d037e402c896868e8feb1a8c05b846300c6175c0af8227010a08943fa87f783661b423fac0412832524c0fd47f38f2e1e74609479388c626c40b08adf0d5e191c18a8262879b1a8c0afc04100c61e4a098c46300c6175c02085e52716057c2ec9461071a04c40ae415f88c6056c0af89b113ee0f323f8c463071a51423f5cadf278a43ba3c9c3ff010d1a8e92380bd0c1a198403480e708c61e4c97986f10d46466c31886352b1251e41f687c30d6e1e6489646f185da073ca4e8e928d47039c97980bd0c1a19840ec81bd037602a40d88a03062e1f0cb3086f10ede1a8c33e91a08de31bc434746a384de1a8a3c9c0bd0c1a198403480e708c61e4c0ea919b0c6218d4ac483eb28f20fb4277832b225a1f0c3ccc7c5049a099422291ad17f51e4e05e860d0cc2039c3c890e303e91e460ec81bd015206c45018317027a44b45a2827116bd1e2eb5a878b187e1e64604478b8f261e443c58c068fcb1e743c28c168fbb3ffc896865d18751de63bc879118151f4e7ff912d0cba30143718c3c8f9b1f343e98be10f3a2f423e9c7790f222f8a3e6cbe517162f6c5f392ed17b91d565928b8f212e2fca256c4ad17ad173e81b83f51b8d12b65ec8b8917aa4bb45e943299ffe44b42e743078dc206da09ec30716962d4c1948b4c81cf04ec07340f9817a072ca2840e781ce04f407c860708c6198453c83a904561f0a07cc0e70cc204f415082a9009603e407480f52a8e07e2192cb9917362e9c9e98ba883f3071c05b8463017a01a4801832481f3039c09e81f9054202dc23180630bae30bca0c85e50c260aa4330804b0b3212b40ec83a72b1603e2386cbc1177e2f0a375cbaf2c262e9a256c2a1016e118c03185d70dd60aa402585990bca1b9c18b870701f31a5406484ad01f11bae06387468dcf118c31786208a271e9423c41f9817a400c0348095027a0a8405b804b03f203ac4d894a90dcd07e6073813d283246cc2f290030cc2) (ReplayFast.packedGroup 6 0x18d43c742658bca015421f809323be478c0fe818f01da17bcb3681d108c618441d4937f0922123413292f30a0109962f28055087e024c8ef91e302fe02b423180470bde063c0fe85b12cda16bc076861107524dfc24a89b1064e12342488599084a07440e381d50a02464c536864703e6007c1f283ed051a09dc211826484ef0fb411b8277052215ec7eb42919eb23f54782886d1f6509de11b82771fbd0a367ff900504ee15ec80042778c36196413e827b1809093631a9569176107f602a843f0126477c02391e308c6179492d860f07521984126917714f20c540fd81e121ce05fc98b81fc84db1e045fc41d380c60ffc2838fdd091645b2073c3b104ee477a067c53d26fd0156067814501ce033c031804100aa16bc2d8859907fe3f7426b916d18be074caa340e98266118c03185d70082021c7ee81e702365182073c0cf00aa09b407480cf008201542d78599051a1984302860303aa039c05787fb24360cc4289428d81d2118c06780630bae17948c681d703aa09e639592db125e0a44a3040e981d2033c02a826d83da24ba074c0cf008201542d785990bca03a433086050c06039c13c826d0db22b7c17291490b121f0a13cd3f9125d09b6373832b243644b2074c0e9019e0154231813702fa09b413c86090e1e26ec9fc83a912461f0a13cc463019e010402a85af0bca1fac36c80632436551c95f877e84db033c09b846300c6175c02a826d0e3a09e462f937e84f30104389426d819e04dc23180630bae010402a92690f761efc582875926fe032495f80fc81d3033c02a85af01d219843028603056a2944395846300c6175c05b82b5270a0b542cc83230cc217bc09b8e070dce477c1ff82e5273218c415d40e9819e17bc9c282b501d20a344658b551ffd03a6395846300c6175c2f282d5071a04dc0ec40e788c6018c2eb809722ce0c8a067c0550b5e16642f280cf016e181407480ed0646068c50180e712561984ad185990b5e181405b83230c0602f40e780690776076c130856b21de0cc4805912d2c61039e0748055019e18142d780e7055607a40f882c1017a03fe04a806904f20eea073c0e900aa033c3018661017a039c3c840e9819e198407481d521c603fa12fc01501e103fe05e81d70de2005496d40e980aa033c07486030c0a198405b8463017a05f4034900323360eec0ed82e50c6218d4ac483eb09de137c90082a101f31b64896832a81e3012c07f813525b644c487381f3003e1872074c055019e181433080b708c6179405e809500d2400c1dd81db01d200a406480c506861bfc07c82a111fe03c407592010e8903e602a80cf016e181405e83bb01d216642d7900306460b943018661002a2a449fc87390f6103a605e900300d2025402583b12cae4b6c07c8750819f033c0ea80e8845f1b5c39041c989ca04720afc7210b9e1b5a0abc3e10a0904c62e7872081d3033c0b184630bca4b7402a85af0b62166c2cc80bd012a01a48cd825f01d259c40d191b507d2057c97983b10262055c1ef87530e0e18f4ac483ed0efe0724390878b086a1c5c22241c9868a1e2c36b415f80aa02f404a84630b32179496e80e92ce216bc06781a3236a0fa419187f100d2466c0e385b10b36072436a815f02ae2b7ca73963304da1c7a0afc6d5236a097ca75822f189200549008bc705fa057c60787f30f85072602a80bd012a118c2cc85e525ba03a4b3885af019e068c8da83e906461fc4034919b038e058c2d885ef1ffe197c0e48adf0d5e539cb19868d08f2402c3e583c314a21f343ee82d70d561f4a0e4c5af236a1794a75822f07be0054900875305fa0e02074c0bd00d202540678055039203a41d841c98bca118c05e80cf02fa1fac025957d012a074402a827f0db2072213fc04b08c6179496e85af0b3218241f4844f07520d0c38880fc83933ffc2f28463017a033c0be87eb009655f43f881d125ba01540e4933301fa07cc06482b105fa4dfc3a98380839301542d8865f0bca118c067817d0fd6012cabe816325ba126438887530f95005600a9452836f2a4417a82b0819f01542d780bd012a01a427996710392033c97982ab240a0ec4160811501a2123c28040cf89e6015405e96710392280c2f284630fd6025496e85af0b32033c0eb81b70c120fa42278b6b07521a8c0fe41b788c6179496e85af287a0cc40db900b2d062df20dbc1cf1d26097c0348463118a2c2480284df07d618f4b6b40cf89e6015405e96710392280c2f284630fd61fc404a92dd0b6216642f78b550cbe09fca4f80cf0c120fa41d481fd26fe135ca4292450d460c1c0ec40cf817a527c06783292015033e05e80cf036d09fe5ae827f16c906de39e81d90dc213bca4281b68393025423185e525ba16bc2cc91b503623e3c1f4938b02b62b7c0e48015005214fc979892b0a6d14fe0f982fd05ea14de62287b70f8513ce2f280bd0fe201a423192dd0096561c2e2813b05820a84a9f80f701f61d5c3f580c903e60bd45aa87431ffd11e67ff900b225a19743ee8c390eee30f2191c0970d310c56536948509de44c2126c6070ab607d20e4c6af0e020c54b63868482c32fac5e7832f181d057e53681318f7e1ed40e48adf02c2512c1488b0881e744c4368405580aa0514073c0b7017a03e40e590031d26097c92240cf88c602f40e580691d261eec3df863d09e6))) (q (ReplayFast.packedGroup 6 0x4320f5c03109f602f207fc05503f2000c02a95ad24d207248ef85af03e209340f5828b03de079c9a280fe83d723fc528835f057a1c1418f403580aa000cad6846307da5ac40f587250062180cabe937f06ea477c248848d07da00d49cf84fe83d701540f581f9854606441b341eb80060154ad6926903920fb40f581f1ab0a02f20f5c46300d256249958631022a466c1d883668393004c012885b05b5057e085815e821b30cc6138bdd172a2cac08489d8806b0fb427e400380aa118c2f280030e4a18243038731006a0d5cb2e81f52d8e0bd4114403580aa000c3988607087e179401a875d24cd033e47f8ab903e900d602a80030e6e118c2f2860725ba1c942cc843f2ce21a543238609082a00d411781f5237641341ad84d707ca125c27b81d9015202f201ac0030c12015414e84630bca181cb63940f21ce1cc452a873725ba1c942cc843f019e59c434a86410c8e10dc19085ef017a02a40ec81630302043426b82fb0a020fb424c81f10f3e00d4438902082f716042bf8fd504723962086c6fb0216043485087ff0f3e1f04810410d97aa0c2460d410b8b9e41da033c067062605945fd8f2a80cf0ac42c0857f02f628445b34003819e105420c80550b32118c2f2810b016e181400182a5053a019c1a5835501da072431a862f070a0434b6a91ed03ca07ac14b802e8393179408580550006019c1a580ed053a0a9430280b7087e10542cc8463045e1c1c8dd904d0d2a02dc0eb80bd039e3a4c0e4920080cf042c330800300aa0a741528605016e033c2cc846300ce1b2c31a862f12f20d8c08681eb152208a4b6a820d03020452086c6cb08c6413487a83eb09be135c16a87670d29019e02a810b0cc2000c47f85e508c602dc14e822f0516181482685d7237619340678437087e10540fc8363060602f41468067056a0ac408682ae8563594415842b58362056a158ce0f02ca3be2157cb7116762d7c5ba82af16ed0a361c4945085171adcb3b83ef04f6571c3c68c1683f307440fc40038216181433080b708c617940fa800305ea08bc4bc8df4845f2a449a28229215e082c325400380aa0d9c08586610c0a07d418a928f0c9a033c21f8463017a466c318958907da10fc21b836702c60d7c4bc8181060608bc001810d821a36cc14688690fb60a2c88080371c790a36239847b088e3d1484091ad1cc9000e0fa836703020d7c1818163043a17bc146847f10d21f6c400828b0002000c1588f911e7e531c72f42b18de6460c2238d712726383a146c88f00690a2e3ed88010136397c707912f1bf508be35b81f18f560436222823904d23ebc8d68fc88217033c20a841900aa166423185e525ba18342d7810d05160a740f481f102160d2c1aa918d03ae47b4017822f051a5974b41868d0786140414bc115039e0572117c5e525ba5b1c383836b05a9042e02a860d021a07c40f4829d0516166c23185e525ba033c21b843f082a1064117810b051b1d643b0937f23da00bc06684930bc5042e2f28055082a10fc21b80cf0c1a166c086829d03d207c4117828b0b3225e447f83630302118c96e875d083247b43b7802f0d1a04541e180d102161402117c46325ba5b1c32387bb051623fc622813102c659441b18721070e0b549c5837302f635c42b28f9682bf08bc1b9965102f6383c4228ef8821b0154306859b08c617940678437087e59c408681b715220ac41b3835f05fa058c09887bf12f104c63db815e821b015400a96710bca04341ce83a1074604c44bc8dea8263118c96e96c70c820b548f6813107b649140e7811c8263118c073410d80aa005430685af082a16641af810d026253b43dd87bf0ec64422098c437021a0fb402a836702c60d7c30685af0b36118c2f292dd019e10fc4bc96c70c8e08bc6228a512ce20d7c1c3924512f20fb41b3860d0b360c8416b830109ea058c117813104cb0d1438c4131838e04d2086c05506ce06041af810d215a1eea086d13100aa0d9c0c0816306be10fc067860d0b5e166c23185e525ba10dc4bc8647070e04c40868a5102bf31140af4131a2da1a3418f410d85ae0d7c1c3897906ce59c4306859b064249140988163038e043212fcc3d18761df46024131838e04c20fec79d0ef21f92098c131026a1eac38c415784723eba09ac7cd17fe1aac14b8823222254c413e8b9524ea2caa086c4ad045e1d54aa087950fca3082073d1ed23ee0b52067c0550322015420c8415019e0a8c086836506ce0dfc073860527fa566c18f934505ea078434240e781ce043602a82a308c6182436d40e788c6179402a82a328560d9c0db825e819f0a8c0258463018e061ca969213136204d4a14810d2d62453202ac055016a015421f809323be17942f781fd2cda03b40738521019d039e0fe82650c0619842f28055087e024c8ef91e302fe0b942d7818f01da17bcb3681d1015a07540ab80e725e64fe452886d9057e0af4805912d04c62ec407cc67704f6155a073d1df05ca16c41da916d26fe140437f83dd09be039c07c415783fa0994301866100aa10fc04991df23c605fc172818f015a07542d785b12262055c9798a510db20af432f912d04c61e3a0abd13103fa099430186610bca015421f809323be478c0bf82e503a2063c05681d50b5e16c4231827705560b0415e80e704c62ec40ab864a84ef1b6432f912d0656) (q (ReplayFast.packedGroup 6 0x7cc00f9118854b1794208860517d105262d7804111fe4fe4528814921be021a0fcc1f92ba610ec2f28613000607e40ce80bd0b5e16a421d822f877641bc6328239195907e6001822f080e07e42f284370c2509de0ac8a0284c3390c2bf8e3e81570e14365846b0c1a18d4055806505ea4132117c22f0bca07e492d81cf017a09dc87181f5209a0bb413083a684ef075c4198003033a12948208e452096414c2d29010845f0a944bc86cb0bca07e492d80bd08d620cc1178003051a183431a82af04ee0ad454882ef00ca599c0e589be856b41348db919b0f4a2ce2157c35f053a0d8c0e3919b00ca2a4482642a5845e000c146819d04ff09fc82e429789ea2ba2117c1f9045e23fc06781f50cfa2a443b7422f8bca07e492d80bd08d623fc06781f50dbe08ba146c3ed10662dba13fc82504ca571c5fc427b853a0d7a132cc1f183a1ddc60d424da08e41446d390170aca415a106cc6519923384671801319c907e60ce800303df166c2d881eba082368c82590530aca40420e9c35f0db201720dbcfff1c4e3fe48028fef00761a74a0041ad8236139a0afc8ff2d061b6202ecfff1c4e3fe48028fef002700eca0040038006486c00940038026010400181ad0bde057c16482c5058e232c02e916719e6326463e9669038a098c4b3415f88c6004c03185d7000610ec2cc85e502be06dc39a8723222e41bc34a802500c6010421d81d503ae1524258848b150a0f9404281f2836f000c21d84630026018c2eb815f0b321af20afc4630026018c2eb800302be1cd42cc8723036e1cbc02090fb124e551a0afc01302be19841ff90a882bf000c21d85e502be184a0dcc093012a388c1278de482bf16bc0db815f0026118c049806300820514aa392bf05b61f0a0dbc01308c6018c2eb8003087617942cc91172292147428d937f0c25057e0098003087617da074c0e904f609c44cc40e9940e268202ad18d066d004e00980030bca015421d859908c6184c05b9117012a131202ac2cf02bd004e02a80e900060b3c2cc85af058a41bcaba802500260af43008a91239103a6074815f88c61794169900304c64bc2074c0030bde59b42d7843b0b3241bc8d783bb032e02f202ac0032b024ea42d7859903321cec21d854d20de400c05e40038006486c02a800301d20104a1f8c2f08c6057c11381b7073a050a0dbc055000603a405a85bd036e05ec54441b7800603a402a85bd036e02d454441b780060154074804108c6018c2eb815f036e50fc2cc808527323f740dc87370e4a504a0dcc60d0c5e1ada0dbc00302be089c020846300c6015405a80e9287e30bc2de83210bde23fc48180cf257e0d7c0a281430d2e25e41c38389036e05ec2de8a8882f705ec22282391f9615f47e441b78f8e09c45d98bc117860b64371415f8006053602080f0821b2cec1378b4481e3018c1ff911881d30154231800301e203a4231839d016e0434112814380c6175c1ff80e6821b0e74020952907fe118c03185d7226204cc04340e980aa03a4ad680030b5e118c0788a5100c6175c02083fb0b320ffc0a2954703a63f7415181912b06053407040f18082089c9508227053a0e840a1830081d3000c02a80e90082018c5828609082a118c2eb85e507fe44c40738fdd09ae4dfc3b384d281d303a400140ed980a09ec5d240e9857a0afc0208063160a106423185d707fe03a2001c00300aa16642f280f1021a183c30980b70e6e1c940af80ed0d29057e23184e10a4215c48a4856f003619ca086c0552b0a03c400185e52ce206dc0af80ed01fe1274086415f88c6179496e815e836f0b0c0afc1db017903fe29082fe81e310fc001841501e203fc05e410d88c647b426d85710ce615ba07fd1890c6a3272078c05501e210fcb38800315b610542cc84630c1a1cdc392869509c215c40de80bc81e30154b38800315b6105423180f10ed21d949bf84e1290a15c40dc82d507420154001967101e21da456d876526fe1384a428463082a15c40dc82d5053a4ae4304952a81e3181420a84630bca5b1cb198647231227da077c463226200d6b5880e680070154ac2803500aa000cad684630bca59c407786130e4a0d5cb2e80f103e903be02a9671006a000cad6859908c617942d7968301fe1c94018860306ae597496e918d036e07ccb6386410d2a0cdc01280ef07761234922850081ff0154b388003006a49a405e900308c60e741d081cf1d2618c490084df2da903c617a822e815336548808e34806b000c05480552b5a118c2f280350c1e184c05b87370e4a033c07f852b0d0e1244a4283b521ce503c0fa904d06b60fac8f18631298202f201ac055000656b405480350b3616c408681eb0e4a00c4295849509f6057c151819101e107ae02a958500aa000c0548035021a56b42d8859b017a057c151835f0e0a0a3418f410d800603fe2f2914907761312054c0550b32179404b91df01da149c2949671236a4dfc35a403580aa000cad684630bca00d430786130e6e1c9406780a923be14ac2489485076a439c0fa904d06b60fac8f18631017a072c74940a9802600942c481f71522499a01ac055000656b423185e50b3616c401a80ff0e4a00c4301957d25ba0dd49bf91df092a124424689b103d601a43f883830762501c18f864706ba02a484d827e815355f427d8163248a02a4132953104fa) (ReplayFast.packedGroup 6 0x179496e800317d21d949bf811100ca047405a81f8823b089c11294612bea44ec09984e3019a04720fcc19d0006019401584670bca4b745f4876526fe03fc08885b10b3649a40748419087607e415082ba83f3010489d92d30762072c0fc4065800617940328407086e16c4309406580ca179492d807b8006067403d8e4480cb20cc01581e9012a0ecc001828d033a166c032864d0c0a076c6298cc919c2537c67780a7806e16045204065805607a400184670bca4b745f480ff0eca4dfc03281290c8a06f404a80a7070607e6249857080cb07a42f285a9012a00ac2d78425087e119c96e800317d21d949bf80ff022206740de82150006179408892dd033a019414e805e80cb02540fc8064842b00549d3831f00fd07a62f281e924b602f20f4c1e90c0a00ac23385e5017a024c1be88bf01fd07a693481d3887e02f208dc57b20a500ae01586610006179430692f727ee4b7408882150236074c20c82a50eb24dfc2d780af074a03a489d892b01920ec20e9c11b0056198430692f7083217949fb92dd00060444152875926fe085405780e903a61efa074d38501d1046e01586610c1a4bdc20c85e527ee4b740018111054a1d649bf821503d20e8c08d426589b20472009d0411c8a412c8298013202107a6020822703ce157ca30411b842a010401586610bca4fdc96e860d00064bdc1528759022210fc20c859b2d8a56440ce80af023616440f4829d227600bc1ef822f02c615a2117c7731c8638fc7208dd70432380a08dc3ed028a046c3df4215800600ac330860d0b361794b629591033a07aa0fcc0bd014e154490041d3a5e60bcc064913b0761046e37092d2805707e405a802a821b0514282405da25a0e5c02e8c0f12f21dec608402b805610ec001819d0bca184c2d485af045e00ac08d810c82c301eca27411b8876179430985af0b520d1c20e88bf20dd04362f2819d000600ac21d8613021a046c10a912c823716bc2d4843b000606740cc854d19d641ba086c5e5033a000c015843b0c2641742d785a924d207e408682db0d6e1b2c837838a821b17940ce80030876184c82e85af0b5249a436488ff27f241bc9c2807f052a0e2c9eb80f8805707e405a802a8107020c2ec82768107176496d402b83f202bc015407b84723f02016c0831c8237bc0b48e02805700aca0c964f0c1a07e40208003033a00b43a486cb12f218d403d81d5039e075c1c2815d021a37d4a3081e502360fca086d05d0c1a1934617804103ea46ec826808705da15641f683a7099212040bd810d0106390c71f8e410a1649c2041c23902ca3bfa03dd64f008201ec03e808300ff1b641af8ffa80f707d447f905d0bde05ec1928b970aad00b60ce800303f200ac82e841f185e593c020807b005a01f403f808383ca0bbc017407f8bca07ec4b08352805b17948dd904d005a4384325407b83f201040158c2f00fe0204041807a80bf085402f40eb805e0b64b2585028107067400185e50c2610dc20f88ff019e07ec3588597224a192c131817b070e1b641af8fef1c4e3fe480285f51e2101fe001819d03ea23fc82e807b82f61ada02fce2704723e8a02ec39702c100ae0fc80af033a000c2cd85b10b5e01744bc805f0d9607e401581d52d020e14b2e81d70d1a020c030807f00f649a482e8295071501ee2d48041083203a416881e1270a139c03d802e81d32984132408383da0d9464d406180824b4c04382ed21bd00ae0ce80030b3616c42d7805d12f2017c36585a903f2010413f81d303da018403f808301d249a482e8633052a00ac1c583b1059a1d9c8da849506860342074c19d000616c42cd897903a607a42d7805f0b52179420884190c0a04441d8876f05b21a3403dc50101d60f0a030c19d000616c42cd805d12f207e42d7805f04fe074c0f481ed0d9616a4020806124d218d431980e900560e2c3b38695092a00bc03d827a80c316a4020911900c220ec132427f8b5e16c42d48041000606741f6905d028a09ec13f81ed06be1b64172427f810e0a54030883b04ca0e2c934427b8d961bfc34a8491091a140a132c5e508221814193405f91fe2944b41815f04f60b940e9405d83f202bc02e819d0006166c2d8805f07da08340fc8083010a01fc2d785a900824174132829503aa073c13f81e907620b6428080eb091e45b213fc7bd270a005496d871500ce280c375839d04c609bc3864265833a000c82e805d00be07e4042828a842b08dc1218e1482932fa4321846b04c501760ce80030b3616c42d78a51057e0af402f83ed041a23fc27a81f9010a010494e86d305ea5a0c04180af04c6052402e817b0da905261b381c702f62e5c3e3405f8592000c0fc81490b6201040ce805f03ce07b404082ff04fd017e0ce80030b3616c4164820d03f205242d785a900820abc16281d5039e075c176832d08be021c96994eb00be08541ce8b3920ba12cc7c4857f04c90b160ce800303f2052416242f5a0a2392c80b88451e510b260ce80030b6207e40a485af0b52010416481e703da020417a82ff83aa26fc28394c9137e141c08d84d91c0e45b217ac07d03ce41740208a4d07060bbe16c83f285cb1a747f742d9892606b2164c2b520ba010415782c503aa073c0eb82ed065a1ef422f92d329d60e743d242c58516417215dce45209640444228f24856b043c66442af8082))))) (q (q (q (ReplayFast.packedGroup 6 0x7160c88370826b561401280bd0c1a16c42cd80030bde1dc409a8c45028a17f40cec2f503be1c8209ad585017a010430685af0b62166c19085ef028a294417985fd05ae4eac1b3801f02c606040438a4507da13d411781df0e4205ec09a4025ab0a00949fb85d700c607c2012d43d004a04c621d966e804b04c41ce83a123da4fdc05e83ff02860f9c1078024826318342d493f7000604c416585c9033a188454841318c1a16bc2d485b10b364fdc0018771033a428c55c81ed06ce058c0c88621026106760a680bc819b03349228264811305f4044415588d22b02065d5790195038636780e0829316a42c141298876445a005c08d001504763248594822f1a6c36040ab8caa18a203dc08d2afd019616982cf04c60b7a015c1170389004e05581770239000e2f7819d0006019401580130e6201ec2f28661040e017a08ec16f1c0501ee03d819d000617bc032802b0026198439785e5052602d40f7407b8bca000c0098661052617bc0ce8065005616c42cd87310e5e1c240db904120a64044722904b0a1600ec2bd81770fc5004e009807b01d707548f14061828a249c283402583ae0182009c5ef033a000c032802b00260094233807b012610fc8f183b309a24edc0fa811d106603ac0428030823b01ec05a807b008e004c0128093076617bc0ce800300ca00ac21f846709a2478c9db85e506fa14841e981fb03c207d452a840721ce141a075c04f086e119c0aa82b2814f19fc345874080630b0c1698228804b004c0ce80030bca009421f91e3008e081c0b1864d00622ba48ba849909f6029c11b8fc0814f40147ff85bb1ff100c601291e3032e17940098025040e19348f181630bde06740018065005600c438480eb014e02d401240a7808e295427d8a9124ce029a075d04720ae171c82840a7880e0a3405381c8804b00948a18025033a000c08e4025833a000c01285ef00ca00ac040c73b00bd009601280af0bde06740018065005641740188a551522499c203828d02f60722012c19d0006017c2f7819d000601940158025006207941518737017a010452a905d028a08ac03e808501d5009609480bd0082004c0fd81e3004a17bc0ce800300ca00ac39287370c0e00c452a905d029218cc0428081104a09b40e440818102021415a869507e6122c28341c998362fd43c18824829317bc0ce800300ca179445f837d0d2a05141da41298062004c2f7819d0006019401585e5114e183c20c80bd0082089409481490d721d0434586f50b9619020a4c03103ca067400185ef00ca00ac05e8225008229542f2873705460c9c4e38691035a131c0a280850a0504a645385e503f6165c19340a7a25a08dc7e380a71f79047641983ed2ac604a2018c19d000617bc032802b0e1200c43268149023905865cb8557173505268f18163032e410482985c72095047608e8013033a000c02f819d00061794a9b93fd015e0a34094d04120a63914825829b1e4904760ce800300be000c0ce80130bde019401580bd20ba07d41ad804103ee165c61788ff132a27dc35085e52a6e05ec0fa835b27fa1794a9b8003033a192c238841d29f600b2018c0130bca081c03d40138bde06740018065005617942d485af0c0618240098467084a025401881290c8a082c19340318bde06740018065005600c42f286030c1216a42d78013084a00940f988ff12464172009c003033a047405a801300bd04ce41281490df5043e664810f0419004e00185ef033a0194015811d0b62166c39d80b520220584009411d8bca000c2f7819d00ca00ac301811d0c12074c09981c883a7179423583bb043e2fa20e4c5b1080e0a34301859b039225e437a9267072226eca6c90531f823b0c7fd8b8d1ef50726203828d017a478c0cb8825049a1c2c0a4d59d0f122fda099c0030bde0674032802b0b62166c39d81ea823b240c48582bf057a499c0a440a78b0215fc82440659196337a015c0030bca00ac2338065014e19843af918d17d24b8c46283368157389c7b1816d1ff1029e2f280a70156184a074c7a50f79029e05380af0156029c032802b08ce000c0ce85e5042a417445f85af0b52000c2f2829508ce089409489610466192c3b4811c815702ac0538065005610542338adb093a04ccafa80e8826730bc0fa94bf039e2542074c95128c102ae20c80a700ca00ac00185af054a5a0c36587690eca4dfc05580af01d102ae17681d722760ec424784930a01029e001828d0056179405581e90c2602541d98003033a17942cd85a90b6216bc0ed842518a6332467094df19de193405340ab83a61054032802b026618140de80ab231104ce0e9802b0c1a179423392dd000610545f4876526fe1354560406580560194330957280cb0724032827f010a179409982770c25047608e869484ef09dc032827f00561054233814515b612744e584dd28c109fe09985e50c26000c0328041026630bc20a85e50056119c45f819d24b6051424e82630466017c82691bb281e448c9b04277826618320fcce3f0b023902099c003026601940ce81f90c0a085482e8085052907e60158003033a49a421d84670bca4b745f4876526fe4e842d485af03f216c42cd82ba826704cc0e4c0af00c904ce09986050006067482e81c9042b00ac2338003033a17941be8ceb01fd07e62f28093087e1092099c02b08ce) (ReplayFast.packedGroup 6 0x21ac3ea80ad28e646f402e81b1002a3e3c25191b6819f02b471d82391f710226044854c80e3033c038877519e60062038c0cf01c203a432a874d0ffa1dd400195851ffe0e5c07593cb00e23042075cbc529062eda074c0cf0eea000c67d801881c3033c3ba8ca50031033e3ba85ef11960062062c2371d39021661e9483180901f69d984992a8501ae0019074804b16042f0401fa04a563c7b840198032007c8f181972b0a009457496c50dee45da012c01f2b0a01f4805801923c605fc21f90f1038e000c55081d504ce0e4c0cb897f03a2063c0b180b5008e024c6d8810b243202142808507022a101c1ec806b13620ea416a93b706020874012906920423e1c4368f34804b058c4458025027a36cc01b93951db615ec76a408582161c2400192f314aa03e4387859b08860214834902120e2274479a40859116009407693f5006e36ca03ec01f2b0a00648f1843f0006099c0cb897f03aa2a8407e86c90d5a47349fc8161225a08dc3d58fcc803f006403e87350e4610ec00f80bd0082051406283ff2a8e4394254937f239901f600f80bd003201f404287c3026e010407080e8810b007c3e18019017a007c03e873706ee051406283ff021901f607c804127f203c40624061987a2e542b08c32803f02f400f806100fa021425e407d803e01840c980bd008204dc25880190e6a1cec391800300fa42243d191d526fe1a54a3f804101e2173203ec01f0266006439a8ab911fe033a030c019003e1cec39180bd00062a840758135010a01f407e94d303aa073c3d18c9b288a13c4166804100c2594ca664135803e006439a873b0e4610ec05e8041000604d40ea90890f462a14456814920de0d0209ac01f01d604ce0018019154203f6ace86fb01fa1e6c3c48c4681fb1becace8c110f023032075c0190e764bcc52a80cf817a006436487350082000c48182bf045603c4456846d029241bc067401f817a0064001801f29a607540e781d701fa27845b580e10996534c55086f901d619743d587a516e503860eb81d50e6e1c9415184a50bfa150c07d85b10b52021406480e113b903f600f81d7003202f407e897f16d604d40428833026504d65428b6b00062a84278804101e211b409a81f481fb007c00c81d7017a1cdc1d0890301fa0214419810d8a0e14cc08640fd803e006454281f50742240c07e41358c120ea44dd40e983221c9407484a4826736c428341198cba195483a401f80060064550801f02f61bea07ec0bd0082000c078846d00321c940a2822b07d20ddc1da8118819f0fa4067401f8006006452a801f02f603b207cc6ad019d03d60c0815c81d7073c0ea815d0966317437687970f0a2e0a074c2a32aa64b6c07d953f063e123c167937e802b056c0ae83510029017623e88691106017472e8df91cc638340b482e080bb28a40b28f3d02da3bda00fc65d0caa020a00cc01f0876006402e87a3068e022621d84270a3a146c9bf860a80bb022400c900b003e10ec306943d0c2216a42d785e900b9031682e800f0143223c72b4089803e022421d80032cfa3112044c01f0032000c1338003021e10ec30686110b5e04d42f483190e060b3c108405d99f24fc42a38703124e1b6416182aa803f007c075801f018a006402e40839caa08e47e8405d839e07540eb805d0006520c3e187bd011203a202ec0bd0006520c17c88ff2d0603341d386810b5e1ac4166837f09ce03ec27f83ed010a01742ec808302b22cbc11b829080ff003c82e401f818a0064001801f087e478c05a967d0c2205fc146860d0bd20c742cd85b10b5e099c203813502660934050907680bb3ffc0078ffa803f031400c80bd003e18342d8859b000617bc07e807f03da1b6490a805c80ff031400c80bd003e000c30685af0b5217bc07c877123320e443b593cb059a0af434687c309ce01fc155855501ea017c0ef84b3062d03d607a81c881fb03f40db407f8bde1b6403f80fd83be3ffa07cc0c50032007c02ecc450f85007e30685af14a2051c001860d0b5e294415e8771057e4fe447f80150b62166c2f780bd04d601040f9801f010e13d407e819d00ba03e2062c0190006031421f91e3016a59f430881d502fe063c0e8860d0e0616c42d78267026a31143bf810b0db20aac16191d509ae140424c82371e1a3f4c0a58ea4826b4fe40af900b225a03e2044c089073d04c635990ef012e0df2087c7710ed60af433e8a50819b0a5c419405d83fa0172062c00327ee18342d480bd029a428c31040259d7a40c481482191eed0066a1e8025003204c4ac2860d0b62166c2f780bd021e077c659823918d9006630685a900324ecc0cc82892a85006601295850c1a16c42cd80bd026a0e740eb80cd28c2019c00c905d0a761c82033c0c50a85006609a839d2b0a009405e80cd28c2000c13380410c1a079c00c81ed0b5e5a0c2d8839d0006520c30681d506ca0c7c346916d00cd033609a83a12b0a009405e839d2276000ca41860d0b5e5a0c9cb85b10b3650f42f781c5039e075413390f505aa03349c5916d033a019e00185ef16fa00b4033867903be1c34765825920cd04d6ac28025017a18342d785b10b36000c09a8ab903da0d7c1b39215032231142f7819c826b561401280bd000618342d785b10b3617bc09a82cd057a29440e2819d188a1dac31f868d09ce45b40e4c1d10a01)) (q (ReplayFast.packedGroup 6 0x2ad499d83bd1f32468c7a3811f29e501f605a80cd021e52c4018807d1dba15ec09241358486241a092c50b1cce0494aff829f1e8d049673385f31f31043e018907281d304eca23900680630194018902501d200c406680650cb64ddc434850b0af62b5c22385be8063151407481350212011c032828f019a196c9bb886710c2142c1d5844710d2487c425810f006235fc95a8f0680630654190850b0af6011c22380d302765244151803115221d440fd859b0aca04946c2410f8756196c9bb850b088e21a490f810e8267141c099850480c30eac0309160826b02d40844133891606b2095c06115610426123945a81a308ec709406580ca0344084807d801e4162032c12b00922b3409583f9268e429435d80490872024c06887cf021203340999459212a01f41fc9347214a1aec2558093087216ac032413387f24d1c24c957b2b8a401c84185bb02ea3d1a095c0d11cce0344a5d4125874630145958907024a0b8c2b39111108649fa08cc0530fb242f49c08fe4822f401c1218e66822b003c7e040d181a2571411d810f848a3e9a085c00f1c890346066810902160342086c00f2941042e12380af00de111c0a2810b2582219c85e823b048a196c46a8e231ba20e8c6028b2b04e2241c975410ba27a15eca5140d181a203f61238e6a81eb484c2c640d18212034400782471c89034605e804f07f203d420a80d100ea2352068c0d111a903d604a83f9009e0f241e385b300f9034699584df09ae56244ba8465074603f406881b10cea535c07a81472d9503f699584d72b1225d40349003012a26c4a6680fd0b910426074907280cb019434a846320be1d641d480550f7501f6801897500f903f639690a881c302d407040f98e6605e207ac1b3061e03d2076c2471c9903ae1238df080fb1194034932b2b124afc276859300fa0732074c23b1f990386123823b1c2d0336845823b1fbd02a6a588ddc814f0964312407d87521ed437e827b06f901ee1338bbc80e33004030c7ef00f50066001857f015201f43a6874f0e961b0c007877500c22a8400a8071003244f43ba80cd01c230e407e85a7039e075c8718c35172a2cac5d281051a26045c6e24019800600542bf80a900c21dd4550800f00fa1d2c3a680710e9e1b0c2f788cb014e0384057801881c31dd40668c3901fa073c0eb908921c62e5459585c9174a04141758c370406170468982b880e3033403840d98b42483c2ea4071864230e407e835906ae0d340e781d716e62f745f88b951656036416e869f05310186054857f002a000c21b8775187601f403887770e92073c61c806124f25a0c27785ad078902a6001811880fb1dd403e40718eea01c412f4089806e0fd49fa408588ca01a43a684470afe219c042862310c2092c2db8e9325960faa03ecc3d29062a84038c10f0f15017676f80071f35005600a906b00ba0054038800300fa022480280ad046e386a044c0ad2ab638d4731865301c200dc1fa93f50b360a0203ec01500d6017400a80710006066432e80890152112403e80af1b7902a611c8fe280fb00ec39d83f500fa4a9a02ec01520d601c400a805d015103860578d2e815302b4730405d802a01ac00a805d04723f5202ec05d000600542c0865d04723f8c224937d14ca3c12044c2391f65017600a807100ba3f2c05682391c9d017600a8071000601740358089015a3962044c06b011202b48028f891c12144418d4089815a398a035c2432009017600a8071015a398403880ad002a000c02e823900d608e432e80890b023f52044c4490076569c514886902c605943ed884b011251cc1fa80af1af9022679b92a51de101ae0018fe280bb40bc8118f6f2cf605b443487db015e02a200ac06b0112005432a805d0e9a01c43ba8003030602b443994d1242a2dfca118fff072e03a4608832d06fe0e9c5f382f701c22cb406c8df081c33ffc0b88f0080d701ac1d5801500ba01c407580ad1c0a385c047851501c103ae02e80ed283d03a612880eb2796304484480e881db022402e8775000603b4b0284c081db017404480150472066432a874d16fe0594a7a8f008113022402e801500e202b47268e310a160eac70b80cf81220382044c01500ba01c40678089283d03a612894951789022632a874d0eea000c04481b104723f242be8c3d23321dac37f80f4811303a41d5808b011203847e48cb908a615f47aa8cb11f7a05b40578d7907e24ac48eb954b2b6503a632a874d0eea000c034846501d246dc9e582391f9215f461e40e98756022c32a808901c23f242be8f5502da57fc780819116e5038632a84530255033e02e815681133e0428a8f7e80d7407402ec0150e9a01c43ba80030afe194c02e877123321dac9e582cd06d206ec34686e51d26139c035408588ca01a4329857f08a61d3443788670c4622d443085b722820fac206856280d71dd40428bf1177a2e54619839707320a1412882550d8e04243e4405d802a194c2bf874d1879005603580710006005422680ad1cd1005603880ad0bde232c001801508761cec0cc805d18f2022202ec2391fcd005600180710afe111c32e80cf015a005472e805d015e34ca02ec447006e0fd42b292a70b36127c2978df8802b08e400a80af1b05005623e8869109600ec514816307ea0efc2cd88a70c1a493c384847d10d2212c1fa83bf0b36) (q (ReplayFast.packedGroup 6 0x16049be8efe8143197422580a10472003c63f8fbf001e59ec43488670fb642f486780010c5902860079015209e00ec2c0802514524df47fe816d1e4e0ce47be4083815e3b3408480b5002600540a18e51016a02bc04182391f920284806814b271a3c62050c2391f7a00ec55887e70fb64aacac780a11dd9050e08480b5002600540018c7f0286393471f8e551c0a2ac428887ef10ca385a0a1c1090026005463f80b5010608e47e482391f5e3ef401d8ab10fce1f6cac78f8281cb0304072413d8b0215fc83f410f8896111c6ee4109816a042408740ed801e3f0a009c0b50025021e7488e7f10da3aba009c0132436021c076810a826b08dc70a40e58a2244bc24f80d98a82039419780d8822b195c82d40ed81c6021a075c2391f59038e11c811481b314440609171225e150407180e521fe0b7441b87f92529032e1f2939b0799021e05a8e51010e004c0659405283d032e447941f010e004c39883a32c361eec3ad80cb184a0362065c0cb283e021c39887270c19032ea0f8b1d010d020e0018082814331fc1344087802602bc09a808704ce05142a9806f01960c841d180a11ca6376472a865104b203aa050c26701421ff40758651299503ae5de8bb7164216141718897253228bc85b40a1848e41e2043c013015e119c23a8087026a04f43af80a129720a0c19b40a181da4192043c01308ea119c90d80af010e04d43af80eb07465194ab986dd0e1204f40a1833701420a4c1c688c30d4a058cb19850909de452c0a38dd91c7e162c7754147a5561f7c86c8541093e091c80f4143884e51f482f413d8f9e091c63440eb802604d48a9808701a614b40d180ea826b41ec1238e5681d73ffc00980eb20f6092472b40eb9ffe11d423380af0ebe02842f685eb01d6105c0218403078e46141218c6881d702bc233875f0142109c466842b0a5a11040e7821281430cdc02a838d1329021e04380eb1e61021e00993a108ea119c0a280af01421d7c06583a303222654ac18087037e417c19b40cb9ffe09141219638810f0a9c3d44013816a004a03fc00f19da090c0658ffc802700c41bb801280bb096496a40139512004c018805d07fe0514001807f08761cbc0a184bd27e202bc0018e691cc2377c7058df7010e38aa03fc07f000602bc7348e610cae396c6ef857b00f501967348e610cae396c6ef85391c150176018801300fe018c0a2800300de04f419083a30e6201943dd874923320d8c057826702c6060402e90351a02195c5908bb7038e241c5c3405da5461f8445a805d211a112432b85dd1fbd017695187e1116a1f64223805d0cae04d42ee8fd6827b00c4009807f0bde232c1ff814521ca04f421d872f0906051c25484b723aa18420a3c72f08760ffc87285470a0e1074214851b0dba4e642c983ae827b00c403f80af002600c4001813d028e40d40ac8157205505660ac96111fe105660bb962282af195c0a2806f026a40920a3c14500de0a7c81a814d028e01aa0a6c14d1fe205ac7b6414d82ee327a0a3c657026a090c7f841358af62cac5b981d5038e301409a8b94827b000c09e814700d600ec32b8449073e28a42bd8222828f4234842925f1e9104f614f811b823601ac01d865708921e9404d8a290fb215ec85e8f8b23ba3b3a08dc03b1ed2026c3ec805d211901fe03f8e50810f03040b3922680ff4074001941f07461cc43dd919906c6058c0c080af0076026c3ec867b1f05004e009807f0279004e09e8087006204f400987310746000c3dd9199028a050c08d83630302051ca27800f1bde390472194b71c05051e0078f7b2096414c79285152079046e39883a303220d8a009c013010f003c80840138026000c2f788cb0906166c21d872f27e233e41d58087289e046c0a38e431bde389c70180c102ce103c70a41478bde129a08dcdf91c5a398c706803d0a2a059c1df88492176443c1828e20810f049c121869c8027004c72285ef03bd004e00188470bde00ec0ef904b0026021c0a38657023628a49be8638828f415465a8f2705d23ff2009d04b0076414c82d86570af6004c51440878006211c9f5808709320ad45d68cec827b00c483b8145000604f430a8143887649cc1d181990a3a538caab413d827a053430a83a30e621eec0a1901b201a40647b58f19015e572475941439ca21854001919906c6058c0578003028e3afc0a1903e828f4a8c3ec90bd028e0db20a6c0030c2a0e8c0c087310f7646641b1414b95623aca0a3ccb515623b3209ed06b027a02bc0018b1d1ffe10d42598fff028e376411e8e9a828f39440a1d2a30fb242f40038f7915623e1209eccf7010f54f40a293ef27d6031c01f953f012e000c09e81cf035e467417984f522760b540438209005d04f69f780c702fa056488194d70d6503e6031862680cb4c0c07c92bf08221074939403180ca00c418595ba822700dcb3a406580ca044a092c2391e11044e05a810fa976399a07ec00f1d850196018830b00c90386a58807d848e377a032d5bb00ca00c446a80fd07461ccc9a887bb26064c0407c819900820514a76899509d61b841c892d3227651841128113048e042c9298143084200ba032d07301c200c4621830b1ca100c6032803100fa40ca066d1612486569a03dc25900f501f60189083019a043ca58803100fa56ec76e80470af6370c01b83f5034e) (ReplayFast.packedGroup 6 0x126465d844c824f11bc001865d1115044e801808b07ea17bc465846f0006195c9938869048617fc39d872f14660214078900481170264237808b0179043611c8ea3021300dc1fa844b02124ba4089886704de54d2084c27304fa5aec7a8408b811617bc23781090116049c1fa846f000646b411c8f0b08ca000c0c8813b0546523c29780fb27ce1afa045c239021a3f5c1fa932710d21f6c88086570892022401b92a71972022c29a8531089204dc0ee8d04821b049c034846f000606f426d81550ae6043429181c30e621db2084c239021104de35383ab0a62104a093c46f0006113404c83f5264e21a43ed9101026e049c1cf413787ea4c9c43487db0f0e4402073d34f00da004400e84612d62517c0c3830f0282039a047c08f0122357a099c51f03120e52098c16f02ea351a08dc11b02c604c208dc03707ea1cbc08d854b0c9a53a2098c3f502364bec951412788ca04ec8d9813f27de10542138130821b11a400184db193a451ca3c8573082a085c1c7810c823b11bc70a8e4b04c2380c04885df2cd5046e1fa8126821b465c31b860a8217000c73441099fb2000c7ed40f99cf2580473740cb808a0612052c86708123982033c0670195002612d864f0ba6112c859926b10d2219c0048815217a001411a814f014903c621d8465012a1464268837d0bce136c493934b24ad03b6224909081d710548f040d180f618bc37093bc816b19ac0184075871a00aa011c02300e9019eb5884370b5a019a010c3f9004222e2057c25b1c3901d61fc84611172136c8b296b1002201b48cb85c907921a2c20a91470ade06fc3b694ef248a2c32021c43707f2010a033d1d5056d010e23096b102390066237900b00324012011c46700460fe4b58402387f244c423184db22ca1a942e19245035229f2010d16500da465a00ac3f9268e429421c809322ca14f4ade400d8a22023422485df002a1f9c400882d001a054a00ac05304b64c12009c023227a004c90d80d101e20082009c04300460fec009807b00ce0054335404381d6000c03a80d10042004c01180b5008602dc3268145015e100c872846d2d86346424c800f1c86390401685ba81d7034405a810d004101d603380750045034600980d10cd60ddc01140e38fde549a033c02306ee019a011c0ed01d6008c05a801300f603e4071866b002a043207cc0eb016a1a22078c0b5021503b607584c281c7000c07140eb81a2008c009807b0cd612bc071c43b0e5e02dca02937524e64c248cc851d0a3650643dc86c926fd034620580d10006004c03d801501d9034605a800301fd019e05a80fe80cb3aa411b8e98804702d4057802300ca0c3471940658026008401180651baa019c71d807b04b2003c717864d028a486c1ff8e350af64ddc76988671c0242f414f8c011bda0694a6b8e2502ea16ec2e384990a0e1ecc979833e8193112c9bb850b0016219a033c02300ca000c0688e3880cb0084011800f0026193403280671d763ac42248063019239cc9be857b0c3d0326009807b04862c7475340678046008400980670c9a0324225921b04723bf4b4e8fb280cf019c011801300f62c740ff40c9801e03aa033c11b00cb008c0018063848e40ca011c0231cb6008c199404184723c0a011c0230042010403180031bc6004c32680651bbe0eac046921b1cd2398463084ce80cb003c6f7944f1359018e009866b0082008c0108013021601ec3268df7093e005490d839f0b763982020c0130c9a008401180410006018c03280fc80c7038c90d844b04723c1cb4e8fde8083004c03d864d0042003c011866b00ce3b0c06480158746018c23185d7008202dc1ff91ff01f2005407840c9801e3b0c90d80c9088e01aa033c0130cd601ec0108023008202dc3268067074603b4031846307fe47fc07c80f10bae00569cc929b09ae137ca30862f002903b612380ec80cf112c033921b019300ec24d8a290af601aa033c00f0211019676f8e7b243611249be803f8af63b5a011c065004604cc0094023804601940c88137007e008400980b70a860ce403d866b01920e8c0ec810d01e2486c1ff846323fe03e4113871b27b643940339398821b003c0868e4680470194009802302672c7403d40238046046e3358012804700840078065032204dc01f8013016e008c2a182a300f6007406483a303b23b0c07883ff08c647fc07c85d704f2089c9cc871b00cf1d8400a40238076064409b803f002602dc326844b00ce150c151807b004600a406480fb074612640ec92a707da117c87295f528c20e241b087ad0e5a47fc099406581fe000c0108117053e486c08d80648287093c12c8e20822f003c02f41099902401c1238e2681ff235408b40b196121ee2010c0b5004101ee33880030cdd00862058e50802b1cb401086dd0d2a0c441c981c706c5004e009810907f601ea009c07b0212004c90d8014810703fc1f4407b82120ddc03d407f801e3924827807f01623c9a03dc1090026005403d8083001e02d4a028143026a389a0a1c00f280a028611c82431f45020e0098109002a01eca028fff016a17e203dc0130106197408480af0006003c05a807b1d62375c7608ec700761604224802514524df4754816d1cea0ce4744407b8212000c0098015015e020c32e800f016a028472481f900f50286007823901423efc225800f0cba)))) (q (q (ReplayFast.packedGroup 6 0x3fac0428fe0805f01240174045801a11bc00188cb007f013c017c3f92656135c8fa843700d2119404a8067079100ae88e800d800200ac0179033008e478c27d819702fe00042378003007e00347dc82371fe90036000800d10ce42f48b0818b1d2d00362378001264e197c75c8fb5001a3dc201fcfb1046e3fc2017c0ad005700ac00082391c6d00ae0008fb4802f31fc7a940058af60332000c005047600046bf4005802e370c000c109002e001400094b1061601f2000c01729623b3c00b83f5006e0014000865b296200ac73d849f007e5072015c01729620014000802f0126196c01b83f5027601140c7825d0546150c532949101f600a4548849900565074963857b0b023b6a017c01707ea0014000824729620eac054810f0a160f546e84001802e52c40178ecf0002005ca58800500ae0164a5880fc80b30fd4a8584db290a1a946428e8d1906491402c8e7b110a50ec2c081a5247a3b8202ccc850d4a196c01b83f5031e11dc24c941d0b023b84075917280af52c476f402f800a005c070400988de193432e8030800b005c266400180ae0c2c04380051b6a00040178657000a032411d8d7c8003021c02b80092bbe126400083ed001e00bc0028089275202046c44009805e001402b808704b2003c004817f00b20fb403b823b1aed01660048087001e09640178657000a544436280592a163142004c087001e00bc2e9800500ae11241d5800907da02246cf8d630a22106c0388245116206946c4893b032a10b48f04089a69e459402885b7219e482c0534087802e52c40028d428003195c224833d00024a9a03bc44922ca4d3c2db80772416189203bc01d00a247c4b4c4009805e001403b8d67001235ea03bc02f0c9e4d944338005075651ac6b5402f802e370c002c057002e0fd401b84490cae4a9c24c932710d252c44338c4b010e001494585090a3e11241d5944d244612d2002c3f5006e112432b92a709324c9c43587d510d2212c433800f189601dc0178ec1093e001473a402f80ee312c76783f5006e112432b92a709324c9c43587d510d2212c4338c4b093e0014a8580f8800b05fc1fa8093008a032c06390eb00a2001401782f1054614240f0874680ef0fd401b84490cae4a9c62580771d9e0eac1a4849f1cd901de1fa80370892195c9538499264e21ac3ea8c4b0756022403b80c481130d2412280771d09021e24c94b101120484aef8ed9010e4c8c74740878756021ca16408989320eac24f8e7d02764ca4747841b010f177c750405984b2023432b800f08920eac993833d289a5444437800100b222d49fa92a71276167c2ce936d0912226a02bc01708de56ea00bc017001e015c6d14081846e35da02bc05708de000c040405780ae574c00b8db500ae5614044808700ae005c04886570756023c04582590142133c76985df1abd028680282371af902460bf91e2811302b402b4087810e561402b408780ae005c056950b01120fb48b2934f0b6e01442da80870cae112404590cf0fce1fb44418079100222d4a218d731a92357c098803d01c9022e69e82371a75022600b8089010e195c224847b10d2212c00b91a31a9608dc6a440898b6a015a043cd8b046e35ea040c0171b89015e00b8d31002e006611c8d7e802f005c00c80572ba6003c01b83f508de000c1d58e490892195c9538499022e094c9819405023a390a02bc0570032003c01b83f5015a021c2248657189602049538ec10336127c73a408780ae006400783f508de000c763904f156a468c2da8f268103015c05680a080af003c00c80171c820fd423780031c92112401b8657254e127c6f780890b3604d42978e2680330064ae980808033005c0458081006e0fd423784490cae0224953859b0932006402b81a10179015e04095d30032312c00b80568033195c22480890b3602041fa8037254e126400c819927c90066056806908ca0fd4993886f116a21a432b803708924a9c24c80890b36020400b846f00060eac0438091046e177ca21882d0b6e14241f5923b09b619bc00c4087a00617bc465846f000603c470d80851c461cbca0c923a8103005c04380812b0a022a040c0870102005c62580a52b0a376a052c0872b0a0fd422480370cae4a9c24f8499264e21a462580870102005c1d58dcd284237442868dce810f020405080a508de000c00b83f501aa16d48f1817f010e2ad48d18f17046e3c2a050c017006e0fd4224865718964a9c050849f018b031475540a180ae16d473882371cdd020605080ad0102005c72d4081815a0fd432b803708924a9c24f932710d2212c04080171bee0644a394081810211bc001810b046e4022085c46f00063f9a06ac46f000638b411b8e20814b11bc00190848143005c056808b88de042a040c08107ea4c9c43788b510ce195c00b808b200a02b471496011c21022e2248f0e8103020400b80ad01aa0fd4052932681030fd4993886f116a112432b8f0e802f022c007846f0006005c11c8fc50132003c1fa932710d202042ff40178116003c2378003002e08e47e24017801e00dc1fa84490cae08e49938089254e21a42cd84990fb644040b180a11f7e005c30c408b88de000c0458113021a0fd411c9327189621a412185ff0e763a52089c08b0bde232c23780032006044c11c80f11fc6111c01b83f508de000c08d8127254e) (q (ReplayFast.packedGroup 6 0x17949d984f8828b036c00d811982aa000a06dc0070296006c001843301da0464079951f07da46b4825800308ba03b42f291c7028a1f6442480db25450466001843308ba03b42f2811b2a42046482990b91ef5052e003801b000610cc07680b901e6547c1f6814b02a33914001845d01da17948e388492935052e7308003086611742f2811b01da382c0618151050238aa0a2c00308ba03b42f28156800f001c00d8145000610cc22e80ed0bca02ec079951f07da353c0a3d1c7022f212408b41458036000c05d80b91a3d04ce2029354800f006c001843308ba03b42f2800701e257bc05d83ed026605948d692a30fb2471c0a283fd1b3d0516001843301da57bc1f6845d0bca4a8c3ec91c710e2126405d9603000610cc076951f0b1e369a099c1330005001e00d8145000e000c05d80f307da46b42bc4007800610cc22e80ed0bca4d5408d83ed0176059495187d9238e0ff46d080071ac5051600d800308ba03b42f28145000610cc22e80ed0bca02ec05c951f01e634b469483ed06690516219811b017602e46908d2f01825484694834f02ce4ecc6924119800610cc22e80ed0bca4d5408d83ed02ca471caf0401b80360464819413f88ce051c09f8427028904661238118826b404481291c701bd046608c801b03190466040801b82a63d1c08c815b02a604d40a5815d235a420c0ae814b003622cc82c415d8172399a0a5c3ed02ba44c405c8d111a1a136c00d934f1cce1a9484180ef248a211417d85050b360bcc8f9411982a63d1c0ad8153026a02e4733908b217211546888d0d1f32052c8418119255505761f8905882b7054c049412788ce0fc4093415987e202e4722415790ba12820a9c24702a501be04c806f0269055605c8df682a704ac0a7c0b928b501be03795ba829710c422e809727e2493408d83a9087904d60a080190269051e22e935707da04fa0a2c3ed238d050605d8012827f1174af78415082e016c22890bd10a6488486081a504960f5a09ec13d0459006e1fe934f003610c4a90933d0a320e2a09ec0bb00ad04de05c8d26826b015c099c0bb017234c202bc01300ad00b611d802c826342f4631802c80ab0ab402a412b847600ba093d357084e2172090c4310735038e332845d0ebe038a08ec09702160fa208bc117240d046e04b851f06f90446001845d01da179407c8be90222499a08bc59b01e90456218845d0265044e04b8f9c821f4ea406240e39dd64874213885901c615d2080c5ed020104363f390ce8013116c004410b8a4e14a49bf924e8213455488940fd8476011a021c23b008503ee326898d0061034606895ac81f3034493440f5a1a2000a079d0cb000503c606883b881db198c00140eb82fa03d2005c457001503361d6812b0a120332072cd2323860cea070c1650135035e1238d9881ab08e402340d18866000a067d1610fda22d4030855d1275033632885d304b2016c558939d0fd21d2442b931d0add000600096348197000483c40c9800241d2062c0011ffd02f60008c668153000472a40a7800231aa052c0011ca502860008d2a812b00047974093800241ca048c0011b59023e0008fce81170004836408980024192043c00120c50216000901e8103000480e407f80023c0203ec0011e6501ee0008d5080ef00046d740718002419a034c0011f05019e0008eec80cb00047aa405d8002359202cc0011ef1015e0008daa808f00046bc404580023ef2021c0011f5d00fe0008fca805f00047e6402d80023f42015c001208900960008f22804300046ce4015800238fa007c0011b5100360008e50800b3b34000c00108de004a000c005048e0004a2d800480030014000800d04763ed2006d5c5001a001411d8fa6801b0914002c00f000a368c007800520b20034ae98014801b00548a1800c802b003c002846f0006416c00a846f000a0a340238657001e4d9443390bd22c202b427d8064802b11bc001800f000a00345748499002a008482a904f0af6045403f402188de000c0028015108e003441983ed15d212642d88437001e232cab180211c82319472191872452035a010c65710660fb4007847b047221a43ed8eff25563efa00ac46f0006003c002905b001a20cc1f68ae9001e0014ab184e91c8a195c224800f08f608e443488670fb642f48809161005a070474c400d800a00040078dfe801314941be400580420014004800d2aee0052006c00d04e900262378003001a0014465800923c616d40bf8025248e000469f8d9b1b2636546a6805d1ac1009602384fb008600046c382371ae900260029247001100360068021800a370a006c00d119611bc001802f000a00560008d96801b00144658dc3001211bc001803e801300040978d26800b00340158049159a00340158045004a232c1fc8edd0896001423196b1002a00247f28c63217a219c8419377211500160068025008a00ac76e83f9214a11bc133866b28b200840188005049e420c845909313ce142c06740059fd63f640028fe0808b491c006402b84ea0096056800d2ada00341fc932b09ae137c02b913126d6562401580452006232c2378025006201ec3188b091d2606ec07980d101fd0096004813d1cce422c84180590066111c012836e80b3399c84590831e8e111c9be4057808a00ac006956d08de19ac01880ed001204f423e8e670472) (ReplayFast.packedGroup 6 0x14c86787e70fb600e4a1180e080c7001c02990cf0fce1f6c1218259048e115c803969100c64a8c0ff4063847210c4003816302ca4b349f8924d0e6a12a40ff806307e2329c21891d502263fea037d5b12555018e01c8f5112ca1f9c3ed884b2a924a8a003c0570176001c097813d2d22015a02fc0271b89001e1238007047209640a0845700be01bc06a91a907fa36141218d7300c64a8c3f087d9116a42f4051805123a64d3c2db80ab1af901be02f8007047205046bb942f0076018e0b98165284635ea02fc2390282360201dd0bf1561001e01d83b7000e02ec064403b876e001c6e24027800e046c200804f223612ac88985ab0b6600ec217845d016e03cc013805f00aa1a5429e85230eca15d42b781cf09d6162484a405f800e046c02680bb080203cc22e842f0076013c88d805f297a12ac88985ab0b6602dc7d48239197a018c82f869503023d92031cf091fc242e47ae405f800e046c200803b017203cc7334055a1ca072ca57403b848e048200fd5c50205001e003801f08c604ec037803b003e02fc003809f00be0ff4079805500ea014c01980ff205a409c09180631ee501d602f801f07fa03cc05f80bb01ae00ee003813b003e118c01d806fa742136c02f83fd01b65ac4ad791650a0a105429184bf0b864b3c3418694807702fc00f800700be0ff4079806f00c603fc03a805300763e64091908a80eb027c1fe80f300aa420a037c09f000e017c00f83fd01e6015405d80bf00c603fc6df8db71ada08042f8406382764fbc23183fd016e5ac407782c10dd1017e001806e803f02fc02f801f01da018a02fc01f01da02fc02f905904823f0202fc01f00ea001c05f809918fe027c07680550176185c07f80832106370c02f8f988133027c07680550176091c041805b0076420c6878d0b2116370c4d2812302ee03a47cc408387e2370a03ac01f01da01be03780be80bf05b425d401f80be334c02f901100be040407c85e50006117405f800701e60fb48e387d900ea03c408a812f0066007a03ac0f9000611742f280bf0202017c07983ed238e1f6400392dd021601d401980f50106026c075814c81072c74003407580ea090c6c3405f81f2000c22e85e5013e017c16386930b960c9a02fc10501f21794001845d25ba02fc04c800701a2020c02f40d181f2000c07983ed08ba001c08280bf0202179496e810b01ea034482585a320a632e46d18ce91349042e09d8193274a12e467c95fb135623ec47f81290a3614040f1804b035903d608880f4820b03e405f80f307da000c22e85e5028d040607c80bb000503fe12380be81f302fc12394ba80ab04ec08a930f00a9038e04c81aa81b70ff49a78011003a04ec26d850513f645cc0e38a24817f042c08d80070276036c0768665017e0ff426d8a7d22ca4d3c28289bf097e26a447f91f2817f046c06d80ed017203fc08d8007021602ec05c845d1a6238dc09d8543017e529c24c92f5011a0eac01b8e4508a20fc48c583bd1092214442987d7150259e4264820508a2214c1e890bd050e4304910807325b24b241188379020a0b9c09640db800e012c085811b017604ec23a80db07fa136c53e916501e64d3c3528505097e26a414794ef05fa413206dc10b023611d400380bb0172117406d808301f2038c01b8e3681c702e405d80f91c8a03cc1f684330bca045405c845d027604fc08080e30fa24b6410e80c30c1645dc53c932081f3349411b8d228107012c0c882a30a5e561c07c8a210105036e003811b021602e471b80b901b6399c08e8e2a822b064c25c910a81b702ec05c94a7093234c4722803707e2036c1de410b800e048408d80b902ba03b4219951f00ea1a22075c0ed0bca4b7408580ea80eb14bc58e811080ab012c22e813b03264e9425c8431022a33e4a5582a92496458c1e7873f0052199402a807503b104860a7811a823b08fc70e40eba5ba03aca1c8adf2d8d00fe11d803e8237000c0ad4119802606aa08bc4b9033d040e12280c481bf166c10e813881b704fc424401b87564572003c0071e3a006c001811701be10cc07695ef07da547c003845d0bca04d406f801b000610cc07681172a3e57bc1f6809901b61794a02805f0242026422e80e30206087414a87c281bf006c00180b901bd045e003801b000610cc07680b901e6547c1f680df02323c7406d80070036000c219845d01da179485c8117023604d208cc0072055045e0038f7081bf001c71b40db8036036c2a98007000610cc22e80ed0bca57bca8f83ed080a36446a691c70fb202e469392ab0486086c6c940db800e006c00180db0176353206dc0070036000c219845d01da179406d80bb01e6547c1f68d91022e471c06f8d92822f046ca9081331ac205946c8854f1b29036e003801b000602ec09b40078036001c06d811d000610cc22e80ed0bca57bca8f83ed0232045c42e8f24823b006c06d8007023a03c40b292a30bca000c22e80ed0fb2217421995ef2a3e0fb48d688710932412c001843301da57bc1f6951f280a580c2c78fc7047a402a08ec01b01b6001c001843301da57bca8f83ed0172054400180ed017210cca8f85e502423914001843301da57bc1f68037024e038c3e8850f1cd5036e0a280db000e006c0798f41029600dc02985e501da000c22e92dd19223ce40918ef301ea0474acf414b81da))) (q (ReplayFast.packedGroup 6 0xe422b85d3001238dc730801b0fde02bc051400b8016001e00380118006399a005c003004e39a400480031a62007c009800108021164b58850b0ba610bc0018651013a007411d800b0b6e1d243a688af07c6474c681801100da02dc1fb83c909d6166c2fd87090162388a00fc0032942000c97a80130a1602344e1810c800f009c001800700123982003c01f028200ec00380030bbe39ac698874d0caa0072010c74d0039007e0009691000638dc0a0850b0076000400191a9003e0394694401f8756115c001808d22c21f9c630882c8027000c730400780063872000c1190052007c0099585000e115c046808f012200042ef916101161fbc00d95c50109007e00995c50002008400f80428043142c01f401f800e018407e40198142486c00a40098002007c08c4001803e009c06480010042002400f80270065000601091610fda22d43f3884b04b2115c00480370032542c26d8461003e0eac046849f23460fb48b2934f0b6e0274012882d0bbe023c00880d3100201e444184fb018a00042a080650b0e0cbc8874025881a1424aaf862a8043007c02b40198282007c0048027003201dc010805b004a01ec08680770056017455e80fd012100ae4008079110600f424f8511018205a489791c301b1009600f8141004e002400c802100b601dc63f805d0a2204348e1804680330eac00c802b08ae45843f3802d07e2009463f80590836177c022402d805645843f3884b006e5a241df821d0b3600b48dd85da805b45843f3802d004a01fc0338511238500b601b9689043a45843f3884b077e166c3f487d500a601cc08f83bd0932063c8d8402b80fa16d401680ca80330064015845107e2468c09888488033115c12c91610fce1fb442588b523460fc41d5804106f6174c3289139048a106c3a480c500b2065400c91e0808356140628237008900ce1d580c908ae45843f3809518fe16d403480930ba6106a00fc0b9007200240198037004e154c001801f0fce1fa442587d510ae01047228159263649f4b4483bd2346041c11088768083009c019801f0fce00e4001845700120eaca858e0b18c2106a01dc0031cd100e600180271cd100d60018e44806702ec011c0031a61007e001863a8013005c00f8009080202e40118055085e013422d852d006a00cc0df81cb039e071c01d80410ada00e4027911a8073009c001809f09d6099c0a180b7085e0134013852d2d2200e434586690f721cb41d48a03127101060138003013e14142b787a704ce26fc1e58295056206e449c403b8956135427f4035816e1004291806e8067100402a845b004e15d4b488023016e1004334875b00dd002620081b50011007e00b8003001a007c08c8093009213ec014c0c5046e00ba00ec05304b24e7200cc1b52c65005e00b80031c6d005e05c80808007050400c8083006a000c0198029009a00748b087e70fb600ecac78239002d00ee00e80350052013402f8141003210cc52c9024803b000c04191610fce1f6c951816300be050400c8029009655f44258243047200cc7d394f528e60ccc1f695152b1e039c7ad40038282000c6ab805f0282006401a80830c2e00ec1fe84db23524d3c8b295af0276007400884bf0a0a23fc52880f7158a071c2bb403b8076010401a403b80c6050400c8c7f0282368c0a080831b6a080401d4063806a01340a08d96806b017c01a81410032145c0438003012a050406a80330106050400c916104721f9c3ed958f18fe019202fc24700063d1c02f814100323ea408b809280bf091c841805f02820064041813d0066091c8b087e70fb6563c63f8f9880bf000c12381248083050408a8018806b000c04a40198052006411c8a6504863e9a00cc019194100a611c80031e0d0066014806b006a00640718029008200ccae8800300be44a40ff405f84863fc40268f1280834c543f387db048e1fb445a884b0066574402983ab254648b40b1816b0ba2177c8038fa50866000c02080b70cce28cc05585b700be184c39a81491df6329c83788fa80bf166c30192bd07810106219860f0b360f04903849907da45142424029803200d4ad880190066563c001805f008200d400c80332b1e017c8b087e71096038c014804d204900a609d8019294e150c24c802904ae037202fc0e300060664aa782471e8e1cec65d95812a0612a428e9419192a4dfa01ac027006a42140138099048608e47d5824729ea3faa01ac0270132009c06480bf004e3e6c02f83fd08b2025c063804b136204ec0be93ef25b602dc150803480bf009c82d805f00a6018c05f852d0136009c68980d107e2035c65189a50276058c7b484a501be523a06bc3f11a2608e465f89a514ca05dc7d540d19eea29941218ff4817f017c013803300a6048c846409b804e026402680c88133000c7a44039880201ba011c42f080257ba001c023004e0324001802304b600ba001c2470006008c0494007804e0322001c02300060324011800708ae3d443f387db255600e404380990102026c98981652846031204cd2ab2286021a031c0272119008e0318082801310bc05b802300aa116c04b92b90a4a002426a84dd23b61bf403740838472009c7f3406f809e0424255911a80c7001c037806280eb02dcaa89165267a01d40df88bd29dd01d6aa8933d09b6072c4f54063848e0ccca5d8063000e) (q (ReplayFast.packedGroup 4 0x160178005015a08e4006400781720012000c0011d3d001600080048007377c000c00f0016009c001800f0002001c734400180261464000845b15a2009c1fe80752a41001e0078035001e050400380130002116c0088017019a0fc401140018282004c0038011002e003c0008027000602a405380bd001202842e9865104b24e74867803700c202743a486ef0fce1fa499e884b0faa215c00a83f124fa2a042dc83bd077e041c243859f10f1004e007800100250046007800322520032007c0b90256001a000c011017200442a98007004e17bc00d866d006205040008019021d000600385ef0aa6009c07d800100e2003c2e980208037154c3ba8007004e17bc05a4019848a001a008c003001a004401c800304b211540a092f501461fa442b800b1c8a001c0018d31225238dc0678a808023009c0018e69000e050400180110b6e0274698401184b2001c2e980270bde002ca908669016e19341fe84592d62474c1f18d0300a201b49ce8b090e92404c46a400b8002000c72d40098006014c02d8018800f001c0018009014a0004185808880130464ae98001010d001e05c80110002000c72d8003018600246398c77000e54dca0c85e70bd2249c9a040098e76001e00186888003001c05c8000800f000405d8003011a002c003802300a6) (ReplayFast.packedGroup 0 0x50166001c00182390001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38672 : (runProg 6 (evenMask 217) (s38672,get4 s38672 0) p38672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h52 h72 h80 h82 h85 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u86 := (R u22 Z1095 22)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R (R Z7719 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z4432,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1855 108),Z5723,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2784,Z6922,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z184 72),Z3724,Z7836,(R u72 Z184 72)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4570,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u72 Z2044 72),Z6148,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2933 121),Z7052,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z511,Z4068,Z511,Z511⟩,⟨Z1446,Z4702,Z1446,Z1446⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6660 u52 52) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 Z3144 121),(R Z7219 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4228 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2449,(R Z6815 u85 85),Z2449,Z2449⟩,⟨Z3270,Z7372,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,Z7747,(R u65 Z27 65)⟩,⟨(R u24 Z1006 24),Z4466,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1897 101),Z5784,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R Z6969 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R Z322 u8 8),Z3784,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u82 Z1347 82),Z4606,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2137,Z6282,Z2137,Z2137⟩,⟨(R u57 Z2951 57),(R Z7104 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z579,Z4104,Z579,Z579⟩,⟨Z1500,Z4975,Z1500,Z1500⟩,⟨(R u101 Z2313 101),Z6715,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3188,Z7256,Z3188,Z3188⟩⟩,⟨⟨Z717,Z4270,Z717,Z717⟩,⟨(R u80 Z1644 80),Z5381,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2563 u18 18) u52 52),Z6851,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,⟨Z3291,(R Z7578 u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3616,(R (R Z7772 u52 52) u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u22 Z1105 22),Z4502,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1957,(R Z5851 u112 112),Z1957,Z1957⟩,⟨Z2853,Z7003,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z411 1),Z3839,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1381 91),Z4638,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2160,Z6494,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7139,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4146,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1516,Z5104,Z1516,Z1516⟩,⟨(R Z2354 u38 38),Z6742,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3207,(R (R Z7283 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z765,Z4308,Z765,Z765⟩,⟨(R Z1737 u38 38),(R Z5570 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2619 u52 52),Z6877,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3317,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,Z7795,(R u65 Z117 65)⟩,⟨Z1194,Z4534,Z1194,Z1194⟩,⟨(R u101 Z1995 101),(R Z6052 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2887,(R (R Z7027 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨(R u27 Z1399 27),(R Z4668 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2207,Z6572,Z2207,Z2207⟩,⟨(R u108 Z3097 108),(R (R Z7169 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z670,Z4186,Z670,Z670⟩,⟨Z1549,Z5144,Z1549,Z1549⟩,⟨Z2401,Z6769,Z2401,Z2401⟩,⟨Z3246,Z7343,Z3246,Z3246⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4398,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1811,(R Z5636 u112 112),Z1811,Z1811⟩,⟨(R u37 Z2720 37),Z6898,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3378,(R Z7624 u85 85),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3463,(R (R Z7728 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),(R Z4442 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1878 37),(R Z5736 u112 112),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2796,Z6927,Z2796,Z2796⟩⟩,⟨⟨Z194,Z3750,Z7841,Z194⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4578,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2070 57),Z6162,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2938 121),Z7059,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4076,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1467,Z4710,Z1467,Z1467⟩,⟨Z2276,Z6684,Z2276,Z2276⟩,⟨Z3158,(R Z7224 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z704,Z4236,Z704,Z704⟩,⟨(R u91 Z1591 91),Z5237,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2488,Z6830,Z2488,Z2488⟩,⟨Z3274,Z7383,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7758,(R u65 Z31 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4474,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1902 101),(R Z5799 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2831,Z6986,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z334 72),Z3791,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u82 Z1353 82),Z4614,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2144 108),(R Z6409 u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2955 57),Z7119,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4112,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z5020,Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z6722,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3195,Z7264,Z3195,Z3195⟩⟩,⟨⟨Z742,Z4278,Z742,Z742⟩,⟨Z1659,(R Z5401 u112 112),Z1659,Z1659⟩,⟨(R u82 Z2574 82),Z6857,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3297,(R Z7585 u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7782,(R u65 Z68 65)⟩,⟨(R u22 Z1115 22),Z4510,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u37 Z1961 37),Z5871,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2857,Z7007,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1385 91),Z4646,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2170,Z6536,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7144,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4156,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u22 Z1520 22),Z5113,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2377 u112 112),(R Z6751 u85 85),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3211,(R (R Z7288 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z806 80),Z4372,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1761,Z5594,Z1761,Z1761⟩,⟨(R Z2642 u116 116),Z6881,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3331,(R Z7606 u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,Z7807,(R u65 Z127 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4542,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1999 101),Z6070,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7032 u52 52) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨(R u27 Z1403 27),Z4678,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2251 108),(R (R Z6587 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3110 57),Z7177,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z678,Z4200,Z678,Z678⟩,⟨Z1553,Z5155,Z1553,Z1553⟩,⟨Z2407,Z6774,Z2407,Z2407⟩,⟨Z3257,Z7351,Z3257,Z3257⟩⟩,⟨⟨(R u82 Z918 82),Z4408,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1815,Z5651,Z1815,Z1815⟩,⟨(R u101 Z2734 101),(R Z6904 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3385,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3486,(R (R Z7737 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z4450,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),Z5749,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2803 u86 86),(R Z6960 u85 85),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3758,Z7846,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4586,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2102 121),(R (R Z6218 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),Z7066,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4084,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1477,Z4718,Z1477,Z1477⟩,⟨(R u37 Z2285 37),(R (R Z6692 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3178,Z7239,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z709 80),Z4246,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1598 91),(R Z5261 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2503 57),Z6839,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3278,Z7387,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z7762,Z35⟩,⟨Z1055,Z4484,Z1055,Z1055⟩,⟨(R u101 Z1933 101),Z5816,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2839,Z6993,Z2839,Z2839⟩⟩,⟨⟨(R u72 Z386 72),Z3820,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1368 27),(R Z4622 u112 112),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2150,(R Z6419 u85 85),Z2150,Z2150⟩,⟨(R u121 Z2975 121),Z7128,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,⟨(R u22 Z1508 22),(R Z5066 u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2336,(R (R Z6727 u52 52) u116 116),Z2336,Z2336⟩,⟨Z3199,Z7269,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z752 80),Z4290,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5417,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u82 Z2586 82),Z6862,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3305,(R Z7591 u85 85),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7786,Z88⟩,⟨(R u24 Z1152 24),Z4518,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u37 Z1971 37),Z5993,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u24 Z2863 24),(R (R Z7012 u52 52) u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨(R u91 Z1390 91),(R Z4654 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2194 u44 44),(R (R Z6553 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3052,Z7160,Z3052,Z3052⟩⟩,⟨⟨Z640,Z4166,Z640,Z640⟩,⟨Z1533,Z5124,Z1533,Z1533⟩,⟨(R Z2381 u112 112),Z6756,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3232,(R Z7321 u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4382,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1786,Z5606,Z1786,Z1786⟩,⟨Z2700,(R Z6888 u85 85),Z2700,Z2700⟩,⟨Z3351,(R Z7610 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3696,Z7811,Z161⟩,⟨(R u24 (R u22 Z1203 22) 24),Z4550,(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z2016,(R (R Z6085 u52 52) u116 116),Z2016,Z2016⟩,⟨(R (R Z2911 u88 88) u116 116),Z7042,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z499,(R Z3946 u112 112),Z499,Z499⟩,⟨(R u91 Z1423 91),Z4686,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2258 108),Z6606,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),Z7183,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z688,Z4210,Z688,Z688⟩,⟨(R u27 Z1560 27),(R Z5172 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2430 u112 112),Z6778,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3262,(R (R Z7358 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u82 Z929 82),Z4416,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1822,(R Z5689 u112 112),Z1822,Z1822⟩,⟨Z2755,Z6909,Z2755,Z2755⟩,⟨Z3413,Z7691,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7742,(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z4458,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),(R Z5770 u112 112),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2807,(R Z6965 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z247,Z3775,Z7852,Z247⟩,⟨Z1330,(R Z4596 u112 112),Z1330,Z1330⟩,⟨Z2117,Z6262,Z2117,Z2117⟩,⟨(R u57 Z2947 57),(R Z7098 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4096 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1495 u85 85),Z4726,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z6699 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3182,Z7249,Z3182,Z3182⟩⟩,⟨⟨(R u80 Z713 80),Z4258,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u24 Z1624 24),(R Z5356 u112 112),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2537,Z6845,Z2537,Z2537⟩,⟨Z3282,(R (R Z7392 u52 52) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z7766,(R u1 Z40 1)⟩,⟨(R u24 (R u22 Z1098 22) 24),Z4492,(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u101 Z1938 101),(R Z5847 u112 112),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2847,Z6998,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3830,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1377 27),Z4630,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2156 108),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2979 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4134,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1512,Z5078,Z1512,Z1512⟩,⟨Z2348,Z6732,Z2348,Z2348⟩,⟨Z3203,(R (R Z7279 u52 52) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z757 80),Z4300,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1726,(R Z5544 u112 112),Z1726,Z1726⟩,⟨Z2606,Z6872,Z2606,Z2606⟩,⟨(R Z3313 u112 112),(R Z7595 u85 85),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R (R Z7791 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R u24 Z1158 24),(R Z4526 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z1985 101),Z6028,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u24 Z2874 24),Z7022,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨(R u27 Z1395 27),(R Z4660 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2200 108),Z6562,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7164,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z665,Z4176,Z665,Z665⟩,⟨Z1542,Z5135,Z1542,Z1542⟩,⟨Z2389,Z6761,Z2389,Z2389⟩,⟨Z3239,(R Z7327 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4390,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1796,Z5616,Z1796,Z1796⟩,⟨(R u37 Z2710 37),Z6893,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3372,(R Z7620 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3718,Z7815,(R Z167 u8 8)⟩,⟨(R u24 Z1210 24),(R Z4562 u112 112),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6096,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2926 57),Z7048,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z507,Z4056,Z507,Z507⟩,⟨(R u91 Z1427 91),Z4694,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2265 108),Z6618,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),Z7187,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4218,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1570 27),(R Z5177 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,(R Z6810 u85 85),Z2434,Z2434⟩,⟨Z3266,Z7362,Z3266,Z3266⟩⟩,⟨⟨(R u82 Z933 82),Z4424,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u108 Z1846 108),Z5714,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u22 Z2771 22),Z6915,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3434,Z7699,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z7721,(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z4434,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1859 108),Z5724,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2790,Z6923,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z185 72),Z3743,(R (R Z7837 u52 52) u116 116),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4572,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u72 Z2056 72),(R (R Z6154 u52 52) u116 116),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2934 121),(R Z7055 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1447,Z4704,Z1447,Z1447⟩,⟨(R u108 Z2273 108),(R (R Z6674 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3149 121),(R Z7221 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4230,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6816 u85 85),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3271,(R (R Z7373 u52 52) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,Z7754,(R u65 Z28 65)⟩,⟨(R (R Z1013 u18 18) u52 52),Z4468,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u101 Z1898 101),Z5787,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2827,(R Z6970 u85 85),Z2827,Z2827⟩⟩,⟨⟨(R Z323 u8 8),Z3786,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u82 Z1350 82),Z4608,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2138 u44 44),Z6287,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2952 57),(R Z7105 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4106,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1501,Z4988,Z1501,Z1501⟩,⟨(R u101 Z2316 101),(R Z6718 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3192,Z7257,Z3192,Z3192⟩⟩,⟨⟨Z722,Z4272,Z722,Z722⟩,⟨(R u80 Z1648 80),(R Z5390 u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2565 u18 18) u52 52),(R (R Z6852 u52 52) u116 116),(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3292,(R Z7579 u85 85),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7773,(R u65 Z65 65)⟩,⟨(R u24 (R u22 Z1109 22) 24),Z4504,(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1958,(R Z5852 u112 112),Z1958,Z1958⟩,⟨Z2854,Z7004,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z417 1),Z3840,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1382 91),Z4640,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2161,Z6496,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7141 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4148,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u22 Z1517 22),Z5105,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2361,(R (R Z6744 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3208,Z7284,Z3208,Z3208⟩⟩,⟨⟨Z770,Z4310,Z770,Z770⟩,⟨Z1755,(R Z5571 u112 112),Z1755,Z1755⟩,⟨Z2632,(R (R Z6878 u52 52) u116 116),Z2632,Z2632⟩,⟨Z3319,(R Z7602 u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R (R Z7804 u52 52) u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4536,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z6058,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2888,Z7029,Z2888,Z2888⟩⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,⟨(R u27 Z1400 27),(R Z4670 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨(R Z3100 u116 116),Z7171,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨(R Z1550 u86 86),Z5146,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2403,Z6770,Z2403,Z2403⟩,⟨Z3247,Z7344,Z3247,Z3247⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4402,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1812,(R Z5637 u112 112),Z1812,Z1812⟩,⟨Z2722,Z6899,Z2722,Z2722⟩,⟨Z3380,(R Z7625 u85 85),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,(R (R Z7729 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),(R Z4444 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z5737 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2800,(R (R Z6928 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3754,(R (R Z7843 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4580,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),Z6167,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z7062,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4078,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1469,Z4712,Z1469,Z1469⟩,⟨(R u37 Z2278 37),(R (R Z6689 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,(R Z7225 u85 85),Z3172,Z3172⟩⟩,⟨⟨Z706,Z4240,Z706,Z706⟩,⟨(R u91 Z1592 91),Z5243,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z6833,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3275,(R (R Z7384 u52 52) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7759 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u22 Z1044 22),Z4476,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u101 Z1903 101),Z5812,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2832,(R (R Z6988 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z352,Z3792,Z352,Z352⟩,⟨Z1356,Z4616,Z1356,Z1356⟩,⟨(R u108 Z2145 108),(R Z6411 u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2956 57),Z7122,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4114,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u22 Z1505 22),(R Z5038 u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2325,Z6723,Z2325,Z2325⟩,⟨Z3196,Z7266,Z3196,Z3196⟩⟩,⟨⟨(R Z747 u16 16),Z4282,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5402 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2577 82),(R (R Z6859 u52 52) u116 116),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3299,(R Z7586 u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3633,(R (R Z7783 u52 52) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1148,Z4512,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z5954,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2858,Z7008,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),Z4648,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2181,Z6538,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7146,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨Z1527,Z5115,Z1527,Z1527⟩,⟨(R Z2378 u112 112),Z6753,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3214,(R (R Z7289 u52 52) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4374,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1763,Z5596,Z1763,Z1763⟩,⟨(R Z2644 u116 116),Z6882,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3337,(R Z7607 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R (R Z7808 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z4544,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2000 101),Z6071,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7033 u52 52) u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z495,Z3886,Z495,Z495⟩,⟨(R u27 Z1404 27),Z4680,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2252 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3111 57),Z7178,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z679,Z4202,Z679,Z679⟩,⟨(R u27 Z1554 27),Z5156,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2420,(R (R Z6775 u52 52) u116 116),Z2420,Z2420⟩,⟨Z3258,Z7354,Z3258,Z3258⟩⟩,⟨⟨(R u82 Z923 82),Z4410,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1817,Z5659,Z1817,Z1817⟩,⟨(R u101 Z2738 101),Z6906,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3386,(R Z7630 u85 85),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,Z7738,(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z4452,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z5750,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2804 u86 86),(R Z6961 u85 85),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3762,(R (R Z7849 u52 52) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1307,Z4588,Z1307,Z1307⟩,⟨(R u121 Z2106 121),(R (R Z6219 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7067,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4088,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,Z4720,Z1483,Z1483⟩,⟨(R u37 Z2290 37),(R (R Z6693 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3179,Z7242,Z3179,Z3179⟩⟩,⟨⟨(R u80 Z710 80),Z4248,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1603,Z5276,Z1603,Z1603⟩,⟨(R u121 Z2516 121),Z6842,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3279,Z7389,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R Z7763 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z1060,(R Z4486 u112 112),Z1060,Z1060⟩,⟨(R u101 Z1934 101),(R Z5819 u112 112),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2840,Z6995,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3823,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1371 27),(R Z4624 u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2152,(R Z6420 u85 85),Z2152,Z2152⟩,⟨(R u121 Z2976 121),Z7129,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4124,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u22 Z1509 22),Z5072,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2341,Z6729,Z2341,Z2341⟩,⟨Z3200,Z7270,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z753 80),Z4294,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5514 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u82 Z2587 82),Z6869,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3308,(R Z7592 u85 85),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R (R Z7787 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R u24 Z1154 24),Z4520,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1972 37),Z5996,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2867,Z7013,Z2867,Z2867⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨(R u91 Z1391 91),(R Z4656 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2195 u44 44),(R (R Z6554 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7161,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z643,Z4168,Z643,Z643⟩,⟨Z1536,Z5125,Z1536,Z1536⟩,⟨Z2382,Z6758,Z2382,Z2382⟩,⟨Z3233,(R Z7322 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u80 Z815 80),Z4384,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1787,Z5608,Z1787,Z1787⟩,⟨(R u37 Z2703 37),Z6890,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3352,(R Z7611 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3708,(R (R Z7812 u52 52) u116 116),(R Z163 u8 8)⟩,⟨(R u24 (R u22 Z1205 22) 24),Z4552,(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z2019,(R (R Z6086 u52 52) u116 116),Z2019,Z2019⟩,⟨(R u57 Z2915 57),Z7043,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z501,Z3951,Z501,Z501⟩,⟨(R u91 Z1424 91),Z4688,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2259 108),Z6610,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3123 57),(R (R Z7184 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z689,Z4212,Z689,Z689⟩,⟨(R u27 Z1564 27),(R Z5174 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2431 u112 112),(R Z6807 u85 85),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3263,Z7359,Z3263,Z3263⟩⟩,⟨⟨(R (R u82 Z930 82) u86 86),Z4418,(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z1825,Z5708,Z1825,Z1825⟩,⟨Z2764,Z6911,Z2764,Z2764⟩,⟨Z3417,(R (R Z7693 u52 52) u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,Z7743,(R u65 Z24 65)⟩,⟨Z985,Z4460,Z985,Z985⟩,⟨(R u101 Z1894 101),(R Z5771 u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2811,(R Z6966 u85 85),Z2811,Z2811⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3776,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1331 u18 18),Z4598,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2122,Z6276,Z2122,Z2122⟩,⟨(R u57 Z2948 57),(R Z7099 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4098,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1496,Z4728,Z1496,Z1496⟩,⟨(R u101 Z2307 101),(R (R Z6700 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3184,Z7251,Z3184,Z3184⟩⟩,⟨⟨Z714,Z4260,Z714,Z714⟩,⟨(R Z1629 u16 16),(R Z5366 u112 112),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2541,Z6846,Z2541,Z2541⟩,⟨Z3283,(R (R Z7393 u52 52) u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7767,(R u1 Z42 1)⟩,⟨(R u24 (R u22 Z1099 22) 24),Z4494,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u101 Z1939 101),(R Z5848 u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2849,Z6999,Z2849,Z2849⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3833,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1378 91),Z4632,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),Z7135,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4138,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1513,(R Z5081 u112 112),Z1513,Z1513⟩,⟨(R Z2350 u38 38),(R Z6735 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3204,Z7280,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z758 80),Z4302,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1733 u38 38),Z5550,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2613,Z6873,Z2613,Z2613⟩,⟨(R Z3314 u112 112),(R Z7596 u85 85),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R (R Z7792 u52 52) u116 116),(R u1 Z101 1)⟩,⟨Z1164,(R Z4528 u112 112),Z1164,Z1164⟩,⟨(R u101 Z1986 101),Z6030,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u24 Z2875 24),(R (R Z7023 u52 52) u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u27 Z1396 27),(R Z4662 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2201 108),Z6566,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7166,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z666,Z4178,Z666,Z666⟩,⟨Z1545,Z5136,Z1545,Z1545⟩,⟨Z2392,Z6762,Z2392,Z2392⟩,⟨Z3240,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3240,Z3240⟩⟩,⟨⟨Z830,Z4392,Z830,Z830⟩,⟨Z1799,Z5621,Z1799,Z1799⟩,⟨(R u37 Z2712 37),Z6895,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3373,(R Z7621 u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3719,Z7816,(R u72 Z172 72)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z4564 u112 112),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6120 u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2929 57),(R (R Z7049 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z508,Z4058,Z508,Z508⟩,⟨(R u91 Z1428 91),Z4696,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2269 108),Z6622,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3138 121),(R Z7216 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4220,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1571 27),Z5187,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,(R Z6812 u85 85),Z2437,Z2437⟩,⟨Z3267,(R (R Z7366 u52 52) u116 116),Z3267,Z3267⟩⟩,⟨⟨(R (R u82 Z934 82) u86 86),Z4426,(R (R u82 Z934 82) u86 86),(R (R u82 Z934 82) u86 86)⟩,⟨Z1848,Z5716,Z1848,Z1848⟩,⟨(R Z2774 u38 38),Z6916,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3437,(R (R Z7701 u52 52) u116 116),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R (R Z7723 u52 52) u116 116),(R u1 Z8 1)⟩,⟨(R u27 Z951 27),Z4436,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u108 Z1862 108),(R Z5734 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2791,Z6924,Z2791,Z2791⟩⟩,⟨⟨(R u72 Z186 72),Z3746,(R (R Z7838 u52 52) u116 116),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4574,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2058 u112 112),(R (R Z6156 u52 52) u116 116),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2935 121),Z7057,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4072,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1455,Z4706,Z1455,Z1455⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6675 u52 52) u116 116),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z3150 121),(R Z7222 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z702,Z4232,Z702,Z702⟩,⟨(R u91 Z1586 91),Z5192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6817 u85 85),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3272,Z7375,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R (R Z7755 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u82 Z1018 82),Z4470,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1899 101),Z5788,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2829,Z6982,Z2829,Z2829⟩⟩,⟨⟨(R Z324 u8 8),Z3787,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u82 Z1351 82),Z4610,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2140 u44 44),(R Z6406 u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2953 57),(R Z7106 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4108,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u22 Z1502 22),Z5002,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u101 Z2317 101),Z6720,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3193,(R (R Z7261 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z724,Z4274,Z724,Z724⟩,⟨(R u80 Z1651 80),(R Z5399 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2567 u18 18) u52 52),Z6853,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,⟨Z3294,(R Z7582 u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7774,(R u65 Z66 65)⟩,⟨(R u24 (R u22 Z1110 22) 24),Z4506,(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u37 Z1959 37),Z5869,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2855,(R (R Z7005 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1383 91),Z4642,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2163,Z6516,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7142,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4150,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u22 Z1518 22),(R Z5108 u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2374,Z6747,Z2374,Z2374⟩,⟨Z3209,Z7286,Z3209,Z3209⟩⟩,⟨⟨Z776,Z4312,Z776,Z776⟩,⟨Z1759,Z5583,Z1759,Z1759⟩,⟨Z2639,(R (R Z6879 u52 52) u116 116),Z2639,Z2639⟩,⟨Z3321,(R Z7603 u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,Z7805,(R u65 Z125 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4538,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z6068,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2893,Z7030,Z2893,Z2893⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨(R u27 Z1401 27),(R Z4672 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2211,Z6584,Z2211,Z2211⟩,⟨Z3105,Z7172,Z3105,Z3105⟩⟩,⟨⟨Z676,Z4190,Z676,Z676⟩,⟨(R Z1551 u86 86),Z5153,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2404,Z6771,Z2404,Z2404⟩,⟨Z3251,Z7348,Z3251,Z3251⟩⟩,⟨⟨(R u82 Z911 82),Z4404,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1813,Z5648,Z1813,Z1813⟩,⟨(R u101 Z2729 101),Z6900,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3382,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3479,Z7733,(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z4446,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),Z5747,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2801 u86 86),Z6930,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3756,(R (R Z7844 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4582,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2096 121),(R Z6182 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1470,Z4714,Z1470,Z1470⟩,⟨(R u37 Z2281 37),(R (R Z6690 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3173,(R Z7226 u85 85),Z3173,Z3173⟩⟩,⟨⟨Z707,Z4242,Z707,Z707⟩,⟨(R u91 Z1596 91),Z5248,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2493 57),(R (R Z6835 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3276,Z7385,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,Z7760,(R u65 Z33 65)⟩,⟨(R u22 Z1047 22),Z4480,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u101 Z1904 101),Z5813,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2834,Z6990,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3805,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1364 27),Z4618,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2147 108),(R Z6416 u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2973 121),(R (R Z7124 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4116,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1506,Z5053,Z1506,Z1506⟩,⟨Z2329,Z6725,Z2329,Z2329⟩,⟨Z3197,Z7267,Z3197,Z3197⟩⟩,⟨⟨(R Z749 u16 16),(R Z4286 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5414,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,Z6860,Z2584,Z2584⟩,⟨Z3301,(R Z7588 u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7784,(R u65 Z70 65)⟩,⟨(R u24 Z1149 24),Z4514,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u37 Z1969 37),(R Z5978 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2859,Z7010,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),(R Z4650 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2188,Z6550,Z2188,Z2188⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7148 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,(R Z4162 u112 112),Z621,Z621⟩,⟨Z1530,Z5116,Z1530,Z1530⟩,⟨(R Z2379 u112 112),Z6754,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3219,Z7290,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z809 80),Z4378,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1765,(R Z5601 u112 112),Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z6884,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3339,(R (R (R Z7608 u52 52) u85 85) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,Z7809,(R u65 Z130 65)⟩,⟨(R Z1200 u85 85),Z4546,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2009,Z6072,Z2009,Z2009⟩,⟨(R Z2909 u88 88),Z7037,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z497,Z3891,Z497,Z497⟩,⟨(R u91 Z1421 91),Z4682,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2253 108),Z6596,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3112 57),Z7180,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z680,Z4204,Z680,Z680⟩,⟨(R u27 Z1558 27),(R Z5165 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z6776,Z2427,Z2427⟩,⟨Z3259,Z7356,Z3259,Z3259⟩⟩,⟨⟨(R u82 Z924 82),Z4412,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R u101 Z2740 101),Z6907,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3388,(R Z7631 u85 85),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7739,(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z4454,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),Z5751,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2805 u86 86),(R Z6962 u85 85),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3763,(R (R Z7850 u52 52) u116 116),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1328 u18 18),Z4592,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u121 Z2109 121),(R (R Z6220 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2945 121),(R Z7096 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4092,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1489,Z4722,Z1489,Z1489⟩,⟨(R u37 Z2291 37),(R (R Z6696 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3180,(R (R Z7244 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z711 80),Z4250,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1606,(R Z5294 u112 112),Z1606,Z1606⟩,⟨(R u121 Z2525 121),Z6843,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3280,Z7390,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R Z7764 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z1068,(R Z4488 u112 112),Z1068,Z1068⟩,⟨(R u101 Z1936 101),(R Z5839 u112 112),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2841,Z6996,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3824,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1372 27),Z4626,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2154 108),(R Z6426 u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),Z7131,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4126,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1510,Z5076,Z1510,Z1510⟩,⟨Z2342,Z6730,Z2342,Z2342⟩,⟨Z3201,Z7271,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z754 80),Z4296,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5535 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2588 u116 116),(R (R Z6870 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨(R Z3311 u112 112),(R (R (R Z7593 u52 52) u85 85) u116 116),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7789,(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),Z4522,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z1973 37),(R (R Z6016 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u24 Z2868 24),Z7014,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,⟨(R u91 Z1393 91),(R Z4658 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2197 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3074 u52 52),Z7162,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z647,Z4172,Z647,Z647⟩,⟨Z1538,Z5127,Z1538,Z1538⟩,⟨Z2387,Z6759,Z2387,Z2387⟩,⟨Z3234,(R Z7324 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4386,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1788,(R Z5610 u112 112),Z1788,Z1788⟩,⟨(R u37 Z2706 37),Z6891,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3353,(R Z7618 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R (R Z7813 u52 52) u116 116),(R Z164 u8 8)⟩,⟨(R u24 Z1206 24),Z4556,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2028,(R (R Z6087 u52 52) u116 116),Z2028,Z2028⟩,⟨(R u57 Z2917 57),Z7044,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z504,Z4050,Z504,Z504⟩,⟨(R u91 Z1425 91),Z4690,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2263 108),(R (R Z6614 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),Z7185,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z690,Z4214,Z690,Z690⟩,⟨(R u27 Z1565 27),(R Z5175 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2432 u112 112),(R Z6808 u85 85),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3264,Z7360,Z3264,Z3264⟩⟩,⟨⟨(R (R u82 Z931 82) u86 86),Z4420,(R (R u82 Z931 82) u86 86),(R (R u82 Z931 82) u86 86)⟩,⟨Z1831,(R Z5710 u112 112),Z1831,Z1831⟩,⟨(R u22 Z2766 22),Z6912,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3432,Z7695,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7744 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z989,Z4462,Z989,Z989⟩,⟨(R u101 Z1895 101),(R Z5772 u112 112),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2813,(R (R (R Z6967 u52 52) u85 85) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R Z298 u86 86),Z3780,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u82 Z1344 82),Z4600,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2134,(R (R Z6278 u52 52) u116 116),Z2134,Z2134⟩,⟨(R u57 Z2949 57),(R Z7101 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,Z4100,Z560,Z560⟩,⟨(R Z1498 u85 85),Z4730,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2310 101),Z6708,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3186,(R (R Z7253 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z715,Z4262,Z715,Z715⟩,⟨(R u80 Z1635 80),Z5370,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2547,Z6848,Z2547,Z2547⟩,⟨Z3284,(R (R Z7394 u52 52) u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7770,(R u1 Z44 1)⟩,⟨(R u22 Z1103 22),Z4496,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u101 Z1940 101),(R Z5849 u112 112),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,Z7000,Z2850,Z2850⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3835,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1379 91),Z4634,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2158 108),(R Z6440 u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2981 121),Z7136,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,⟨(R u22 Z1514 22),Z5085,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2351 u38 38),Z6737,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3205,Z7281,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z759 80),Z4304,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1734 u38 38),(R Z5568 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2616 u52 52),(R (R Z6874 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨(R Z3315 u112 112),(R Z7597 u85 85),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R (R Z7793 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z1168,Z4530,Z1168,Z1168⟩,⟨(R u101 Z1987 101),Z6038,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u24 Z2879 24),Z7025,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u27 Z1397 27),(R Z4664 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2203 108),Z6568,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u108 Z3090 108),(R (R Z7167 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z668,Z4180,Z668,Z668⟩,⟨(R Z1547 u86 86),Z5138,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2394,Z6763,Z2394,Z2394⟩,⟨Z3241,(R Z7329 u85 85),Z3241,Z3241⟩⟩,⟨⟨(R u1 Z842 1),(R Z4394 u112 112),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1800,(R Z5634 u112 112),Z1800,Z1800⟩,⟨(R u37 Z2714 37),Z6896,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3375,(R Z7622 u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3721,(R (R Z7833 u52 52) u116 116),(R u72 Z173 72)⟩,⟨(R u24 (R u22 Z1214 22) 24),Z4566,(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6138,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),Z7050,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z509,Z4060,Z509,Z509⟩,⟨(R u91 Z1429 91),Z4698,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6657 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u121 Z3142 121),(R Z7217 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4224,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1572 27),Z5188,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2438,(R Z6813 u85 85),Z2438,Z2438⟩,⟨Z3268,Z7368,Z3268,Z3268⟩⟩,⟨⟨(R (R u82 Z935 82) u86 86),Z4428,(R (R u82 Z935 82) u86 86),(R (R u82 Z935 82) u86 86)⟩,⟨(R u108 Z1849 108),(R Z5718 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2780,(R Z6919 u85 85),Z2780,Z2780⟩,⟨Z3439,Z7703,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R (R Z7727 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4438,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1867 u116 116),(R Z5735 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2793,Z6926,Z2793,Z2793⟩⟩,⟨⟨Z191,Z3749,(R (R Z7839 u52 52) u116 116),Z191⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4576,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2067 57),Z6157,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2937 121),Z7058,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4074,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1461,Z4708,Z1461,Z1461⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6676 u52 52) u116 116),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3155,(R (R (R Z7223 u52 52) u85 85) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z703,Z4234,Z703,Z703⟩,⟨(R u91 Z1590 91),Z5231,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6829,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3273,Z7376,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7756,(R u65 Z30 65)⟩,⟨(R u82 Z1029 82),Z4472,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1901 101),(R Z5798 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2830,Z6983,Z2830,Z2830⟩⟩,⟨⟨(R u72 Z332 72),Z3789,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1352,Z4612,Z1352,Z1352⟩,⟨(R Z2141 u44 44),(R Z6408 u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2954 57),Z7118,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4110,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1503,(R Z5005 u112 112),Z1503,Z1503⟩,⟨(R u101 Z2320 101),Z6721,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3194,Z7263,Z3194,Z3194⟩⟩,⟨⟨Z739,Z4276,Z739,Z739⟩,⟨(R Z1654 u88 88),(R Z5400 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2573,Z6855,Z2573,Z2573⟩,⟨Z3295,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3620,Z7775,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 (R u22 Z1111 22) 24),Z4508,(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u37 Z1960 37),Z5870,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2856,Z7006,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1384 91),Z4644,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2168,(R (R Z6518 u52 52) u116 116),Z2168,Z2168⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7143,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4152,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1519,Z5112,Z1519,Z1519⟩,⟨(R Z2376 u112 112),Z6748,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3210,(R (R Z7287 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4370,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1760,Z5587,Z1760,Z1760⟩,⟨(R Z2641 u116 116),(R (R Z6880 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3327,(R Z7604 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,Z7806,(R u65 Z126 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4540,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z6069,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2899,(R (R Z7031 u52 52) u116 116),Z2899,Z2899⟩⟩,⟨⟨Z488,Z3882,Z488,Z488⟩,⟨(R u27 Z1402 27),Z4676,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2222,(R (R Z6586 u52 52) u116 116),Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R Z7175 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z677,Z4198,Z677,Z677⟩,⟨(R Z1552 u86 86),Z5154,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2406,Z6773,Z2406,Z2406⟩,⟨Z3252,(R (R Z7349 u52 52) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R u82 Z913 82),Z4407,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1814,Z5649,Z1814,Z1814⟩,⟨(R u101 Z2732 101),Z6901,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3384,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3483,Z7735,(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z4448,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5748,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2802 u86 86),Z6931,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3757,(R (R Z7845 u52 52) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4584,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2100 121),Z6202,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),Z7065,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4082,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1476,Z4716,Z1476,Z1476⟩,⟨(R u37 Z2284 37),(R (R Z6691 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3174,Z7238,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z708 80),Z4244,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u91 Z1597 91),Z5258,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2499 57),Z6837,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3277,Z7386,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z7761,(R u65 Z34 65)⟩,⟨(R u22 Z1051 22),Z4482,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u101 Z1932 101),Z5814,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2837,Z6992,Z2837,Z2837⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3810,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1365 27),Z4620,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2148,(R Z6418 u85 85),Z2148,Z2148⟩,⟨(R u121 Z2974 121),Z7126,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4118,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1507,Z5065,Z1507,Z1507⟩,⟨Z2330,Z6726,Z2330,Z2330⟩,⟨Z3198,(R (R Z7268 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z751 80),(R Z4288 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5415,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u82 Z2585 82),Z6861,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3303,(R Z7589 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3637,Z7785,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1151 24),Z4516,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u37 Z1970 37),Z5992,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2862,Z7011,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),(R Z4652 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2193 u44 44),Z6552,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7159 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z634,(R Z4164 u112 112),Z634,Z634⟩,⟨Z1532,Z5117,Z1532,Z1532⟩,⟨Z2380,Z6755,Z2380,Z2380⟩,⟨Z3221,Z7291,Z3221,Z3221⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4380,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1773,Z5604,Z1773,Z1773⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,⟨Z3341,(R Z7609 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z7810,Z141⟩,⟨(R u24 (R u22 Z1202 22) 24),Z4548,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2011,Z6082,Z2011,Z2011⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7040 u85 85),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z498,Z3922,Z498,Z498⟩,⟨(R u91 Z1422 91),Z4684,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2257 108),Z6600,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3117 57),Z7182,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z681,Z4208,Z681,Z681⟩,⟨(R u27 Z1559 27),Z5171,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2429 u112 112),Z6777,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3260,Z7357,Z3260,Z3260⟩⟩,⟨⟨(R u82 Z925 82),Z4414,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨Z2753,Z6908,Z2753,Z2753⟩,⟨Z3390,Z7688,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z7740,(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z4456,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z5752,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R Z6963 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3764,(R (R Z7851 u52 52) u116 116),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1329 u18 18),(R Z4594 u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2112,Z6230,Z2112,Z2112⟩,⟨Z2946,(R Z7097 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z555 91),(R Z4094 u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1494 u85 85),Z4724,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2294 37),(R (R Z6697 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3181,Z7246,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z712 80),Z4252,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u24 Z1621 24),(R Z5333 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u121 Z2529 121),(R (R Z6844 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3281,Z7391,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R (R Z7765 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u24 (R u22 Z1097 22) 24),Z4490,(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u101 Z1937 101),(R Z5843 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2845,(R (R Z6997 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R u72 Z392 72),Z3829,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1374 27),Z4628,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2155 108),(R Z6432 u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),Z7132,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4128,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u22 Z1511 22),Z5077,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2345,Z6731,Z2345,Z2345⟩,⟨Z3202,Z7278,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z755 80),Z4298,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨Z2594,Z6871,Z2594,Z2594⟩,⟨Z3312,(R Z7594 u85 85),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7790,(R u1 Z92 1)⟩,⟨(R u24 Z1156 24),Z4524,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u37 Z1974 37),Z6026,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u24 Z2869 24),Z7015,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,⟨Z1394,(R Z4659 u112 112),Z1394,Z1394⟩,⟨(R u108 Z2198 108),Z6558,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3075 u44 44),(R (R Z7163 u52 52) u116 116),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z650,Z4174,Z650,Z650⟩,⟨Z1539,(R Z5131 u112 112),Z1539,Z1539⟩,⟨Z2388,(R (R Z6760 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3236,(R Z7326 u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4388,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1791,Z5615,Z1791,Z1791⟩,⟨(R u37 Z2708 37),Z6892,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3359,(R (R (R Z7619 u52 52) u85 85) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3716,(R (R Z7814 u52 52) u116 116),(R Z166 u8 8)⟩,⟨(R u24 Z1208 24),Z4560,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2032 u38 38),(R (R Z6088 u52 52) u116 116),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2923 57),Z7047,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,⟨(R u91 Z1426 91),Z4692,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2264 108),(R (R Z6616 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),Z7186,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,Z4216,Z691,Z691⟩,⟨(R u27 Z1566 27),(R Z5176 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2433 u112 112),(R Z6809 u85 85),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3265,Z7361,Z3265,Z3265⟩⟩,⟨⟨(R (R u82 Z932 82) u86 86),Z4422,(R (R u82 Z932 82) u86 86),(R (R u82 Z932 82) u86 86)⟩,⟨Z1845,Z5713,Z1845,Z1845⟩,⟨(R u22 Z2768 22),(R (R Z6913 u52 52) u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3433,Z7696,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7745,(R u65 Z26 65)⟩,⟨(R u24 Z995 24),Z4464,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1896 101),(R Z5773 u112 112),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,(R Z6968 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z300,Z3783,Z300,Z300⟩,⟨Z1345,Z4604,Z1345,Z1345⟩,⟨Z2135,(R (R Z6280 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 Z2950 57),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,⟨(R Z1499 u85 85),Z4732,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2311 101),Z6714,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3187,Z7254,Z3187,Z3187⟩⟩,⟨⟨Z716,Z4266,Z716,Z716⟩,⟨(R u80 Z1642 80),Z5372,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2558,Z6850,Z2558,Z2558⟩,⟨Z3288,Z7395,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7771,(R u65 Z63 65)⟩,⟨(R u22 Z1104 22),Z4500,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u101 Z1941 101),(R Z5850 u112 112),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2852,Z7001,Z2852,Z2852⟩⟩,⟨⟨Z406,Z3837,Z406,Z406⟩,⟨(R u91 Z1380 91),Z4636,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2159 108),(R Z6443 u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2982 121),Z7137,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4144,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u22 Z1515 22),Z5086,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2353 u38 38),Z6738,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3206,Z7282,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z760 80),Z4306,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1735 u38 38),(R Z5569 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2618 u52 52),Z6875,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨(R Z3316 u112 112),(R Z7599 u85 85),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,Z7794,(R u65 Z116 65)⟩,⟨Z1193,Z4532,Z1193,Z1193⟩,⟨(R u101 Z1988 101),(R Z6050 u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2880 u52 52),Z7026,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z477,Z3876,Z477,Z477⟩,⟨(R u27 Z1398 27),(R Z4666 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z6570,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u108 Z3094 108),(R (R Z7168 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z669,Z4184,Z669,Z669⟩,⟨(R Z1548 u86 86),(R Z5141 u112 112),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2395,(R Z6766 u85 85),Z2395,Z2395⟩,⟨Z3245,(R Z7331 u85 85),Z3245,Z3245⟩⟩,⟨⟨(R Z852 u18 18),(R Z4396 u112 112),(R Z852 u18 18),(R Z852 u18 18)⟩,⟨Z1808,(R Z5635 u112 112),Z1808,Z1808⟩,⟨(R u37 Z2716 37),(R (R Z6897 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3376,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3722,Z7834,(R u72 Z174 72)⟩,⟨(R u24 (R u22 Z1216 22) 24),Z4568,(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6146,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),Z7051,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z510,Z4066,Z510,Z510⟩,⟨(R u91 Z1430 91),Z4700,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6658 u52 52) u116 116),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z3143 121),(R Z7218 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4226 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1580 91),Z5189,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2443,(R (R (R Z6814 u52 52) u85 85) u116 116),Z2443,Z2443⟩,⟨Z3269,Z7371,Z3269,Z3269⟩⟩,⟨⟨Z936,Z4430,Z936,Z936⟩,⟨(R u108 Z1853 108),Z5721,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2781,Z6921,Z2781,Z2781⟩,⟨Z3441,(R (R Z7708 u52 52) u116 116),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38672 ok38672)

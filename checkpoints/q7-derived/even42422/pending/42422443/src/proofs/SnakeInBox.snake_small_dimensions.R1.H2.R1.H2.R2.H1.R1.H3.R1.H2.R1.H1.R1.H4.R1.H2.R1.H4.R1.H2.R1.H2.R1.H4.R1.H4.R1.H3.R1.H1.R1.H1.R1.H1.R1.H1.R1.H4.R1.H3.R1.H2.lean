import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s19005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862972507520915324956) (lf 57349) (lf 57349)) (node (lf 12416589993) (lf 990899679557025860) (lf 12416589993) (lf 12416589993)) (node (lf 1098999269653250196) (lf 129757942218856) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8658083961)) (node (node (lf 11544002701) (lf 9371783754641110941742) (lf 11544002701) (lf 11544002701)) (node (lf 483379) (lf 8781532962685419290638) (lf 483379) (lf 483379)) (lf 6913040483) (lf 3359031)) (node (node (lf 87421711769747) (lf 1071955127537877012) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860077) (lf 8560081968405024210970) (lf 68723570860077) (lf 68723570860077)) (lf 138554371768492) (lf 3506553)) (node (node (lf 10625756967207516225564) (lf 8560081958509419560968) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11953940565910645915652) (lf 127555160834096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 974951) (lf 136351119769646))) (node (node (node (lf 1409359877) (lf 9371783744745506291740) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965370914) (lf 15570403432) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 68725718556701) (lf 141304224751809)) (node (node (lf 7748434236364146507923) (lf 1117019164847833190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 6493947549655459119124) (lf 1515699) (lf 1515699)) (lf 16443613413) (lf 3162439)) (node (node (lf 51131384569877) (lf 12617932860) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 8781587012478017601562) (lf 139101174472861) (lf 139101174472861)) (lf 8657952817) (lf 102264782405656)) (node (node (lf 1335331) (lf 130851011411976) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 114361826410556) (lf 114912455614601) (lf 114912455614601)) (lf 1121531563521933496) (lf 136352327729216))) (node (node (node (lf 2617319431) (lf 9371954881531346681884) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877965025420) (lf 5682263785514463297550) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 53332690034719) (lf 3162383)) (node (node (lf 2080579607) (lf 135800021942298) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 8707655917696434176020) (lf 4362543157) (lf 4362543157)) (lf 57731273498665) (lf 3424599)) (node (node (lf 103914386137229) (lf 1071977669606621276) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 103364830920736) (lf 12819325087) (lf 12819325087)) (lf 2023669) (lf 92369580261406)) (node (node (lf 12148121733) (lf 990873291277959188) (lf 12148121733) (lf 12148121733)) (node (lf 1712327) (lf 8707863109667572662340) (lf 1712327) (lf 1712327)) (lf 114852675792889672658288700) (lf 136354877866086))) (node (node (node (lf 1188972293469052934) (lf 954873083440300072) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1450033) (lf 9445426598155821203470) (lf 1450033) (lf 1450033)) (lf 53332689952801) (lf 3440927)) (node (node (lf 101715631349909) (lf 806229005224329230) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 122055723565076) (lf 1531963) (lf 1531963)) (lf 7449976939) (lf 3408231)) (node (node (lf 88521357615255) (lf 6493920521460625080328) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728433) (lf 8191237171017337569328) (lf 141300197728433) (lf 141300197728433)) (lf 8389566565) (lf 125355600674856)) (node (node (lf 15503532199) (lf 990879888347725856) (lf 15503532199) (lf 15503532199)) (node (lf 14430150867) (lf 140751448047696) (lf 14430150867) (lf 14430150867)) (lf 115457138711704186634747966) (lf 7822176177757792567324)))) (node (node (node (node (lf 286739) (lf 8412499009715336232988) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1153029266142658628) (lf 15637881001) (lf 15637881001)) (node (lf 1108007568553853078) (lf 140753461313646) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067577)) (node (node (lf 148436083138566) (lf 8486457139288823463994) (lf 148436083138566) (lf 148436083138566)) (node (lf 1532083) (lf 120955809267726) (lf 1532083) (lf 1532083)) (lf 1876069) (lf 3522875)) (node (node (lf 102265051635858) (lf 16577151002) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723839311925) (lf 8117414153830718210074) (lf 68723839311925) (lf 68723839311925)) (lf 8523735087) (lf 3391869)) (node (node (lf 106113677910169) (lf 8707709954294892953608) (lf 106113677910169) (lf 106113677910169)) (node (lf 125358554259588) (lf 8191345257408394657840) (lf 125358554259588) (lf 125358554259588)) (lf 2023655) (lf 123157382692916))) (node (node (node (lf 10000343173) (lf 1135017067730141212) (lf 10000343173) (lf 10000343173)) (node (lf 7315365933) (lf 999920072951316572) (lf 7315365933) (lf 7315365933)) (lf 12839492372788973043740) (lf 1157564759124213952)) (node (node (lf 83418980840616371454885892) (lf 9298276031209849946212) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023609) (lf 8781343814799604269076) (lf 2023609) (lf 2023609)) (lf 61029942616135) (lf 3195211)) (node (node (lf 121506840682651) (lf 990899682174271556) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592303) (lf 129752707727386) (lf 4362592303) (lf 4362592303)) (lf 7315726385) (lf 94568469331996)) (node (node (lf 1859747) (lf 8707863076682223829000) (lf 1859747) (lf 1859747)) (node (lf 128106595131529) (lf 129754989428796) (lf 128106595131529) (lf 128106595131529)) (lf 8389615675) (lf 16644636792))) (node (node (node (lf 9597689991) (lf 9150620974244193681436) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 8191020979543525720078) (lf 61026184060943) (lf 61026184060943)) (lf 52232909938719) (lf 3293455)) (node (node (lf 10671562903) (lf 108863664783430) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 7674728321559367811092) (lf 3825541145) (lf 3825541145)) (lf 8121032805) (lf 3195229)) (node (node (lf 8117414157133615939732) (lf 846753704886894600) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9371810785588751483038) (lf 8191291205416773091360) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2007219) (lf 105563719991326)) (node (node (lf 810742502202294404) (lf 846761401736724506) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1827015) (lf 8781713136357328388164) (lf 1827015) (lf 1827015)) (lf 141304224719069) (lf 7822203197156533583896))) (node (node (node (lf 92919001325701) (lf 8486529186987256873000) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719401) (lf 7231916388498450808846) (lf 3288719401) (lf 3288719401)) (lf 70925010313249) (lf 3326241)) (node (node (lf 720660063086346376) (lf 882803942785318926) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855787295844221082) (lf 140747421515796) (lf 855787295844221082) (lf 855787295844221082)) (lf 1941613) (lf 3195245)) (node (node (lf 105014032031887) (lf 8781316786604770230280) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197695649) (lf 108863462883376) (lf 141300197695649) (lf 141300197695649)) (lf 16980582645) (lf 139649252048936)) (node (node (lf 15503581351) (lf 936845488912203824) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 8781650092559614853200) (lf 46734814781461) (lf 46734814781461)) (lf 141304358887615) (lf 9297915703657241051164)))) (node (node (node (node (lf 1106053) (lf 900818891990007836) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 13959790672) (lf 128104984289417) (lf 128104984289417)) (node (lf 6241869851) (lf 9445804950002544263272) (lf 6241869851) (lf 6241869851)) (lf 8658034785)) (node (node (lf 11745353871) (lf 9150593972437638709312) (lf 11745353871) (lf 11745353871)) (node (lf 11363716799950966136882) (lf 130851414065166) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 130307766132963) (lf 3375425)) (node (node (lf 33537319477275) (lf 1112519960179884058) (lf 33537319477275) (lf 33537319477275)) (node (lf 95507501207548606221221916) (lf 8191237158922709663770) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7449976937) (lf 3359103)) (node (node (lf 123705863938201) (lf 8707745983091911983112) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503794375) (lf 8707863098672456384560) (lf 15503794375) (lf 15503794375)) (lf 113643749955258445950943288) (lf 116560715481146))) (node (node (node (lf 1155205) (lf 9150539909450900865052) (lf 1155205) (lf 1155205)) (node (lf 15906250925) (lf 1153042460282191964) (lf 15906250925) (lf 15906250925)) (lf 139103053717661) (lf 3195139)) (node (node (lf 117108525703317) (lf 846775145363636232) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564839) (lf 8781370836397368541204) (lf 1564839) (lf 1564839)) (lf 131407277777095) (lf 3342667)) (node (node (lf 103914386186381) (lf 999907980940656710) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341883) (lf 8707863086577828479002) (lf 8523341883) (lf 8523341883)) (lf 8657903697) (lf 13423050780)) (node (node (lf 12148121763) (lf 9530605582) (lf 12148121763) (lf 12148121763)) (node (lf 8560226109437932765320) (lf 8117504248913009967172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114816699) (lf 138552693194836))) (node (node (node (lf 10134610055) (lf 7822176178857304195102) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 6493947546356924235790) (lf 131403519221927) (lf 131403519221927)) (lf 17114603743) (lf 3277077)) (node (node (lf 10671546503) (lf 135804585345118) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 8781532965983954173972) (lf 12416622745) (lf 12416622745)) (lf 128108608659625) (lf 3342685)) (node (node (lf 18144022454295) (lf 9396355080) (lf 18144022454295) (lf 18144022454295)) (node (lf 70922862469153) (lf 129753110380576) (lf 70922862469153) (lf 70922862469153)) (lf 2056371) (lf 136350046027806)) (node (node (lf 1026919682631024772) (lf 990876589812842522) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1826959) (lf 122059079008326) (lf 1826959) (lf 1826959)) (lf 139104664527069) (lf 7895918118056491204636))) (node (node (node (lf 900803497552822404) (lf 7822203208151649861676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783085) (lf 8560081961807954444302) (lf 106114751783085) (lf 106114751783085)) (lf 141302345474257) (lf 3457321)) (node (node (lf 828750302635262088) (lf 1112485874916261908) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738222026805) (lf 8781713109969049321492) (lf 35738222026805) (lf 35738222026805)) (lf 68726792429613) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 8559982879317617229832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545760) (lf 8781541988576371720240) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16980549861) (lf 13423181868)) (node (node (lf 26940786663433) (lf 1062946278478807088) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544308438262509879316) (lf 122060555403356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445881521099733975230) (lf 7084324429206577840156)))) (node (node (node (node (lf 1335431) (lf 8264979100320919928860) (lf 1335431) (lf 1335431)) (node (lf 1342104577880981538) (lf 1071971069919608912) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 53332555817045) (lf 141304359002337)) (node (node (lf 14161191059) (lf 1008922878186094676) (lf 14161191059) (lf 14161191059)) (node (lf 16443154581) (lf 8707863079980758712334) (lf 16443154581) (lf 16443154581)) (lf 130307766132933) (lf 3195205)) (node (node (lf 51131384569883) (lf 12013928496) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399665325) (lf 114359544709146) (lf 103916399665325) (lf 103916399665325)) (lf 8657952873) (lf 10201096216)) (node (node (lf 8265006124671624773784) (lf 120955406614536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 114912455614661) (lf 8781713125362212110384) (lf 114912455614661) (lf 114912455614661)) (lf 141303956185273) (lf 138550948364346))) (node (node (node (lf 1613957) (lf 9371909845535072895004) (lf 1613957) (lf 1613957)) (node (lf 12684992653) (lf 1071984264059142248) (lf 12684992653) (lf 12684992653)) (lf 138553499295900) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 990890333439754248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023591) (lf 96766955749396) (lf 2023591) (lf 2023591)) (lf 9076870068535266164902) (lf 3260753)) (node (node (lf 121506840682645) (lf 16577708126) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 9445777885523826507802) (lf 12953575599) (lf 12953575599)) (lf 13577380159482921549872) (lf 126454307012636)) (node (node (lf 11611218053) (lf 693635715870965780) (lf 11611218053) (lf 11611218053)) (node (lf 745539) (lf 129755526299716) (lf 745539) (lf 745539)) (lf 68727329235005) (lf 138553498501216))) (node (node (node (lf 7305658333200028598407) (lf 900822190659158046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731410598) (lf 8191048001141289992206) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332690051153) (lf 3195163)) (node (node (lf 10330428896601853558792) (lf 135805524869228) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 8560226080294565445652) (lf 16711688377) (lf 16711688377)) (lf 1117020816129425576) (lf 3514795)) (node (node (lf 34636831121423) (lf 6493893499862860808200) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197744817) (lf 103365904662576) (lf 141300197744817) (lf 141300197744817)) (lf 8389599349) (lf 102265856147496)) (node (node (lf 6912548903) (lf 792721504743063584) (lf 6912548903) (lf 6912548903)) (node (lf 22549364817) (lf 122059750096976) (lf 22549364817) (lf 22549364817)) (lf 9445872513899808129212) (lf 9371657643955939688476))) (node (node (node (lf 900812294652502148) (lf 954873083708735532) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105564995961004) (lf 8781496933888400261134) (lf 105564995961004) (lf 105564995961004)) (lf 1153045214564942032) (lf 3178801)) (node (node (lf 10404368998033204142098) (lf 12013699092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504365) (lf 7674638252865355120666) (lf 33539064504365) (lf 33539064504365)) (lf 138554371768492) (lf 3408249)) (node (node (lf 1318945) (lf 8707583853505326350344) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 8560226095687728234544) (lf 581699) (lf 581699)) (lf 16443547829) (lf 105564793733166)) (node (node (lf 11879653543) (lf 1044938477039059004) (lf 11879653543) (lf 11879653543)) (node (lf 121510330671253) (lf 140752253354076) (lf 121510330671253) (lf 121510330671253)) (lf 70927023841401) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 155655) (lf 900815593455075356) (lf 155655) (lf 155655)) (node (lf 11879653513) (lf 999906878811783236) (lf 11879653513) (lf 11879653513)) (node (lf 12618104422856248672278) (lf 130857453863016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023808609)) (node (node (lf 94568470126724) (lf 7084387492795500675124) (lf 94568470126724) (lf 94568470126724)) (node (lf 417827) (lf 108861181181966) (lf 417827) (lf 417827)) (lf 15504023779) (lf 3408183)) (node (node (lf 837756402579759250) (lf 882803943590625306) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860061) (lf 8707655920994969059354) (lf 68723570860061) (lf 68723570860061)) (lf 1957999) (lf 3187075)) (node (node (lf 10625756967207516225560) (lf 8707655911099364409352) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 125908377215173) (lf 129754184122416) (lf 125908377215173) (lf 125908377215173)) (lf 974935) (lf 102266661453876))) (node (node (node (lf 4630585349) (lf 954873082634993692) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 15838838892) (lf 1417261) (lf 1417261)) (lf 12839492374438441861204) (lf 141304224555201)) (node (node (lf 1220629) (lf 9298276029010826690656) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 7674539170375017906196) (lf 1564857) (lf 1564857)) (lf 15906676933) (lf 3211591)) (node (node (lf 88521223397525) (lf 16577429564) (lf 88521223397525) (lf 88521223397525)) (node (lf 139100905971869) (lf 120956614574106) (lf 139100905971869) (lf 139100905971869)) (lf 7449747505) (lf 123155503644696)) (node (node (lf 319523) (lf 140746616209416) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 120958896275516) (lf 128106595147913) (lf 128106595147913)) (lf 1153058410315186360) (lf 138551351017536))) (node (node (node (lf 4764803079) (lf 9150611967044938924060) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 6493920524759159963662) (lf 1433647) (lf 1433647)) (lf 69825498701911) (lf 3211535)) (node (node (lf 5838675991) (lf 135801498337328) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 8781442893991406600212) (lf 3825639449) (lf 3825639449)) (lf 8121032807) (lf 3473751)) (node (node (lf 121506572181645) (lf 1071978769118249054) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 8781532972581023940640) (lf 17114325179) (lf 17114325179)) (lf 2056437) (lf 95668115193886)) (node (node (lf 15369412781) (lf 1044916486806503444) (lf 15369412781) (lf 15369412781)) (node (lf 1827025) (lf 8781650085962545086532) (lf 1827025) (lf 1827025)) (lf 141304224768237) (lf 138555109113976))) (node (node (node (lf 1188972293469052932) (lf 1026930677478359080) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 26941189365801) (lf 7674566188674247294990) (lf 26941189365801) (lf 26941189365801)) (lf 70925010329633) (lf 3178785)) (node (node (lf 101715094446217) (lf 693632415926796302) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124059) (lf 127553281785876) (lf 4094124059) (lf 4094124059)) (lf 893035) (lf 3424615)) (node (node (lf 88521357615247) (lf 81372987424776) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197728417) (lf 8560172052492199690288) (lf 141300197728417) (lf 141300197728417)) (lf 8389566549) (lf 126455112319016)) (node (node (lf 11745419427) (lf 1044923083876270112) (lf 11745419427) (lf 11745419427)) (node (lf 14295916691) (lf 8191345275000580702288) (lf 14295916691) (lf 14295916691)) (lf 115457138711704186634616894) (lf 8264898035527627112476)))) (node (node (node (node (lf 548883) (lf 9297942725255005323292) (lf 548883) (lf 548883)) (node (lf 15637749897) (lf 936857583540109382) (lf 15637749897) (lf 15637749897)) (node (lf 6376104027) (lf 8707908158857985982556) (lf 6376104027) (lf 6376104027)) (lf 70926889590881)) (node (node (lf 148437156880390) (lf 9150539925943575281722) (lf 148437156880390) (lf 148437156880390)) (node (lf 1466531) (lf 122055320911886) (lf 1466531) (lf 1466531)) (lf 59930162520133) (lf 3195197)) (node (node (lf 102265185853586) (lf 990890334647713818) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738221912093) (lf 8781496940485470027802) (lf 35738221912093) (lf 35738221912093)) (lf 69826438291503) (lf 3416479)) (node (node (lf 123705863954585) (lf 8781496930589865377800) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 8707854091473201627184) (lf 1630279) (lf 1630279)) (lf 2023639) (lf 138550545711156))) (node (node (node (lf 1122437) (lf 1144024266984898588) (lf 1122437) (lf 1122437)) (node (lf 59927477755949) (lf 1044956069225103452) (lf 59927477755949) (lf 59927477755949)) (lf 12839492374438441811996) (lf 1157564758855778496)) (node (node (lf 99516071190675) (lf 806222407751811080) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 7674566191972782178324) (lf 1564851) (lf 1564851)) (lf 108203214782563847118798886) (lf 3244363)) (node (node (lf 86322065875085) (lf 1062957276212330564) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 130852219371546) (lf 4362592287) (lf 4362592287)) (lf 8657936465) (lf 95667980976156)) (node (node (lf 11611218083) (lf 8781713103371979554824) (lf 11611218083) (lf 11611218083)) (node (lf 128107132035209) (lf 130854501072956) (lf 128107132035209) (lf 128107132035209)) (lf 8523833403) (lf 16913072252))) (node (node (node (lf 10134560903) (lf 9298275991627431346204) (lf 10134560903) (lf 10134560903)) (node (lf 3154436111) (lf 8559955861018387841038) (lf 3154436111) (lf 3154436111)) (lf 69825364451359) (lf 3326223)) (node (node (lf 10268893319) (lf 1466508) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 107762072190996) (lf 8120639529) (lf 8120639529)) (lf 7047258153) (lf 3244381)) (node (node (lf 8117414155484147122316) (lf 882782501905924104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 120957017227296) (lf 1581121) (lf 1581121)) (lf 2056439) (lf 116558836432926)) (node (node (lf 1026919682631073954) (lf 882790198755754010) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1958087) (lf 114362497499206) (lf 1958087) (lf 1958087)) (lf 141304224653533) (lf 9371810764144247308312))) (node (node (node (lf 110511187370117) (lf 9150611973642008690728) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 7674638246268285353998) (lf 4362477615) (lf 4362477615)) (lf 70925010214945) (lf 3375401)) (node (node (lf 828750302635278484) (lf 12013649934) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126004373065261234) (lf 8707854076080038838292) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 7315742821) (lf 3285391)) (node (node (lf 122606218076303) (lf 6493947543058389352456) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197630113) (lf 8117459201921619902512) (lf 141300197630113) (lf 141300197630113)) (lf 16712114405) (lf 98967589650476)) (node (node (lf 15503515783) (lf 11812306992) (lf 15503515783) (lf 15503515783)) (node (lf 64327672045637) (lf 8781695128555888640080) (lf 64327672045637) (lf 64327672045637)) (lf 141304358756543) (lf 6420241642551826022428)))) (node (node (node (node (lf 1204357) (lf 7084387479601361141788) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 990906276626792528) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8255168603) (lf 8658034753)) (node (node (lf 95668115988614) (lf 9298167925027583557696) (lf 95668115988614) (lf 95668115988614)) (node (lf 11363716797751741530132) (lf 8560280120191559106574) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 15638241507) (lf 3440961)) (node (node (lf 51129505521691) (lf 12013797408) (lf 51129505521691) (lf 51129505521691)) (node (lf 95509714830349899516968988) (lf 8707745992987516633114) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8657952877) (lf 3383707)) (node (node (lf 123708011454621) (lf 8781532959386884407304) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520135) (lf 8781650074967428808752) (lf 127007083520135) (lf 127007083520135)) (lf 13872528070710259515448) (lf 123157785346106))) (node (node (node (lf 13221601413) (lf 9298113862040845713436) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1044957168736731230) (lf 103915728511117) (lf 103915728511117)) (lf 138553499295956) (lf 3318163)) (node (node (lf 99516071190661) (lf 882803942382665736) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564823) (lf 7231916391796985692180) (lf 1564823) (lf 1564823)) (lf 9076870068535266394310) (lf 3178833)) (node (node (lf 121506572230797) (lf 1062958375723958342) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 9445732849527552720922) (lf 4228243487) (lf 4228243487)) (lf 8657903665) (lf 116558702215196)) (node (node (lf 15369347235) (lf 1044913188271620110) (lf 15369347235) (lf 15369347235)) (node (lf 1044945627757707400) (lf 8707800059272789360708) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139654890217658) (lf 123159664394326))) (node (node (node (lf 13355835527) (lf 7895981169550786134046) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155279) (lf 6936669404126758780942) (lf 105015240155279) (lf 105015240155279)) (lf 15101321375) (lf 3326229)) (node (node (lf 1253401) (lf 135805256433768) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 114359142055956) (lf 16711622837) (lf 16711622837)) (lf 136904835915977) (lf 3211615)) (node (node (lf 18144022454287) (lf 999876092217769992) (lf 18144022454287) (lf 18144022454287)) (node (lf 96718788228421268019740704) (lf 130852622024736) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1859795) (lf 138549069316126)) (node (node (lf 1026919682631073924) (lf 999883789067599898) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1958031) (lf 129755660517446) (lf 1958031) (lf 1958031)) (lf 139104127525053) (lf 8264852999531353325596))) (node (node (node (lf 900812293645844612) (lf 6862999537914772619308) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 8707655914397899292686) (lf 106114751766697) (lf 106114751766697)) (lf 123709890896033) (lf 3195179)) (node (node (lf 1269787) (lf 846775146168942612) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 87971265249306) (lf 35738222026797) (lf 35738222026797)) (lf 13429788191944845590572) (lf 3391859)) (node (node (lf 8191210140627843104910) (lf 8707556831907562078216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445602264933595480224) (lf 114361021104176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16980549845) (lf 123156845821996)) (node (node (lf 57727649128457) (lf 1071953477733564464) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330785989) (lf 127558113624156) (lf 121510330785989) (lf 121510330785989)) (lf 9445881518900173848766) (lf 900814493943431196)))) (node (node (node (node (lf 1335443) (lf 8412553052910864777244) (lf 1335443) (lf 1335443)) (node (lf 1342130966160048162) (lf 1153035863212425296) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 68725987057749) (lf 141304359002305)) (node (node (lf 10403111059) (lf 1117009269243183188) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 8707908115977032499214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15906709733) (lf 3227973)) (node (node (lf 33537319477269) (lf 1062946276330856496) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557138605) (lf 8117504225823265783834) (lf 106115557138605) (lf 106115557138605)) (lf 7449944145) (lf 10603749406)) (node (node (lf 1008911880453079196) (lf 122054918258696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595147973) (lf 107764756545596) (lf 128106595147973) (lf 128106595147973)) (lf 1153058410315284712) (lf 139650460008506))) (node (node (node (lf 1105927) (lf 8412724189696705167388) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 1153049057351958632) (lf 15906349229) (lf 15906349229)) (lf 138553297895580) (lf 3227913)) (node (node (lf 7822122132367603810436) (lf 1071955126732570632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023575) (lf 8117360107336654782484) (lf 2023575) (lf 2023575)) (lf 9076870067985174806694) (lf 3342673)) (node (node (lf 103914654638221) (lf 16577790056) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 8781713113267584204826) (lf 12953575583) (lf 12953575583)) (lf 1007715) (lf 136349911810076)) (node (node (lf 15369347241) (lf 846758103201841172) (lf 15369347241) (lf 15369347241)) (node (lf 876611) (lf 130855037943876) (lf 876611) (lf 876611)) (lf 68726792364093) (lf 139653010145376))) (node (node (node (lf 1122313) (lf 9150539910550412492830) (lf 1122313) (lf 1122313)) (node (lf 1071953480082833550) (lf 8559982882616152113166) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 70925010329693) (lf 3277083)) (node (node (lf 88520954929301) (lf 130853897338990) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416524441) (lf 8707800032884510294036) (lf 12416524441) (lf 12416524441)) (lf 1049465172316979368) (lf 3391845)) (node (node (lf 52229017165839) (lf 8559928836122088685576) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744801) (lf 7305793455477668479024) (lf 141300197744801) (lf 141300197744801)) (lf 8121131109) (lf 105564391079976)) (node (node (lf 6912598055) (lf 846764700271607840) (lf 6912598055) (lf 6912598055)) (node (lf 15101206729) (lf 127557308317776) (lf 15101206729) (lf 15101206729)) (lf 9335178535360133824700) (lf 6346436651858344083484))) (node (node (node (lf 94568470126724) (lf 8265105209906579554348) (lf 94568470126724) (lf 94568470126724)) (node (lf 105564995961000) (lf 7674728318260832927758) (lf 105564995961000) (lf 105564995961000)) (lf 1013431976714698912) (lf 3309873)) (node (node (lf 10404369013426501156891) (lf 990890334245060628) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064504349) (lf 96767358402586) (lf 33539064504349) (lf 33539064504349)) (lf 15906668716) (lf 3424633)) (node (node (lf 53328528793625) (lf 7231916385199915925512) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 8781587024572645507120) (lf 1613893) (lf 1613893)) (lf 16443416757) (lf 13423198254)) (node (node (lf 11342766217) (lf 1071960074803331132) (lf 11342766217) (lf 11342766217)) (node (lf 990909030104334484) (lf 129757271130206) (lf 990909030104334484) (lf 990909030104334484)) (lf 8658083965) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286727) (lf 7822203199355556839452) (lf 286727) (lf 286727)) (node (lf 15637815465) (lf 1044942875085570116) (lf 15637815465) (lf 15637815465)) (node (lf 1108007568553951382) (lf 130857722298476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658083937)) (node (node (lf 1171471) (lf 954873084245606452) (lf 1171471) (lf 1171471)) (node (lf 417811) (lf 114358739402766) (lf 417811) (lf 417811)) (lf 15504007331) (lf 3522871)) (node (node (lf 86871888846994) (lf 891811142845382682) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738221977645) (lf 8781442897289941483546) (lf 35738221977645) (lf 35738221977645)) (lf 7449960495) (lf 3219847)) (node (node (lf 10625756967207516209176) (lf 8781442887394336833544) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 116561655931012) (lf 130853695766576) (lf 116561655931012) (lf 116561655931012)) (lf 2040055) (lf 105565196386356))) (node (node (node (lf 4630683653) (lf 1008916278163537948) (lf 4630683653) (lf 4630683653)) (node (lf 4094042157) (lf 15973056622) (lf 4094042157) (lf 4094042157)) (lf 12839366271999406669852) (lf 141303956119745)) (node (node (lf 46731190542357) (lf 9372063005305799114848) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515687) (lf 84672327663636) (lf 1515687) (lf 1515687)) (lf 16443547845) (lf 3227975)) (node (node (lf 88521223397517) (lf 990895284127760444) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298010295745849426076) (lf 122056126218266) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8657936489) (lf 86871887822876)) (node (node (lf 811043) (lf 8707854069482969071624) (lf 811043) (lf 811043)) (node (lf 128107132035269) (lf 122058407919676) (lf 128107132035269) (lf 128107132035269)) (lf 2056315) (lf 139650862661696))) (node (node (node (lf 1543626759) (lf 9298185919634883772444) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 6936642382528994508814) (lf 3288719375) (lf 3288719375)) (lf 53332690001951) (lf 3244303)) (node (node (lf 5838725143) (lf 135802303643708) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 103364025614356) (lf 8120639541) (lf 8120639541)) (lf 7047274537) (lf 3539287)) (node (node (lf 121508719730829) (lf 1153057309192093790) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 108862389141536) (lf 17114325167) (lf 17114325167)) (lf 2007267) (lf 98966650126366)) (node (node (lf 15369347205) (lf 1071938084570775572) (lf 15369347205) (lf 15369347205)) (node (lf 1958097) (lf 8707908145663846449220) (lf 1958097) (lf 1958097)) (lf 139105067180253) (lf 139654620758136))) (node (node (node (lf 92919001325703) (lf 1035937876733116456) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719405) (lf 87970459942926) (lf 3288719405) (lf 3288719405)) (lf 70925010313297) (lf 3211553)) (node (node (lf 101715631349897) (lf 1112485874513608718) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665754) (lf 129752305074196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 909419) (lf 3457383)) (node (node (lf 105014166282395) (lf 8559955857719852957704) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115288670369) (lf 8707746005082144538672) (lf 106115288670369) (lf 106115288670369)) (lf 8389566517) (lf 136350717116456)) (node (node (lf 15503515811) (lf 1071944681640542240) (lf 15503515811) (lf 15503515811)) (node (lf 117661972979858) (lf 8560280156475442823248) (lf 117661972979858) (lf 117661972979858)) (lf 115457138711701987074490430) (lf 8486258964412544385052)))) (node (node (node (node (lf 548899) (lf 6862999529118679597084) (lf 548899) (lf 548899)) (node (lf 101716705222793) (lf 13288702022) (lf 101716705222793) (lf 101716705222793)) (node (lf 6241869907) (lf 8707908159957497610334) (lf 6241869907) (lf 6241869907)) (lf 8658067553)) (node (node (lf 148437157003279) (lf 9150611983537613340730) (lf 148437157003279) (lf 148437157003279)) (node (lf 1466515) (lf 127552879132686) (lf 1466515) (lf 1466515)) (lf 59930430971973) (lf 3326269)) (node (node (lf 1286173) (lf 1112511164086730778) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 7674728324857902694426) (lf 33538661785629) (lf 33538661785629)) (lf 17114718439) (lf 3441021)) (node (node (lf 123708011454623) (lf 107761266884616) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468220762288046086) (lf 8781641067768174051376) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 2039929) (lf 105565599039546))) (node (node (node (lf 13221568645) (lf 8265096193911231774748) (lf 13221568645) (lf 13221568645)) (node (lf 12685025453) (lf 1062970467734618204) (lf 12685025453) (lf 12685025453)) (lf 139103322218709) (lf 1157563659344150720)) (node (node (lf 117108257235091) (lf 806225706286743560) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466535) (lf 87970862596116) (lf 1466535) (lf 1466535)) (lf 131407277777123) (lf 3260747)) (node (node (lf 103914386186389) (lf 13289021510) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 140747824168986) (lf 8523358271) (lf 8523358271)) (lf 8657936433) (lf 102265050841116)) (node (node (lf 12148088995) (lf 9445804897225986129928) (lf 12148088995) (lf 12148088995)) (node (lf 1044949476249747652) (lf 140750105870396) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17114833147) (lf 17047289982))) (node (node (node (lf 11208302727) (lf 9372062967922403770396) (lf 11208302727) (lf 11208302727)) (node (lf 4228243471) (lf 8707529813608332689422) (lf 4228243471) (lf 4228243471)) (lf 69825364418591) (lf 3178773)) (node (node (lf 14429659287) (lf 2023564) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 8191237155624174780436) (lf 12953526453) (lf 12953526453)) (lf 66527500738601) (lf 3277149)) (node (node (lf 8117414157133615890572) (lf 891789701160681480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221944865) (lf 122056528871456) (lf 35738221944865) (lf 35738221944865)) (lf 2023635) (lf 117658348077086)) (node (node (lf 1026915284316078212) (lf 936833394284298266) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1630351) (lf 8781587036667273412678) (lf 1630351) (lf 1630351)) (lf 141304224653501) (lf 6862900449926877265948))) (node (node (node (lf 110512261243017) (lf 9150620980841263448104) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477609) (lf 96766553096206) (lf 4362477609) (lf 4362477609)) (lf 12987084341976316379168) (lf 3408169)) (node (node (lf 828746454143238280) (lf 990890333842407438) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126003273486450842) (lf 8707863083279293595668) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8389501035) (lf 3441009)) (node (node (lf 7010483411371519295630) (lf 7674539163777948139528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7121298999747529801888) (lf 8560181059691454447664) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16712114389) (lf 102266124582956)) (node (node (lf 8486285992611741450374) (lf 990888684440748080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 9445777915210640457808) (lf 51132995510293) (lf 51132995510293)) (lf 9445881521099734106334) (lf 6641602571436743295004)))) (node (node (node (node (lf 1335429) (lf 900822190524940316) (lf 1335429) (lf 1335429)) (node (lf 3959808045) (lf 999913475881549904) (lf 3959808045) (lf 3959808045)) (lf 6376087579) (lf 8657838145)) (node (node (lf 1812111379) (lf 9371954901322555981888) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 8707854072781503954958) (lf 12416622741) (lf 12416622741)) (lf 15906676963) (lf 3547567)) (node (node (lf 33537051025429) (lf 882802288551682096) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187765) (lf 8781532969282489057306) (lf 106115557187765) (lf 106115557187765)) (lf 7449976913) (lf 3441023)) (node (node (lf 123708011454617) (lf 114358336749576) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503909063) (lf 8707908134668730171440) (lf 15503909063) (lf 15503909063)) (lf 13872496543863466164280) (lf 126456320278586))) (node (node (node (lf 1220741) (lf 9371900838335818137628) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 1062971567246245982) (lf 130304812916909) (lf 130304812916909)) (lf 123160135106716) (lf 3547567)) (node (node (lf 117110136316053) (lf 891811141637423112) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023615) (lf 7305703368091958116372) (lf 2023615) (lf 2023615)) (lf 9076870068535266394278) (lf 3211601)) (node (node (lf 121508719730843) (lf 1112516665268830288) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 8707908122574102265882) (lf 8523341871) (lf 8523341871)) (lf 7047094321) (lf 123155772080156)) (node (node (lf 15369412771) (lf 1062927586781134862) (lf 15369412771) (lf 15369412771)) (node (lf 1044949476249747592) (lf 8781587035567761784900) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2072701) (lf 139652339056726))) (node (node (node (lf 13355901063) (lf 8264916051025648255006) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 7674539167076483022862) (lf 131404458762415) (lf 131404458762415)) (lf 1144037465621446814) (lf 3408153)) (node (node (lf 18143619751945) (lf 129751768203315) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526441) (lf 8117504222524730900500) (lf 12953526441) (lf 12953526441)) (lf 136904835899593) (lf 3318163)) (node (node (lf 52229017165851) (lf 1062926487001071624) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691421857) (lf 140748226822176) (lf 106115691421857) (lf 106115691421857)) (lf 9224480056518695862450) (lf 139648580960286)) (node (node (lf 1368103) (lf 1044919785341386778) (lf 1368103) (lf 1368103)) (node (lf 1071978771065127054) (lf 130855172161606) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9445872513900345131196) (lf 8412426952121298173980))) (node (node (node (lf 7379454317793297612932) (lf 7084360466799689891884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 864788446912544936) (lf 8781442890692871716878) (lf 864788446912544936) (lf 864788446912544936)) (lf 141302345474209) (lf 3309867)) (node (node (lf 32437673631771) (lf 882803943187972116) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 7231916395095520575514) (lf 35738222026781) (lf 35738222026781)) (lf 139104127590573) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 8781343808202534502408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602263833815416992) (lf 8117504237917893689392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16980549813) (lf 136350985551916)) (node (node (lf 10920940896786848227366) (lf 12617613372) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 121510330785941) (lf 129757136912476) (lf 121510330785941) (lf 121510330785941)) (lf 9408965512754617893054) (lf 7822194192156302082076)))) (node (node (node (node (lf 89070240841860) (lf 9150422815860589019164) (lf 89070240841860) (lf 89070240841860)) (node (lf 1342130966965370924) (lf 14765097052) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 53332555767837) (lf 141304358969537)) (node (node (lf 14161207443) (lf 1144030867007455316) (lf 14161207443) (lf 14161207443)) (node (lf 516153) (lf 8781695092272004923406) (lf 516153) (lf 516153)) (lf 16443580645) (lf 3260741)) (node (node (lf 51129505521685) (lf 1062946277069520944) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557138589) (lf 8191291202118238208026) (lf 106115557138589) (lf 106115557138589)) (lf 7449944113) (lf 86871619387416)) (node (node (lf 1008911880453079192) (lf 127552476479496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 110514274869385) (lf 8781532987974186729532) (lf 110514274869385) (lf 110514274869385)) (lf 9445854497302812360888) (lf 13423345728))) (node (node (node (lf 1006706695) (lf 9150593952646429409308) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 1071986463082397804) (lf 15906218125) (lf 15906218125)) (lf 1826911) (lf 3260681)) (node (node (lf 7822230218758660702340) (lf 98416223944724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 8191147083631627206676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1908841) (lf 3473749)) (node (node (lf 121506840682637) (lf 15839158380) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 96767761055776) (lf 17114341567) (lf 17114341567)) (lf 811091) (lf 138548935098396)) (node (node (lf 15369412777) (lf 936830095749414932) (lf 15369412777) (lf 15369412777)) (node (lf 876635) (lf 8781641078763290329156) (lf 876635) (lf 876635)) (lf 114852675792889672658419804) (lf 126459138850916))) (node (node (node (lf 1188963496369373188) (lf 9371954882630858309662) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176731410574) (lf 8707556835206096961550) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 53332690051105) (lf 3293467)) (node (node (lf 88520954929289) (lf 806225706689396750) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 8781587009179482718228) (lf 16711622825) (lf 16711622825)) (lf 1117020816129196200) (lf 3457381)) (node (node (lf 52228882915343) (lf 8707502788712033533960) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557171377) (lf 7674728336952530599984) (lf 106115557171377) (lf 106115557171377)) (lf 8121131093) (lf 13423149096)) (node (node (lf 11342766243) (lf 891800696545394720) (lf 11342766243) (lf 11342766243)) (node (lf 15034097864) (lf 129756331606096) (lf 15034097864) (lf 15034097864)) (lf 9445872510601273245884) (lf 6862945485923151052828))) (node (node (node (lf 10470137988) (lf 9371909854331165917228) (lf 10470137988) (lf 10470137988)) (node (lf 105564995944616) (lf 8560172033800502018062) (lf 105564995944616) (lf 105564995944616)) (lf 9445746397716005126304) (lf 3391797)) (node (node (lf 10404369013426366930962) (lf 1062947928283119636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860085) (lf 8117360110635189665818) (lf 68723570860085) (lf 68723570860085)) (lf 16913375404) (lf 3449251)) (node (node (lf 10625612834976808796184) (lf 96766150443016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1459212463387459588) (lf 120958090969136) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 991351) (lf 116559910174766)) (node (node (lf 15637749927) (lf 936856484028481604) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269653364884) (lf 130856782774366) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70927023841377) (lf 9297933718055750565916))))) (node (node (node (node (node (lf 548871) (lf 8264925057125391384604) (lf 548871) (lf 548871)) (node (lf 12416524425) (lf 1071964472849842244) (lf 12416524425) (lf 12416524425)) (node (lf 1108003719927611542) (lf 140753327095916) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658083905)) (node (node (lf 1215997190170861574) (lf 8412670162993851039802) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482931) (lf 8781587005880947834894) (lf 1482931) (lf 1482931)) (lf 126459139874978) (lf 3359035)) (node (node (lf 102265185861787) (lf 12013748250) (lf 102265185861787) (lf 102265185861787)) (node (lf 35738221977629) (lf 103364428267546) (lf 35738221977629) (lf 35738221977629)) (lf 7449927727) (lf 3375485)) (node (node (lf 123705863954589) (lf 103363220307976) (lf 123705863954589) (lf 123705863954589)) (node (lf 125357748953220) (lf 140749300564016) (lf 125357748953220) (lf 125357748953220)) (lf 2089207) (lf 13423247412))) (node (node (node (lf 9463472261) (lf 1117002669220626460) (lf 9463472261) (lf 9463472261)) (node (lf 7315267629) (lf 17181016192) (lf 7315267629) (lf 7315267629)) (lf 12839492374438441861148) (lf 1157564759124410592)) (node (node (lf 83418980732527781374738436) (lf 9150621013826612281444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515671) (lf 8707556838504631844884) (lf 1515671) (lf 1515671)) (lf 1892455) (lf 3162443)) (node (node (lf 103914654638235) (lf 1071960077420576828) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564735) (lf 127553684439066) (lf 1564735) (lf 1564735)) (lf 7315726417) (lf 92369446043676)) (node (node (lf 1368227) (lf 8781641045777941495816) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 127555966140476) (lf 114912455598217) (lf 114912455598217)) (lf 8523849851) (lf 15436677222))) (node (node (node (lf 4764852231) (lf 9371972895929856196636) (lf 4764852231) (lf 4764852231)) (node (lf 7449485359) (lf 81373390077966) (lf 7449485359) (lf 7449485359)) (lf 69825498701855) (lf 3260687)) (node (node (lf 10268893331) (lf 135802840514628) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 8781496937186935144468) (lf 4362543145) (lf 4362543145)) (lf 66527500754985) (lf 3178845)) (node (node (lf 6936696433977169445004) (lf 1071986465699643500) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325151) (lf 114359947362336) (lf 17114325151) (lf 17114325151)) (lf 2007251) (lf 102265185058846)) (node (node (lf 15369412741) (lf 720660612170121242) (lf 15369412741) (lf 15369412741)) (node (lf 1712271) (lf 8781695121958818873412) (lf 1712271) (lf 1712271)) (lf 139105067180221) (lf 139654889193596))) (node (node (node (lf 110511187370119) (lf 1117002670025932840) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 8707583856803861233678) (lf 35737416622121) (lf 35737416622121)) (lf 53332555735073) (lf 3277089)) (node (node (lf 6789122479188201341064) (lf 846775145766289422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393243) (lf 130851816718356) (lf 138001394393243) (lf 138001394393243)) (lf 1007723) (lf 3178861)) (node (node (lf 122606352326811) (lf 8707529810309797806088) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197695665) (lf 8781532981377116962864) (lf 141300197695665) (lf 141300197695665)) (lf 7852564565) (lf 138549740404776)) (node (node (lf 11745419399) (lf 891809492638416944) (lf 11745419399) (lf 11745419399)) (node (lf 1744981) (lf 8781641085360360095824) (lf 1744981) (lf 1744981)) (lf 141304358887647) (lf 9150341751067296202780)))) (node (node (node (node (lf 9518817198302440767492) (lf 7084360458003596869660) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521225897) (lf 1071965572361470022) (lf 128105521225897) (lf 128105521225897)) (node (lf 8255152219) (lf 8781713156148537688168) (lf 8255152219) (lf 8255152219)) (lf 8658067521)) (node (node (lf 1215997190170861574) (lf 954873085050912832) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482805) (lf 129751902421006) (lf 1482805) (lf 1482805)) (lf 13134604257418583777378) (lf 3350935)) (node (node (lf 18143888236565) (lf 1071955127940530202) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570810925) (lf 107762474844186) (lf 68723570810925) (lf 68723570810925)) (lf 139654017630382) (lf 3539325)) (node (node (lf 106113677893785) (lf 8560172030501967134728) (lf 106113677893785) (lf 106113677893785)) (node (lf 1468229558381068294) (lf 8560289146082511536176) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 13872528070710259515496) (lf 13423296570))) (node (node (node (lf 10000375941) (lf 8412670146501176623132) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 1071977666989375580) (lf 11879686285) (lf 11879686285)) (lf 139103322218653) (lf 3162371)) (node (node (lf 99516339658901) (lf 806229004821676040) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466519) (lf 8191075026037589147668) (lf 1466519) (lf 1466519)) (lf 128108608643271) (lf 3293515)) (node (node (lf 121506572230805) (lf 990900781685899334) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 8707854079378573721626) (lf 4228341791) (lf 4228341791)) (lf 7315529777) (lf 105563585773596)) (node (node (lf 15369314467) (lf 936826797214531598) (lf 15369314467) (lf 15369314467)) (node (lf 936859236700815496) (lf 114362363281476) (lf 936859236700815496) (lf 936859236700815496)) (lf 16980598971) (lf 123159530176596))) (node (node (node (lf 13355786375) (lf 9372080982320913285148) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 8781316789903305113614) (lf 7449468943) (lf 7449468943)) (lf 12913288357932669026334) (lf 3195157)) (node (node (lf 10671546515) (lf 135804451127388) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 8707745989688981749780) (lf 12416622761) (lf 12416622761)) (lf 8121032745) (lf 3293533)) (node (node (lf 1302559) (lf 936825697434468360) (lf 1302559) (lf 1302559)) (node (lf 70922862567457) (lf 127554087092256) (lf 70922862567457) (lf 70922862567457)) (lf 2056403) (lf 123155906297886)) (node (node (lf 1026919682362589316) (lf 10335911962) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1958111) (lf 120959567364166) (lf 1958111) (lf 1958111)) (lf 141304224522429) (lf 7822131141761518780444))) (node (node (node (lf 756688309476966532) (lf 7084333445201925619756) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11215908654132681343016) (lf 8191147080333092323342) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 123710025212065) (lf 3424553)) (node (node (lf 828750302635278472) (lf 806229005626982420) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 8707908119275567382548) (lf 1548349) (lf 1548349)) (lf 8389501029) (lf 3457393)) (node (node (lf 8191075032088930599054) (lf 84671522357256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9445602264933595545776) (lf 8707755012281399296048) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712114357) (lf 105564659515436)) (node (node (lf 1384489) (lf 999895883695505456) (lf 1384489) (lf 1384489)) (node (lf 64327135043605) (lf 8781713142954398154832) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106302) (lf 6862963500321660567580)))) (node (node (node (node (lf 1204359) (lf 7822257242551085383708) (lf 1204359) (lf 1204359)) (node (lf 7181131811) (lf 1044949472155336784) (lf 7181131811) (lf 7181131811)) (lf 1810525) (lf 141304359002361)) (node (node (lf 10403094675) (lf 9372062987713613070400) (lf 10403094675) (lf 10403094675)) (node (lf 12685058197) (lf 8781641049076476379150) (lf 12685058197) (lf 12685058197)) (lf 134706081112293) (lf 3178821)) (node (node (lf 51129237069845) (lf 882802291974373424) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 108861986488346) (lf 139101174472891) (lf 139101174472891)) (lf 7449976881) (lf 3473791)) (node (node (lf 864779649745649816) (lf 8781587002582412951560) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1035945575462789254) (lf 8781695110963702595632) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13872528070710259417144) (lf 136351925076026))) (node (node (node (lf 13221666949) (lf 8265105201110486532124) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1153043559793819742) (lf 130304007577741) (lf 130304007577741)) (lf 1135030266232471708) (lf 3178761)) (node (node (lf 117110136348821) (lf 12013600776) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368215) (lf 7674638249566820237332) (lf 1368215) (lf 1368215)) (lf 9076843046387410583718) (lf 3244369)) (node (node (lf 88521223348365) (lf 14765416540) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575611) (lf 8781695098869074690074) (lf 12953575611) (lf 12953575611)) (lf 8657707057) (lf 125354795368476)) (node (node (lf 12148121769) (lf 1071934786035892238) (lf 12148121769) (lf 12148121769)) (node (lf 1044949476249731208) (lf 120959433146436) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 70926889361469) (lf 136354475212896))) (node (node (node (lf 13356032135) (lf 9371720695450234617886) (lf 13356032135) (lf 13356032135)) (node (lf 855780697969049742) (lf 84671925010446) (lf 855780697969049742) (lf 855780697969049742)) (lf 1843297) (lf 3162395)) (node (node (lf 31338296188937) (lf 129751768293484) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 8191291198819703324692) (lf 12953526425) (lf 12953526425)) (lf 136904835670185) (lf 3490145)) (node (node (lf 18144022421519) (lf 1071933686255829000) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115691323553) (lf 8781641058972081029152) (lf 106115691323553) (lf 106115691323553)) (lf 2007157) (lf 95668786282536)) (node (node (lf 3154452519) (lf 1071941383105658906) (lf 3154452519) (lf 3154452519)) (node (lf 1712209) (lf 120960238452816) (lf 1712209) (lf 1712209)) (lf 9445872513900345000124) (lf 9297870667660967264284))) (node (node (node (lf 900812294652502150) (lf 7084387488397454164012) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318457409704) (lf 8560136005003482988558) (lf 97318457409704) (lf 97318457409704)) (lf 141302345375905) (lf 3326251)) (node (node (lf 10404224882845128286226) (lf 891811142442729492) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 7305703371390492999706) (lf 68723839311931) (lf 68723839311931)) (lf 16913375460) (lf 3375481)) (node (node (lf 8191210140077751713934) (lf 7674566185375712411656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 8191291214212866113584) (lf 565315) (lf 565315)) (lf 16443547861) (lf 102266258800686)) (node (node (lf 89464347826477860678582280) (lf 990895281510514748) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 134705007206597) (lf 130856648556636) (lf 134705007206597) (lf 134705007206597)) (lf 2105473) (lf 8264916049926136627228)))) (node (node (node (node (lf 1089541) (lf 9297996768450533867548) (lf 1089541) (lf 1089541)) (node (lf 1342130966965354530) (lf 14899314782) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 68725987057693) (lf 141304224751841)) (node (node (lf 14161240211) (lf 1117018065336205412) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 8781713106670514438158) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15638241477) (lf 3342661)) (node (node (lf 51131384602653) (lf 891816092325429308) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472885) (lf 8707800036183045177370) (lf 139101174472885) (lf 139101174472885)) (lf 8657952849) (lf 95667712540696)) (node (node (lf 1008911880453062808) (lf 129751499767816) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 128107132035271) (lf 108864268189756) (lf 128107132035271) (lf 128107132035271)) (lf 1153058410315284664) (lf 123158187999296))) (node (node (node (lf 1543577607) (lf 9298167905236374257692) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884109) (lf 1153052355886841966) (lf 130304812884109) (lf 130304812884109)) (lf 53332690034775) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 98416626597914) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 8560081965106489327636) (lf 1515577) (lf 1515577)) (lf 7047274597) (lf 3408215)) (node (node (lf 121508719763613) (lf 1112511168515915868) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 8781442900588476366880) (lf 12819325103) (lf 12819325103)) (lf 111830139851395718072385586) (lf 139648446742556)) (node (node (lf 15369314437) (lf 9933258772) (lf 15369314437) (lf 15369314437)) (node (lf 181426532859970) (lf 8560289157077627813956) (lf 181426532859970) (lf 181426532859970)) (lf 114852675792889672658419772) (lf 136354743648356))) (node (node (node (lf 1188972292462395396) (lf 7822257249148155150376) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 8781343811501069385742) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 70925010329681) (lf 3326235)) (node (node (lf 88520954912905) (lf 693632411363393550) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 120956211920916) (lf 16711622809) (lf 16711622809)) (lf 1117020815994978472) (lf 3359079)) (node (node (lf 86441664369572614550798358) (lf 8781289765007005958152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557105825) (lf 107763951239216) (lf 106115557105825) (lf 106115557105825)) (lf 8121131061) (lf 123156577386536)) (node (node (lf 11342766215) (lf 10738565152) (lf 11342766215) (lf 11342766215)) (node (lf 5839167571) (lf 130855843250256) (lf 5839167571) (lf 5839167571)) (lf 70927023726687) (lf 900812294920142876))) (node (node (node (lf 11543879812) (lf 9371954890327439704108) (lf 11543879812) (lf 11543879812)) (node (lf 434227) (lf 8707745986390446866446) (lf 434227) (lf 434227)) (lf 1153045214564843680) (lf 3522869)) (node (node (lf 10404369013426501148690) (lf 1112518860265586708) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064438813) (lf 8191147086930162090010) (lf 33539064438813) (lf 33539064438813)) (lf 138554371768492) (lf 3473785)) (node (node (lf 10625756950164884652056) (lf 8117360100739585015816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1459221259480481796) (lf 122057602613296) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1040503) (lf 123156980039726)) (node (node (lf 97318121824393) (lf 13154484292) (lf 97318121824393) (lf 97318121824393)) (node (lf 1098995421161226388) (lf 140752387571806) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023841345) (lf 9371720694350722990108))))))
set_option maxRecDepth 524288 in
private def p19005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x331e025806e998b19dc3584cc3840a09f2660c03d186112b60d484ac9977048c6414ca5842209ea64bc40b0d6131760d3801c98330ef4213470b87da0e02384c02d009e0e740394705881618c2381c41119491bd625482908de300ac101806e87f300dc1fc83888dbb00f404446db997601ba256c493095a121a34ac4e3048a08722f2c5b106860baa106c003011107fe0ff820d0579178e2c08c5c837316040dc44ab8b0212aa1bec37706f90e061bb838086ff0ddc1bf44038b06100a2c9c583183115f62be85928b2f15f42cb45918afa16422cac57d0b2915fe2bf85e28bc315fc2f2438f8afe1782148c379071d09fe13f8290852709fc149438d86f20e32347c289192d1a2634a86888d1b1a3c34646778d1e19da32fc68f0cbd194e34786528c971a3c32546a78e0a1a9a007c705001d1abe37886dc8a7f1c2c29f46ad8e161c22355c70b0db51a9637a86a48c631c0c318462f8e0618ba1dfc6ad077d1aa635583be8d4f1aa41df46838d5e0efa318c6a7077d0a7e341829e801f18c4007462f8c5e003a65fc12500f90e1e016838685cb161417245fb866a17ea12ec58704b9317e2c48c5e987b161461e45a38b0a168a61fc589187d17b62c385ec8beb161c2fa45ef8b0e17ba2d0c5850b4116762c2859c8b3716142cd45f38b0e17ca050c28d01410a6e143829a896f162425b44bb8b1212ea259c589096530562c48c14896b162425a44b98b1212e2609c58b182510262c58408894b1a6431c43f780720fdc2528388997b0ed41c34cbb86ca012a335c0350399012e025866a99730d5c12a827a996f129c26d466b809a0af2164c2c90cd5315e62b81f4996b04f464a463f8d1e18fa03cc21100ef01dc0088078996716ec21341d384120af20e5c1d3002a072a658c6330cb91a1614f86950d091966382865898c70614364cc630d9132be26f84dd090612ea656c6650309276e4ed89c9022627da375c039070d0d461a88bac8d9b1b34375869c945328a408c89d299570a8c12c49e1867632ac0ba49d185ae329c07349c7938e044408f89d0938f278408c89c699570a9c1b64ca98cce05f237ec01300360732371c6fd0dc51bce07e8009043d14fe379853e803300640e6464f875231e2031cc890d69018631c87050c9d0006031800100c1329e159836c989b03246264ca5812a03f232bc6570e061a5a360c6fd0d810bae14482ea9947195c38186629943061435d86698d1e19a21f0c58b07c1327e1a68180993b04e421a4c9b827a323264cc0d30175325e2d782ea992b009c03e4c938256025c05c468b8e0a1a2a648c45b084d323e06f8070991b00c403e4c8b874e31e2333c6eb0ccd322638286c8880f162c2034c87823e109a642c033093e0e1a641c0970209320609e807c98ff04fc0cf465b8dd6196a1b4c35b06d20af263ec28d0516007236acbf108ce2d3233dc6d50cf531ee35d83d898f300dc1fc838498bb07640dc45f18b0e0d0c62e43198b0e17c2174c28906320a6c17480350362025c00e45fb8b4e15fc2fd85090bc131de14380af05a20a6a63ac05d0c831904381863698e70a9c15181768d631ac41df4c718d321ad2388c33d06dd167e2c2859e8c771bd431d46ff8dfe1c42374c7050dd130b62c28c2c85cb0b7c6164281850203d41724c6f85020b92389c2a7054605b2348c6910e261c42636c41502ba03e234cc7050d3131ae2e9843887c30f842034c5b8d4a1bd432246878e261a1a248c4910aa90b762c282dd18b51a062c28c5a8cd707d414f86810cd519fe09089d08c6b18d433f4c698b0e16b42f64c67850e0c7c166857505351bfe38986f68df71bf437d467d860a19f2338c6710de21bfa632c287059a0a6a33ec2cb0afa09fc2af8595052205ce33e86f882df05bc159817298c71c1433246e58aea175a361c6c30de21b92630c5850ade0b4c2ce46558cfa195262fc483096d19f6385867c98bb16c42f846938d2619be37e866e8dbf1c4c36f4c5b8ad21672377c6f10ddd31662a882bc98af1b7c389866a84bb16b42f7425b84b60ac412e4c55818e03b2328c6eb0ca1177614482eb0a960af22ecc5dd0a861762176c2890b5e0bb2202c58b019a0f842024c5385120ba2620c58518810dd62c481e5090a12d2078c5430a9e0ff2074c0f1054e03a21b9c37505460dca219c5cb0c5a10cc16e856d0b41314609e82db806601f2109c2db042504de09b8c4e816302c4627c02f00f9313616b818901dd0d9e1b383590579312e11e803100fd1a6e37a869a85ab0b541098c4985620dba623c02f028601f22d1c2d90b4531160198386880316142004c43806601fa200c2dd0b450fee1fd85470801310616f85a0987f07a424184b4987b15ac2cd4c3b86ee1234011837e987308bc03f4c378dd61b3261ac1530ceb011c04446338c6619d236cc6d9043519ce38286729867011c618c24901151b6636c8672985f010c02f4c2d8ad2167a615c21100e51afe201853f0d7e1c2c37946a18e061a82340c7130d0130a61018072984f03540bf4c25808e022a611c20b00e530863818640983f037415e4c1d8e06195a60dc6590db31c1432146d78db21b5a60cc3df080507862c481e1057906be0d781bf0039305e16b818f01d521b625f84cb10d930560f084b49827033420241b9890212aa0d5c1ab037200722c7c57d0b1d) (ReplayFast.packedGroup 6 0x37b60958c4e9bd300c46f44deb806208e403f4de98472020a613c11d184d362e2728d8a9bcf013c0394cd1808e1bd2022c04502ae022202eccd100b90066008801898ff120c259419d81a6115c0ce465d804e01fa1ddc35f18fd0ee61dc800b077603f4171865d0c66087a07ec2e3023203f26f2c1331929378e04d81610209378609d807a9bbf07ec0d381c89bbb09140454ddb840609f26ecc4a1092a155263ac24f18e9375e1db83c10765375616880b501d930be01186b50d661adc34c86a10c7630bc1bf4dd3893608f427d4dd189c608a417183bf0d06196c31980fd001219526e7c23f01013736208811301f132ce08f845d081632ca6e5c02306f9086e10d81b89b93010c1484dc7893613e2692c0c50b25015602a8d249b8b04cc21a4dc3879e12ea6e0c033071136fe01e8d639ac601726dec1f50b2b19c42ca4d1d8d720f62450c03d0dba19046dd488385ae0dc243bc0cd080d21d615982a301dd21ce0848d1d0209006e00d81ce90cf0bcc3c24865805a0e223f8c15d0db91fb609e8080861b15742be430b828a020a183c03907110bfe185830d05fe220a17dc30705ea1fb417887f085eb0c1c17a82fb10e921664508867098621923f7c03d19a2017a252c15d05c62162183c7ef10e60c1c43b40cb804612946dd40c78196031c00e4dbb8046017263ac03d18ea022a6dcc4cf0ec1253609f85cf086d0ca632d86b884cf00f4023894c83ef0ca413381d703ed36de023808e9b6b00941be4d438abe350a31ac6350e1d36ce34387069143133c26288a09b6300f402f4c6d806a02e244fcc1b18d9218e43184cb099e227a431c8670992218a6d7c4e10c6136b610680f89b57359c35a8da98d3233aa6d3c34d04dd369620586a69b47011c1484da1986e10aa6cfc0271a6d36760a28d9b846602026cccc1d01ed09e61af82789b2f011c1c640a98e0602a417e842899a710446694d958d9a10a2346c68d0da1364e32f86d09b230b8c3588677043903860708365033d363e1be86cd08491956271821e8c9b010c1c6429381aa043c04a80a70c9a308469941f7858e07da06cc2930caa03626c6c55b0b1d1a4e15b84b683c7007463e81e3057907de0fb869306a5362e123821c9b1304f421a4d87864631da6c2c5ad063132462058c909b07057420a8d590111358601c8d609acb0de46b24d81868e17d269cc5b509f91bb6142800e8dc704cc04046c1806230e229ec5390dda100e37186c1095614f4201421b8346076c10d41a5834a068c247440d8086102c206466d9a72320a247c1f50cda123a20cc41906f91aae09484348cdb1aac3364d7f805e050c0414d11804234426bec12b190535ee019849f040a0e2411781cb016e020a6b1cd6307b1343609e8d0c99a3334431b4d798246059c6414d778b0a13626bacc67039535ce24c84fa9a03172c68045018b9614021f9c3f30aa935c62338d6f82a635b66b483d89ad7192c35d4d698d66308436e4d6788ce0f626b2c6f509c21aa26b1c63f0d7530be61782909ac3128c65e4d5f8d4a1ada031c0630855357620886a69973025465c4c2f898230ba33ccc210cf1352e0028d4a9ab70b4407540878c6619240434d598c961ac20b5c16b1905355e67180fc9aab0e6c6424c45876a31126a9c63f00bd352632c86731a9203e235fc4e30c611aa635286a8881f008c1be8c9900b91036207840d00460e3402e80c30d7d32661f38c988d7f0df41bf838d05220fac24086be9aa3138c3534d09875234226a7c25b10093536124808c9a97138c113821a9a37042468d81049a8b35141be4d498012086a03ec13300f9351e1f68ceb1a8b1b3466f4d43858a16426a0c24f184934fe15b82589a7b1a7434f86510c7e34ee053800300b916c621a83e706f90fc604a83f0868716c41a185ee9a730d040844ceb804a33aa69bc23700fd336602180210dea33646884d35804200f468886371842348a699c1530db934c612980929a5f0b4414d4d2d805601246144cdf88ba337a695c12f0d7b025c08446af836a00721f8c155082a03e21efc3df09020fc424786af0d7934a6651817e999f10440a98ccf01f11b16071804a8d0b035c34286c49a4f05fc33386469a4b015c15e4d2382a60222690c095014d347e0ad80889a3b0d041754d1b86821a3a68cc4a319e5345e25183f89a2b0b440774d13807a0172688c0d500b9343e11e80809a1b08dc0404d0b8b9630b267ac56f19e9342624c838699ab00ac66a4d0782ba0232682c1ad0039340e05c857b0175340623a843899ff172c27e4cfd89ca18c267dc4e50d4d33e6244837e99ef07bc02f44af835212bc2434cf585a6167a335c66b05351b8637086ab091d33ce11884fa99e305740444cef98423392038c02d00e133b62e584f699d70fb41be46db84621b6a674c03909460e2224bc3430b6217d2248c4970921339e24184b499cb09146124ce38cb60efa670c48909f532e620a86b10cbe03e236dc02b040609dc65c827d04a2307c36d4cdf8816109260fc0e5183d337624d84fa99b715cc2eb4cd98d4218da66bc031045e01ea66ac20b00dd01c61ce804f00e1334e04a811701f1033e06780d1003933466108088999f196c32380888db31b640474ccd8d2e10443184ccb848a3324321808a999319cc27182450d4e003410d44a5894a0dfa662ccc50435)) (q (ReplayFast.packedGroup 6 0x18ae2c285870c55397e72f819e9cc3375c7214e5f8192066a72ecbd707da2b4a721c47707b918a634785e50c51379e1d18de69c3308b413e4de1879e2fc26c9c2550bd2143a6c5c0951cc5078e0f381e2826b04d421c4d4588ba386269ec129020d06661b1812703310c5e19b83170d1d2f8e09c8436817b0a1c05e46838dfe0e3a166c2cd05791866018861880ff1a0c72e807f1cca2c640b1c163197d1a0e73280311cba2dcc1e98e5d00fe399430c8ba11cc232041bb86830822046469e468386ee2f9c270822b05c6362c3198683082a0f445f14d3d9ba22e82669cc991b26334a66ac3e71b951b3667586cd1931058e0098163024a041264cc41107da045c21247cb8a5e315a103cd51040d186611c8de08897162c2c38454840f1ad470e41838c3609720becd2f053615d421b40e580560394103407f80fe39747328b73168e0f444ca8bdd03062f640be810117420d34011844b005e2f5c58c811f18c6025c0958c991a89112e0aa8e3f17ad060e623817d99aa03a47218ba117b20d3469f802306ee34f431c86370c7a1a64333837d07ce05f458c81331b8a10ec22b847f0c32188c0c187cb09c6112c318417d82aa05f269ecd3d079a2f2a721cdf119a907c608881f11947328c72b4c6388ba32cc08f8c629b43115c6e2417d822205f266acbd719aa2b4a69fc0d515a534f60218d1115a510361bb86a1081a18c266ac02301aa33ac1f6811d1a7932ae19e85f28d1b1a341894c578a2a2e12370c40b1aa1130626081d901ae315a2c9c2430a1d086e2c986c304351af667583ed023a368434e448782aa105422742bb822207c61718dde835306a424341ab83e2024a0b4c111030904060188e5e81c704ac35e409389021b8425540918a46289203fc09101c60f4c15c82b505520aec12c80270092325404983d100fe05c40958101035603ac03740e3919a024672e8b731cba39847328e6907a60ddc0718d3f0092335465580eb07a2024464a8deb1afa04347358ba081c72d1c6f58ba1004e39a40248cd501260f4464a8e4318fa04341e9837701c605a4735c51716422fa4733c4151ba1038e06482bd02e2038c6f28e669cd30f4c294851717d5390e15b82b1034e390a733cbd915a6351c5eb429581c60a52732ce5d142139865ee8e5d9cc2397269fc2b31a7d32e62708cb89cc7105462e4e618a5e14541e98b8499570a946554e5f8472396272ecb8307a6148c6024e5b8a362e6272cc14100f531b629789ea852b0a546364e5782aa327a72ac41102323742729c5230a6a303a728c53518011b5623086d4993f044464f4e4f8822044c21241fd8d8e32ca0e9c1fd03a5026e04d810a9c9b046c0c24e4b844a04441718d8b1962377a724c41519c60fc2723c1111ba1391614b80ea893b12742aa4e4382e2040400e4e4186760db271fc11f08ba32cc3648c9e88d311a471ec34f03011abe0e386ae9c77072c633827c9c73080414a81ca8f7b1ef426187be8caf33ac32b8cd29c6308d471a4dfb846a37ea4d1c9a10a3e268a617c043185d38067188e1099fb102c67e4df780861bd258ec41108162c726efc41502aa03ea192c28705120c926bbc28d05120422103c20700dd34b604b810a999f16246bb4cc986f60f1c1e68cdd075a34b2638ccbd0d650b0e1bf8c711c39036616180d89857044c66743b9844e332217fc2251bed0bd617f82f4858b0eac6154173858a05ca07ec41101f9003600683b8852700841494cdd8462337234ac2270d291c2e012870a8abf0cec2af494d8056377a198c3311c011c0e23a894c8bc7045c38144c18982178a05bc31d016d0b9630f82e49b0f15d46c34e3789ca087a71ac5d309fd38ce1af827c984700ac611466b8cd6072a2b5c04f074215aa718cc7106fd38be09484389c5b093c0464e05841601da282c5050115103e04b8035081d380e0158e04982b0eac03c82111c060f72268c48309a23052715c46f086938a601980829c4f04bc6414387873a0e1a712c3a7070d37e60218dba9a8f04746a34c8f8052323a614c0471bf230ca2b5c02b185112ee2cf85450ad612ec26d4e23805a0ea46154e219c220ca41f84d4b8d66308435a8673048a352c6ee4e1f8156007270ec45907b1386e01e8d1e9c33102c2134d4383e6350c61d43f1821e0fc269dc23d09fd194e233802307da035408e8c7b0c7e194c69d416b825605aa690c10f1a4115b62b6859a9c2f0e94375c49f0dd532f61bc8704806f00dc65e4d1d884a30dc68e4e15805a0e741c24d699ad2359a709c6970d3e308431f808b04d2017a708c46107b1355e083810b012e05326a9c02f010533e667c84fa9a87354c34f455f8312220a259c3c9079e12ca0b9c55f02e6350a62ec2e309ca355a4edc0970205015e02b8c5c8b8316a42e049c7938e276a707c4451a4934be2bd80b51a5d383616585908b2f0b2c26785969bff0cc46ff46918d2217822bec70d0df615f22afc55f04fd382e31082d91859382605780ea9c0f02bc0a34e0584060732701c19504f90d161a285f29c0316ac2bf4dff8b56111c2bf4c658ade31926fec33b06e10b4e169829a98cb0b4c2d040b78af602dc632466f8cde07d26fdc5d309f91c4616c861d0e2131062b68c409bf3316c37a4df788220b8c07e8cb11b1537d66728b649be7009c6f04df1828a37a26f7c1330105) (ReplayFast.packedGroup 6 0xb8c3904719846e367c0e880d50e322354470803d19c2032a38cc65301aa008c476805d029e22ea0e4c7190062020c0e487ef11f6235447747ef9afe04ac48541c98e3200c4011828b050e1fbc6bf81c911d91fbe011828b050e23740e4c1530fde07bc0e4471985120a344578083005e23746b48d71029e040c38c48af88ce008c08688af0e3210446c783e71ae223740178141017a239c0698d670d6a1adc32c863b01fa000c6dd48af85120a3409588dd1ad222ae0a7810a8e33119c01188e111de359c6df802f0d6a034c34c8cd50179074645581d1117236ac6b388ad0d6a1acc01786591842020c0ce812b115d07466bf88ad004a0c94458811b05160a1c0188d0f03a204cc24488af06fe054c04a82e31b321a5a156cd9f046e0ab447488b3007a1c6436e8d690c8a24a431d8d7f1a2223d238cc289051a053c0a9810b12050ab66cf88b711d60ab41578d9f006631f402c803b046e38a438c86dd1a66022c0a788b50c761adc6b388bb0266093c1e5890e91770a24146810b121522d60198c7d007608dc7148d1111f204ac4834719806631f401d8645184218ec3598d111ace24dc0a188f882e3080c73540539226246402983d302e10e5e018801c82e305c41e8894282e30f341eb803707a224c2029c91907ae0aac157843d00a605c41cb88cb07a60f3445a8c470e3205544878037120922d64a08037125d1c661e688b500920a8415780e70e3a035445e4397925a0f5c2058719072e0e2c4644397805e0f4c1e68d3719620e5c4828933123e08a47434397855a0aac15082af06f200dc4a389271c8e0e5a45ac049117600dc45a47198d821c6245ec901006e23da38ccc59055a0aac15082af0cb222fc1f888bc80a7246402482a1055e235c49b8e1d0d6a1adc31d805301ce26a438c88bd1a22010c4c447199352312c644840b11e61c6401988da91e7102c15682ab05420abc1bb8d471aa223f238cc8f51256035438c8d5091b70ab415582a1055e0b6c63e81310076344447e8cb311e5014e48c80531bda23261eb88c9006e0f4c46d405385160a34029801d005e232a4d4c049116d26261e688c8925b0f3449648d79aee04cc46548d5826635da460c7930f120bc43cf46eb847e020a192c1450ba608fc1924323846a081424d8dc70646072a215c11f08550e6e1cd86ea8ddb2f6422e8bd6881b149c51041a58d82277c01bc1a51d2200dc206802f1a6e32c46238379009214544c489a509ca047c376822300f604ac4b982e319c60f444d446ed805e34dc02484e5188e269465889890dda25cc20882e30d62317433b80091c6d1bb60958cd6881b00dc72c41a59d1a00de36081a51d220e2c024840d19ba00da206ccc9142106960d289fe806f128c01b43b598f20fe424f83b4834b1b044608a110a36139413088d509d22874011804306f2359c35a86b30d6e1a64350863b1b960dfc6e48df900be0fac2c080d7081a069437648d589ca235c6b386b50d661adc34c863b0a2a235246bc5151459235646a88d70819230674888c11422146c1bd838b009233241d78a21040a371c24d84df1c72342a460ce951181338e20a8ce31bbd3a5628a8a109d231b04748417d85a205f2748ca111d223a4e28d8a209d2338ec6644e8382aa0fc420a8e829d1b01244a84e5980922652227c155089d35960218d648443002411041f5859607d2215c5bb0855388e67e86c71a89012672c80490a363a32460c2311445012646086c10092388c5104e8f98962ee2746c3c70d822842460c8c11d171b044ff4e8982560b6a743c411001a391a742c42f09f921962448864819b03342044e5987a61b045124cc98a2a288a658c2331cb1230636083d3144a0f1c36088c091ff32c407b48c19422145446048fd91fe23f415e48c19992288a45fc8c1117e0af2735c02b1cd53a0e32c86d3089d3a062988a3e9cff27e408889e29cfb0dac23a819e98b31ad470841278216041409382ea826b173c09a472f8a96316216bc2d701d502ee1fa809901750ef639786070e7d03ee07b80fb00120ef410f4c99879e2fea32bc3ed17e9083615280ec840308040fc82bc833b054c1068dcc814f33ac34e8c370ca20fb432b80951932053c0ce80a695d313dc17284de955b2ab42358ae89c7708c471d43ff813e0ffa71dc205093638ec6e34e7b84ea39e61528e78991f0f045e940a58d3202941be43a1809e0e846474e798546097a73bc0970246042273ac2b904bd38ce10882351c6539ce6eb83dc9c5704e47154c918b6e32421a0cd2b1c4e0d047394a5582aa2952739ce310d1e13da65bc489196d39c619b827a89770f747368471078a12ec6574e6f812e048c05c4e0f82a63732362c4891c011b0e0ad8674805300a403986c500ed164e735827704fa0ce41b3888284ab129c2c941b99b46365c33a8c2503b606e43618e0e84a3094412a40bd851a02f2096c12d190539b62c4858509b939ae143828b0391095612a82bc843730942838da2808b011c6d18d971a82011468f821a9cd3027c2aa435d86ba09ea166c287059905ee0bd83d886c308b40e5827506c233d26dec2e30caa002407b4911859636f21cbc90f12220af21a4c04f072d05960b28348999b33346754e6588e610e202ec03d00b9398e06f80788ae710d421c85730baa153c1ff4c9d88e6327270cc35f1c31))) (q (q (ReplayFast.packedGroup 6 0x24ea2c9c04901dd12fe168828706b20a6c0148d14802b12f46328014897320a440a83010fe50b3e16784cf09861f92167c7e7098a21220b6c33b02d90af62c5844b0fa224e2128c067097108ce2c3833d05990786168829b0a820a1c2af818906ce069c15e40158466078413b8015038636e4128423384a207840f4823284a3078416781e904a21c5a0f4c3390b1207a41664251859e078425e82d1050e09443b28393898a1f02128c58904a230fa167c1ff0f2e0b3c1c984bf0ee905b6084816c8a4b0cec1ab89db138d12fe10a878089730654077439383c2005425e81b1038608c442188630e2e12fc0f288b300ce0e4c25c83d300b112fe00a81ff111a0b4463388a906062ea42928bad06d603aa167c01518ee15e43df41e1840634540de801505a20a1c1ab81e10f79005625e81ff1a5e0b441438489002a09cc10181f90b2606541ab8189031e0dac0f082cf0e5e112c18c84bf0b16150443684c910d121b618383b290d312f41e083b7114e33a42ea4593802a080c68a4015891234bc183886d091212f400a81b10e2e164c45981e500ce0e4c02c83c70761164e4348d5a802b21a42c98015006a0af22c9c489039a069c43488bd11060ad42c948c9815e305a45ec489050e0d9c2c487168cff19fc4dc8119138119fe08a867e91770b44143829b01da150460f81a71c05229e3e188a70f2e1edc3e283030bfa2eb2453c4550fa21fec40e8301174921b63d484cd0eb921a60c7818906ae12240ff82d10e2e162416681e9034e07ac13b81c103ca007408388398536151c05044bf897e1e9a3ecc819103a180c41047d3908a206c18087f883cb07943e947178e2e21b443488a68fa707ac45941ff866e0b4414387d90fa60bac2a581ff00963132338c421083e1eba2b0c1f50ab219c2285c56109de142c04941ff85a20cdc1758543053607fc45946718ce2163a19ac2cb066920de0f388b28fb322ec63b47d3917a0cdc6418c528fa31f443e98837089a21023e9c447088a20e23e8c7d30fa2110c3ec48bd85a20cdc14d88bb8a860baa45cc8b70e6a106c39948b78e7a1ec420e87b8916b22d45b3851516b922d62978517176917762838092857b0b4414d80e70af2380a0ffc1a70bb9077e1688287057a07fc10681dd83be0774459c0b31c3d108e205845907da33ac34b869d197a30dc276842280e30f2403848b189ca360a457c64b1c3501760ad805c915b166c61e856909ed1c660a98c2b0112002c38c86428d23056c6a645e18d2e1a6c61086a10d6e164633a8d97088a0f621a9c69106a502b60568c54866b142430083350b221bfc2f0486b86ee33f2053c117014d018e23380631acd1ba632c86731b790bd664486e905e921a6262886a8e2f133c26184c910d11bbe377871691572eb41718b38867f314c19f8e7090ab050442a487f8046350a43ec19d1acd21ee33a8d6b07b1215e0218d6290ab08fc6a948539b6631ba202c4c91b190b3e14382cf05790e7630b8c6886930d2443d8855089a21fa1a4c34910a6110c42b4349888a111c43e4071809e0e74016807100e610142688348914b38446b58d1e893327d4409852f0a6a12645d44897879e2e92409c9f50d822d623c2c1550f09203e2978e528dab05e436a480d86f233ea336c0970cd918ae1188dc6886718ac21947ef844e332a0dccc210d4206e23c4c14f1af91e161f88461021e0354694476386f236ba3adc04f18450ea61d48c848eaf312c144419d8d6a067435947479952191a3a2c3ab1c85029e01280a68e43316c6cb40178026005c039471b96be2df41f68ab8817b091405e8ddc8de70d3c0c2419d8cb230840ce4485826237a217dc1e5090a12da17acc1909e50bce17d82f50de62034179880e8de70c1417c88128cf319e437988910c0e2292379c6050c2a225a33cc6130c22180444a465393ee26ec08b89c88aa315445fc845917c1154622d845f17ad15265ff8bd908ca2fc2106c2b7041912666e98ba6877f278c515811d138509ae3ad826b0ead0e5e32f86770de503e632c80f8864b184c0b942fd8462081424d81ca855f0aac49e42ad9ad63502155cc4b11950a2e1f780928513012403f42798f261e2417e87b884df049464a42338986133c3b141c9846a09e20b8c49909ed02f633c826e8077232c625803a814708f432e403b807614bc49e40538f0a1e3417e87a2807724640298913039223ac46580bd05160a34051817100760e5a0b8cc2105120a3445580888147028c48340bd817a1acc6b38936817b232c05188d5120d028e19288cb05560abc079816d02a624f405e810f012a028c233841118563734003865b183a0efc36382ac8147043c051815301e634d445c8725029208cc0b840bd927a054c2a8854905160a24143828d017a009c38d87470e8a007401d80890c861c6447d8cb10bb6194c49247199912119c08984110d4e0ab62768426817b02f447d8719115902f60a9802f0e4222e4233811308220ab433186c702fe109406983e701791c8649b871982a61b743218c89007a119c08984111856109c00584ed0d4d194e17e8752864b0aac15780f302da232c6ce832502a60a243a3432585c62482156cc21183a06720e4c1c91195074611881708393014c4898919046e367c15681d105420abc14481c90146035432980e70e3234d4476832511ce) (ReplayFast.packedGroup 6 0x17dc31186210b4a107420283bf06ce1f3c402883510621f846ff81d7059609a4267866f0e2910164208807105a20f43f1855d0a121a0c202441d8062361c0db807a880b133c7064367815e361c68785d90c42188c0f18059067607841198366877f1f34410881d088e15fc38a86fb080a165c40d81bd0fb90d9e6c3803100f6070c0db873b0aba0cd6395873f04e61c9c39b84c9066902be02c8233002a02bc1b9818f1a5e1ccc1b9818f032a1cf467a87350693106c5fc82998c1617f442640af84820a1c0f182b506d202bc6278298866320fc3eb8447109d051e40c8147107d0af639b873b099a1c9a14cc2d1050e078c15a836901d502be057814884830b44120818f1c1109ce39a8725088e1cfa12cc58f0dfe0cc2120c1ff03c60cec083405983c60cec0ff82d1021a01640ca824113b603aa120cd2f002a01640ca83730c4609040f1810d192a21d2120c10d0875016608681e3067607fc69780590482276c3e08241021a313a120cd5b00b304340f1833b03fe01640fcc107021a05f4646865283eb043433888b683db2e840908119154501660ff823303c2078c19d835b03da33d406f810d13b634bc0fa83d108aa016412081f904ae1b942a783c9080d095e0868799116e03d459141f9883e07e418187970c162fe20fcc41f175a2c2430580f50f2d016605580b30792016400e81b103f107d608689db04ae04dc0fa425783ce304c2a3854f0bae095c3c987af0e9e1ee407a842106062c2212bc241088e1e6c3e380f506062c1a120c74b0ea21d5420e860317f1079e25f81e70eaa110c3a641f594522e920f6c10d09bd079e22284470f69078e168801506da0b342a0829b03fe06240c789db032a0dbc1198d2f057a248c2a0829b1212112c08c81e303ce313c3f341e78b16311c21b85cb11b2230c120822b0691078e4688c47127d078600a833904ae0f4c12c41df8672079c16641b585a202ac41c416d8aa215220a3c3010fed0286301884e80af17e442040299ce60eda00ac1ed0b1a028405580b3028e0784014801504c234bc1688057036a070c0de801d04a2019c0778c4d06ae07d405580b303ce077c11982bc80af07b42c680a10166051c66b81e1005200541308d2f05a20a1c02b81e304e605b419c81f484e706b445941e380ce0064077835703c5015e2c680ab01660b4413981b1077e007403380ef00ae0d5c1664057815602cc02b81e509b221b20f6c0a1053202cc01482d1050e152c2c28c6509aa135c2cf84d306d60d9c07781a7039a019c13881ec8a97051c0f0873a877f333c49d41e3840a24ec100416d839a233416640a185a203b40b682d10536151c0508579005201ac03380eb06ae22ec0d8801c828f05b40c780af0d82051a0b6c1ff05a2078c05580af13b606242c9816c83c70b4407581ff0312063c08341e1802a07fc1688287021a19fc2a581e30cd61e0414d81e10b0e0efc2a0857906ae08042af47818fca078a335c10d19ad078e0868cd70cd5077e16882cd03be078c13b466b802a152c2928195021a34bc21a85d593aa27e408c8a2a8b0f0b440be819501d5157e37e8102839b069c0e6454b840a043401481ff05a219ac2bc81b509aa126c14d87b30a96161c3c085d50bb6189c2af89db19ae1f9e15c82b5119e22fc08c88c48bab0b44102866b036a15e414d87b30f02152c055849b021a00a469784370baa0dac3f386ae8f670b44102866b0af20a6c0da87b28f7b044c52947b38cfe09dc19c8837059919ae33f82d1050e333c3d984d90ade19ac67a81a706cd1ece3de867f821a34bc3d9819519ae10d40e181ff002a1ecc1ab818906d61fd4139865319ea205c33f8119119e2054515467f85a2275433f88be902f005446289f9102b0b3433fc1e509b1194e33f86528feb043408347e780ce03ba3d9c10d1a5e1ecc3f38cd7087710ec4e347e785a203ac3f2c10d03fe02ac08447b3821a07fc63380ab0212043466b81b10f6634bc3e0c435138d1ece633878180520b4412888b28b2b075c48841f58e4e1ccc395873b03ae07d4165855d0b2913764f281a513b907e63bf8793042a1dca073c7f5102e0c044194029805215bc00a829901ce137460b8cd70f0206540fc4781805215042b78299050e0b4426e80e7002a1e041ab82010f66005c07647b383fe00a414c85750ade305c697801501ce13743c0818902061f023c0cc1719ae07e61df873081cf00540ff82d109ba305c0be8cd7032a039c0248203002e05b4082878080530b44014829b06d633d463b8357015602cc00a87b30462137466b87e7034e07e40e686af03ce09da3d9c7b30fc91f9e46982cc8fcb00a41b585d905a20a6c67a84dd03fe31dc0c489db032a005469787c199ae28ac4ea89f902321cba3d9c02918ee065426fcd2f086900a6168802901dd137610284df09ba070c3de44bf8f761ecc226874e80530b4414d84bf03fe34ac63b80151a5e335c01487818a4a1cc2014c2d10f02080c01484dd0f7b07a413b47818b3e382c31284368053080c7368287038600a426f83590b3d149673f89d4897f12fc29247758936137a292c1ff18ee220c168829b19ae149439845618eea0c0440e88010ac21f723bac7db0fd61fec2b0c1d70ac11cbe41188290836209238bc815104e20ac30088aa897f0b4425f820301dd12fe00a84bf1cda)) (q (ReplayFast.packedGroup 6 0x1561688029852e03b200ac2d1005200540ee81fb01d900561688015005207fc697828700ae01642ba8c67016602ac158836d01be06240c789db034e0dbc310861b032a0ae400e805503d601940348455080e313c715854f0bb633a41e183af0eea21642ea4069989e287a032c43d019a079a02cc05705a2005401482b106da063c0c4819503fe34bc21b80590ade1c4414d89db00d2019405781f5014102be0d38836814302841818b0901ea1d0c134874081431d64134877680cb0b4400a802905620db40d3818f032a34bc21b82b903fe2d6418188b303be07ac28781f50f361ddc2848b8c80b30b4400a802905620db40c781951a5e10dc0ff805900ca1e640ff879700ae07fc3ac82d1002a00a4158836d032a07fc3c9801505a200a4158836f06da05e421085630bee075c37b86f90e021b7c35686d708da2df4168801500520ac41b785f703aa07fc267852f04d2148c2de87770a7607a4255879480cb0164168801500520ac41b6805706de17dc0c480690842158c18185a900ca1c3438386fb0d0e02bc050801505a200a4158836d03121d42057c32f050102860eb830d053a31bc07a874080d30b4400a802905620db40c4875300ae07fc00a82d100520ac41b68189031e0654697843700d2276c12b406983fe0054168802905620db40c4818f032a07e202ccd2f0f620b4400a802905620db40c781951a5e10dc3d7805705a2005401482b106de17dc1b6818f031207fc697841f00b2216c445832f01ea0c0c2d48c6f16121a244ed870f0536155c032405980ae107c168801500520ac41b785f706da06240ff8d2f0ab201641658069099a131c050857d00c9028669782d1110e22242bc81e5053501a62fb841f0ab2383437c86ad0f22019618185c080b3214442f832f01ea0c0c2d488530b81015e168801500520ac41b6818f1a5e1ccc168801500520ac41b6818f032a34bc03285b5086e016402b836f0bee05e40ff84050e6a1cec20d858f0df21c0435686d708da1cb42d485bd00cf14bc5be406580b2015c00a802903fe0b44158836d03120dbc0c781951a5e1cf430d873501de06c202cc05705a2005401482b106de0db40c781d5057207fc2b787110c420a6c0d38c6503ca22cc0ef805908761cf4395873f0e6e142c39c405989b6070c0324057897a319402b82d1002a00a4158836d031e0af202bc2d1002a00a4158836d031e15e414d84bd18ca0794167402980ae12f46328057048206d400a8059005101963ef84b910061fcc1318b5880b312f4109806900ca3412014c057048202bc1b3805900ce016412080af06ce015c43182cf097a34bc168830700520a6c2a284b5079612da014c0a100ae12f4119801505a200a412888b307220bea014c62706e6037c01440a1802a015c63380a1097a06b41098065116502860f081e300b20904057836700ae00540508067028e0cec11983350e75019e25e81bd059e317c24183cb0969015e16880570aea039c0338147848202bc1b380591a5e03be399855d0e75039e310859e80cf005402b80a100ce0904057836700b2078c19d823303fe1cd413980ef0e5902860ca862306e5019e02c8241015e0d9c39d40579a5e07fc11981e30676016412080af06ce02840e180e7028e015c40d87d5108e20bc421883b088e101412c4057828e039c12080af06ce01640f1833b046607fc69781c100ce1f640be829900ae20f20e0c55b0ace20c20d8c72d04e61cec077c2590e7d019e02c8241015e028407380ef00ce06c20bec17d109d06c605781e305a203ac1ad8a2682fb0cc441f8259109503be12080af06ce34bc21b805903c60b44077835b11722fe2033c1b106ce22cc0338730828f039c16880a103860904057836700b2078c19d82b5046634bc143856f053607040d881b70b3e0da463280ef1bce05f406687d1028d05f619d8455116621dc03385531b86136a0a3c43717e222cc033872e81cf028412080af06ce01640f181e1046600540ff819506e617dc312872b1a5e0c9c0e180e7028e211c41788430bf610141df4147864e070c073873f0bf61c5437d8d8d0e75039e40f884f1016211442585ab0a120e3c38a86fb1b19028612080af06ce01640f08233002a07fc050848902fa10741a480e7032a0dcc27c85f7042a051c27889f0828f1ffc28485fb09de1bbc29c40e79a5e039c20e8437028e085420d89ec842b207c10a87fc8693016412080af06ce0054050817d044a0d2212cc60304b10d2602c8241015e0d9c39443018e7a1cfc2fc873a82fb2d642448729044e13e45d440a1848202bc1b3805903c200540ff80a116b20c040de817d08861faa180c81b101208543fc417d844e2ea424d89f881430904057836700b2078c11981ff1a5e0b443e980e70af20a6c0be819506b62f8c0a38cf506020d240508a2682fb07fc0de8059048202bc1b3817d097210ee26a8c6482fb00541b98d2f03fe016412080af06ce039c0f0840502f90c0640e884b06021fea0bec41d0876212c3f4817d0ff910ee2fb85610876110e13487da88770c0413187dc883b200440583010fd510162ae856310950efe37f858e86cf063c70340af919202ba0bec2630b2902be0578367032a311c0be4367815e311c6ad41d785960c32057c05903c60cec19381e1046607fc69780af0aea361c68785d90bb6) (q (ReplayFast.packedGroup 6 0xa8609886ea853b0b8c57c429b80fe22d45b24247848e093c53542999bd6052206fc37901bd0a5e24984ae80b315a402c402d874e00b20c1c33d03050a4e7368cae851b047c23441d183a21b6a116c22d04ed0a1e0ae8af2850316cc248427f97420b8c586425d868e0972128c251049e091c5344273854a31220a2c2c10289086e61086a1043509b61f6829284b314d412bc523182102a608a8025015101ee095807a84671b5437641ff82c221ca0e3c537147506fe08f8c9082e7008c1614161851a027c6ec409b82c2026a00fc02b0946126c00f8e7302e505de2988b86803f007c1ed8173803e00ac251849b076d007e0df826d003e05cc30f812682e7126c13681bf0eba133c45687a8803f007c13641478b12161442c406d9b2a1c2a02cc621028d007e03681c7006a128c24d84f50ae20fec0b985850b4222b470582a7054217342e18dd9003e01645d081771cba2eba0bbc879110a0c14447405980260f0c1e0840907c9007e018803500b2128c03683fb02e6382c2b8849b0b420afc45685f7003e27fc244837f0d361adc50e825707da226444e888f0a3614d42338459065a0d4a0b9c035094601b41fd81bf09362164253817703fe05cc1198031094627fa119c06d006a007c244837f0d361adc1198adf04af146c70e8ae7079e2b82119c3ed0056122400f837f0d2e1a8403689990a3637245fb83cb179d07fe1fd8baf17ae2b4c1f6817390c2133c44d412784b21d72036c5c50ba6172c0df812700da09b442c8495094600c424d81770966095c0ff817313fa14c4504417787820f1463f4173837e049c036826d10b208cc0b985c50ba600ac018801f0026125424d8489086a12cc1f383810d2e1a8413983cb19ce0adc15882eb1a3605dc4e78a1f136212944fa4273894e25446e48a0c84db00c4131c49b144109465b38245150108ce2e5849b115a126c24a81bf0b96049c1198251085a171412b885884b3133c3d442578b12004c24a849b04ae0f941558dd884af0e54349840884a312cc61e8858846710bc09385cb0ba601640188013093608cc229846f187a04141284233885e05cc09385cb0ba601640e38031093613d42b8823305da27e41798257028e094212bc9f904ae26cc51984a513a9095e0c682f313f108ce009823284a30bb42928716846710bc2e98d1a82e7172c24d8c3d024e06fc01883d3079a31fc42c8a20824f126c251802b1bad01b62e5849b1159016602c81c7005606fc24a84a3093613d4036812707960f141d841278b5a00d4018801304a231a46c085f5092e17342e5861b021608cc0a5865305e60b3c4fc406d878601b202cc127038e06fc24a849b09ea0162093c3cf038e06fc24a849b09ea12cc1288859024e097419e817284a3185c34082a304b9049e2f5861b0b96173422885ad0062126c4fc8629024d05ce3ae87710f0e1ea433e879c824f071c01a8031002613d4179814b029a059c09340598b5a00d4018801300b20e746348d810bea125c2fb85cd0b96186c08582330296194c42c817280b30f2c02c85f70b9a17a430b850d04a105ce41382f302e62042128c8590d1e1e1c3c787a90ee20be40b940598b5a09442f8805905620a8c25b868110b21e1c3c787a90f3a1dc417c832484a336141e785ee84830dd467381ce84670ac42f484b4842b102c3f741ff8862336a0fcc34b04da09aa0fac1db0bb9036e06d801483d71c4c72041e9894613ea016c02d0709079e11d8e3483cb0a9c151817483c715d414d40a9812a10441f68ceb0d2e1a7460e8651186e02a20f0c0891ad6359a0efc3ed084a1b2c34d8ce10e1507766448d39084d075e01181d58086017c2628dc8839b11642058d1c8383350432286a519a101d602783a300e906d636089f4836304ac68741ad807a008c70941a78fe2057420a809501f303e43214189807a21fa075c03d1b62190461840c7818e03aa0bec3cf08f5051e16c859c828b1594184827e820715bc16940f598d213f2077c14518d5039e0a28dce81bf139435840b5846e13ea059c4e10d6102ae10281ca80e700f46c1406992321b04465405782760b6a02ac78b05e21e62014c03d0195005600a805500ae005418e831f087200a407a80df038e06f42bc8015050e01a405580b3009a01ca034c01500ae03d418d8df3063a0c7c0348a1c81670e0c1fd40a18bf21da202cc33d063100a60148dd5002a0c6c01480b50af60284168828700b203ac055c355183e15341fe4059805602aa014c0e705a203ac00a831d063e0654034801506be016405080290c32089c4f64029802a00a418d877080b3028402c80151ab6065418e831f0c3201a4516406d87920ec2035c07f16c9015e00a82d1016500a600a82d10052005407a835503120654077831b063a0c5418f806d00d61bf40e681030466015c16640f5802a0b4472240ef802a0b441b18e4481cf0a5c00a40a185a2005405080b3832a3912057c0270615028600a831d063e10dc6ea8015063600ac05080ab83f60732050c015063a0c7c18a8287046602840c48355183e0d8c69e80578896015a050c015063a0c7c21b82d1016a03aa02cc015063e0c6c27f40578b0a162c0f3890d128a016402b406983ea22e2032c3ed1549016602c806501ea1cd4305873c80cb1e64305879280b31d3c305875280af1cec3cb80f50ea1) (ReplayFast.packedGroup 6 0xc9e6e98a8e8357359c35b863b0d661a8435a869908ce010c18f80231b9637241bf805f07d606aa156c3d700fe2ee2148c3d3152a374c54941739ba62fd2030c0611a41024e04982ad02e60a4428a852f0d822e5a164cb631b562afa148c24b0522127c18383e70592011c1ca84670e32359c35a86b7191218ec2158515064d0cbe6bd810116b10c9e1d483811a220c9c554833b158d0c9e0808ded16150b2624f830707ce092c54484671ace1ad4644842b1bd61262148c515064e0e545dd80470e320a441058dab1ace1acc6108c2504860b24672833115850b266b386b318423094121846710f6053c02387190522082c164832f066308bc13b432f9afa2c12164c2c91acd0a46023829113262c546b38d690d6e053c31d8d111afa2b42148c467008e36ac6b3829110f6229435a86b30b02053c0ab81590d3230843508c251b2e076c14189751afa25a2193ca890a2a119c5408dab1ace293c35a8c890a5e29d466b8101051229e4208832e855b024c193824b066228f451682ad13690cc604983270496098c50e89b106620ab61568d668663011c6b386b31842377467989f2864f092c19381a506620cf460785230d822e5219ec46707ae128c63d864b067a3504546433d953a33946228d9f172d0cc6233849f0752312c6e083e71ace1ad435986b71912308431d8e4f066235041d4895d14ba010c6888e8914990cc66b386b70c7626ac54f8b3b008634440f0878915e10c9e19381a48363092c4c7895b1b5606c2193c24b18960c9c6b386b31842350454742b988ce25744c8887b1b56053c15c8d7d12cd0c9e19e8a9e8513293c0958a5e839b0cc453f41a598962fd20b9c5151449024e125817307a2024c1eb8a25034a073420583271acd073629189ee82e70f4450e809384960e3c0498d670d6a0de437086c10a5e2dfa049c38f01261b040b98289039a312c2918b94864f203435a41cd8752267c24f830707ce0ea4687810d039a266a144c17301260a246258c0e85130ea44d041738126092c1c7837907ae016c6b386b302e60a246b08cfd18190a266b386b30d820de41c68cfd0a462e420b9c05b07ae05cc6b08c0e82e70e346024093871e092c049817307ae312c1448bb882e7092c233837907ae359c359832702e633f41b4436d804638021b4c349177d0c9e1bc832719fa2f020b9c24b1ace010c35b863b1a221ad464484671a1e126c086836d02e60da46a2417386922c440958acc81270f5c0498c4b05122f22049c4671ace1ad435986b70d321a8431d83970126098418f8c4b1791024e6b386b30d421adc31d86b51912119c1eb83b11a1e043466f8d45073a158c5e38023012605ca1cec0431ace1adc31d8d1109360e7457343b180fe2f221cecd670d6a119c687836d02562caa1cbc34917850e5628a8bf68723312c605438f97ee0f5c0d2852316f90e3611e8d72870b01244d3438380fe2acc0b58af4870325d4242898a86eb312c600436d9912343c0868411084e0da62da8d3a86cf25fc6d5896086930f6435b863b0d661a8435a869900460d246e5837f07d6024a1aec52b144d0d6e32c867301f50d5603f8a8e8617044418541b980fe2a6a065c025008e344406a86390c6e032c6df8699037236d21a9c0d518e90c76023831d1a210c9e0d2807e85130a24193807e86a311840f8431b86362e1c1a78b588693010c01183d90522215c35a86b301aa1a643508dcb06fe0e342b383de868f119c2dd811f1ace018c35a83e710ca0bd2198c87d03c2053c198433d88ce2f246d5887b10fa2bc40a78d7d16750c2e61a815306150cee09882da866b0de42058d590d850cc65678d7d16250cbe2dd8c86865b035402e4169869a05a2193c1a513550c9627386a6863f010c01188571b92017c260837e85070de401188571b960a0c3428d2482e305c44a44315821a0f9c18a41b192ca21f40d88970863b086c31b4171823e018c2da8170849b1adc31d837b0086008c67b824c86370d341a84319823e1a346a243158b6a018a186c0d510ad035e06b842708220f3c6a28a5881af047c3de40938086215c6e4805f01ae12040ec80930a46123a185c6e90c850c0e12f82b7002a253204ec09d1bb10bee08681dc85e7227c67840ff848a0026171841502ba341c32186590ce6002407f42e9901a190a169c10d03bd0b2667786b2843333946b58e1c8013002410c400d801a3952107c20f06b90a16272841105c60e5c06f41a7822a069a0eac6b30d6e1a8431d81d481130084044425580863084350808b04aa3722125c24b13bd0936011805b07ae1ad435986990d420dfc6e483af196d092e360824a8183008c6a080890c8603041ec424b967a14bc5a88c4b13bd030634c84191019022601e86b30d6e308431d808b011236c4689824d0496030416441238246276a141c283050a18ba05bce29016e3702168cb7d0d822872167c143017235fa068cb61019301fc53740b9812e00bc07181050cda05d40f280c901a2340c17480b8859b216461f8862828b0c240a242cb86c618b2148c3d91abe0a420a0ca770282292a161ce1d10d61aca160c33d05b218741b842bf8cae2b92153c2a7194d0af65a880d515c90ae64b989a512f221f44ae42b188221fba154c2a9056a0dba01bc4dd143200dc50542ab95422d6408c8aba828b15940a286350b7d))))) (q (q (q (ReplayFast.packedGroup 6 0x11c2978ddd1322190c01086591aba003c10b85e282fb149c72d41718042119c186415f8a5e2ee2061c06115720184625852f15c902de0308ab880db1b041c5806d003a0544360838b00da00741eb8061049636ac6b38c2f016e14d44b08757148502de6b386b3184236ac030887d184a0914550406d8d8201b406180b70a5e2bf205bc5150a5e2e3403083cf02f901b6061817906f2057c67585270d2e1a6c61086a10d6e14ac28a852f00da387405b80c5045e2cb41b58a5719860f4c59b415f8186057c36080610a5e2a820b5c3cf1579057e36080c309d201841eb807f148e030c1bc841100c2057c30c82ab1ba22d620afc0470561031633a8c251b46365c19981db018a057c2018660816f02dc582406d87da1044666811709da13ac03640c3834a1b040b5405f8d2e1a846e4802300861a7c31f805f03b236ec32680c303ae06b410d853c82d701841eb8c4b00fe068c581817114ba148c2f0816a8347018430c8ba901522b920cec04705e505f65be8ab90d9a11645bf40a78d9a02a4053846516b20d8c5c34173804a148c023837919ca190c3228699001e1a946da837f0346368c29a828a82e32a9c6758b2e80c3311c03040fb82a60b8c08880fa80c31b040304151989605420b5cb31079e2cea030c0610a4e312c0308535170505a629a8b6480c30e2c03041599a1e148c14441578716007412581511ace30bc1eb807f06f60ae20a8c5350a4e2e2a0a6c3cf172105062978c008247008c35a86b30d3230843508dcb06fe30946d183eb03e90466170812281c70e2c126895c819731c470e409382320a12030c1370039011629189ea80771b0401d849f07f200c418383e70496312c03e804500c2267a022c0450a2a2682022c0450a2a2b9a022c0450a5e2bea030c061165201142918ac0808b010c022406180862bc459d8045804203540308d1080771b0412583d70076311c6258045012622d406585151309032e28a80cb1585024e5cc8983063a2b02022c52f1772148c57880cb135500ee625803b008a29d428a8a72808b14bc2918a9e807700ec1eb829a807714bc156401d8096092c01d8093003a28846b380e300c61acc6108675029e309412186a1033a082c6d184a70a1e273c022822d0bca053408340e380c61acc1eb8c210d86082c23380e2825b0c6c3cf40e3984230940be875f079e09a44f740d9809226c2031c3d31361012e1258093003a012c0238063114a0f3c5194063812600744a8824b0126007401d804b00c6127c6b386b318421a846128dc90486129c06c820504aa136413d836105810366125803b0096024c00e806318da03644aa8d7319d208ec1f3817081b3011c6b38d691ae22294359814f01b20f3c51a40d99ae6095411d83cf0bca355c4e94063808e018c02384671ace35a445286b50d66055c0ac869918421a84612864d1b92076c2c1828301570f3c5014045808a34b2031c8a5079e254a025c093003a26c41e98092808b04b42f2403b8126287400ec6c10096092c055801d008e1c6401d80450a5e2c04031848516b208a41a3406388ce0b243c4887a808b00ec29584e30a5e0cd44c08b87171e359c2f382550d6500ee01d80631ace138c19a852f0752011404fc3cf16c1011635986a1184219d40a786b50ce63224271833508ce14bc02387191b56027c5ac85bb023e08a4215804505e9027e10584ad047202dc6be813111e2041c08282e7013d02de1e78afe813f027c24e86fc80c702dc24f82db1bd6370408683e700c616ec2978b58816f011c38c84670a06359c35a86b30d6e1a6461086a10c76352c33a814f016e25ec4b58d7d06cd02de18f8d1115ea35f4559401d8d82092c02580ab003a0de46b386b5016e0ea42718da50a5e29c41e88b7e816f359c35b863b0d6a0de405b84e31aba36942978a7113022c045c780431a2205ac55f40b79ace1adc31d86b51912119c24f8dc107ce393c21580b7008634442978b59065e121455040b7893e37041f38d670d6a3224233842b016e121424c40b79ace1ad464484671c9e25ba00ec04b0496359c35a80ab06f200ec05b84e31b4a00742978b6107a229a200ec3791ace1ad42718d5d0ce60f5c3ab8dab0a5e294452188e5020200741148b58816f012c1258d670d6e18ec35a8467015613a4281837907ae14bc2718d5d1b4a02dc4bd8a6916c2010c6888382816f1adc31d86b30d421ad434c83d700fe0c7c4ac404b8496012c05b40d784520c2a025c047114a378200ec0310256025c07182950cda0b8402586550342007205bc3d3151102ae1258141015602dc06c8c00816f02ac12580d70282119c6258bc51b5621ec43e8aef029e35f459a40ab8496035c0a08dd302a2127c1d48d670d663084612824302d208bc10280ab016e09d20b4c6b70c761acc610887d008e05a474481ab1a22267a0a8cdd30496035c0a081511ba6011c6b381e110fa1acc0a78c21184a090c0b981691afa06ac6d58df483573394560417384160cc20b4cce51605054602380850572359c35b863b08ce0d2468881cc828305cc1c840d784960a441e980d7064e2a6c06ccd0f094633a418a8d3a81af0f4c125829108ce140c1938a9b14fa343c6d58d67035604340a08a4b0d6a1aec0d882ef0256322434586691b3e296c06b8a71044a0b8c0b48c9f02a216e41a680d90621) (ReplayFast.packedGroup 6 0x33e0f38129019e13da07dcc4b01f5041e56b82bb154503f657989771692069c55540fb801e284207cc4631c7903ce0ee866481af09140048b1881a3056c14340cf8ba217147348d1a81930fa41f7853e81870a3c18940c1898a368a055c2bf1771017e267839280771d842648764801f00ec28a800f01ae017c031ccdd1445017e064803b80be00ec0078063008e0f3c4528a1e80c317dc23f404588260c9201dc045001e034401d8379019e03046a8806107b21acc61086a10cea11246cb4061888210fc061403b80c2011400780d101ae08c401d80ab0046033c2f08cf88077003c51180ab06f6035c022838b0496003c1eb8cdd19e6098c1d6803b03a2080c0a340ab801e02ac51180d7001e34641188cff19ba28242988a048157033c00780f31446035c022800f1a3208c450080ab001e231c02380c108b2102c70e86b31842095433a8cf109fa13ec0a789cb03ba16b40b0810d020903ce06b80450496003c5118d19118e34640e8894a81af003c4f5852f001e288c06b800f01e6126c6768537144d03ce06b800f0a6a098c67681c681c70fdc01c838903520fca06bc0cf008a003c50e89eb043203461e78a1e80c7003c03140cf801e018c022c05f008a145403040c9801e3a4a022c00f144a032466e800f0089006e009801a819736a435140c9801e2884007851b144903164ab8049136d030e39086748183190c35186b50b2102de4d080491521028e28d8b84813f0e1454b408b81f219d2044c35d144501b61618a3080d718043d64067819e05d2030c00f1445017e0078a2480772544007c00f0076012e0998c8c803b0ffc68d400f8d8200740078150803b012c061800f071600740928d0f17e9012e3608067001f00c461c806b009601841eb838b001e03cc036875700be092c00e84671ace36ac35a86b318421a840448a4d148608f4687810d02b20f3c524840b03b9022603086c319a2339405b8abc80db01ac0518e8e80d70e2c0b5805f809609bc007404b8d820e2c02f804b0116028c625815702d1017e02f808b01460f5c0078163024a343c53f806b034606e429180e3153e38741e78a9880bf022c0518061001e0494687806d02d2069467585350bc2260c298805e80db003c0928d0f01e605e404580a300c201b404f891d16ca246c4c1808919d6030470e8122813f03cc291815f177101b656789671582148c03680d081170e2c0b385270146003c0b1808b013e031429780fc818b13a41eb852f14d2108c1e780c8813f01842978a428117058c0798179008e03ec045809f04a2108c67586970a2a031204fc0f302f2140c29780891c3a03141e7869719d62d82044c6b50d3233ac4bd8917122a0222045c3d70116190c610852f0d321acc6758e1d013e22d2051c6c10716041c06580d7003a092c0a680a3075205c4407817c82e30f4c547414d9896119c1ec86b30d423084668814d19ca2e620a6c46707b21acc61086c319ca053206bc26f0185032e36081070196003c06b824b0356312c0b88535130506ae030853518962b0206bc061024a343c28d81a50a6a260c5cc802101ad069629a8ac082d7149c00e41678a4e012a083c6c10a4e032e01d838b003a0494687816301962a3c2978a6c8197032c01d838b003a04946878b830a46339461086b31c3a30140928d0f1931032e1c5801d0a5e015c5ac85bb00760494714822302f200c4079838b0a2a138c06580c50dce1acc27983d90912115c1c48de307c22dfc0b384550bca041a07dc0610a5e03ec27180cb02d5068e29a8a7282e70354010805c81a30344578415f99d61a5c2f080c48247031434b40fb8a2a2b0a062cc210d42031206bc1d51c3a0532036c1ad024633ac03640d1824633ac1ec8e1d08ca017a036caeb1c3a0f3c576403b8d8200ec0368afa816f0f3c561406d8d8200ec03680fb016e388406880d701fa14541e88b9281fb145453a40d7807603441e98a6c81a301b407d803b01861b046f880d716b101b607e80d101860e2c1258d9d18a204f41eb8cb5036a045403640d18186092c62883d702be00ec07d84e902e603441e88a6c82e7030c6f880fd00762d6408a80fb06f2399a0afc15f01f600ec62b415f81fa0254061803b1be22d641e78115033a2dfa07ec0c3049604f466b80b681f71b0401d8c4b170502de01d80b680d701ac539406d875e1cc201dc52f01fa092c06180fb1be2312c5d4834d0a6a030c6f88ba90086016c125806d01aa344408d863d0cce06142308c01193200ea07dc0fb18962ca207dc0fb189614d44cf83a9180103ee06180fd1be2092c13083d701f6312c03f8ba906a20f445e040fb81f6312c54740fb81fa092c061815f1be230d432186590a460fc404a867301f605cc44b8b9c82bf03f41258c3518421acc32186730cb2030c0308df101f638442918ba5079e2b1a07dc22501f5050609e8d0e81fb326c061c6c10186003c03340c3834a003e360800e80db0184572400f801e01b462585271705024e14c8c9480db14d4007c0c300da0e2c00e800f01262bec1bc8b5f00ae2d6472a8b82812708f40f48b5e801f003c625852f1651003e625800f02be0ea40a0400f812a003c29780571752089407e80930cb61ae470e8c991809003e04a83d7001e14bc53f86191752089407e80930cb60ec435c8e1d079e2f02007c09506f2)) (q (ReplayFast.packedGroup 6 0x3ec6258a2480a30724129823506be09f4100805109f613f40d785c70139015620582d312d1014e07d8a24802b17dc27482af002900ee07d8a908073102c0ef401f98421414318401b80be028400d8b78802b312c5138015005603ec00f820b1bce0f5200fc01f01f6017c0508a16803714845f54015944e006c01c8035002a17442e985c5003e03ec12d8c690076014c02a80730552155414b83d480ab01b402a40539a2e1744029806e8077006c01c8035002a17442e985c5003e00ec02c80730552155414b812280b3005400f801b007201ac01dc5d3006a17442e280fb18d201bc02c807305520b546ec803b170101be2cd80548073007c07d80bb002a006c2e9801f01f631a401c83171c1606c4217818d031e34f403785370a422862037cb590136059a01cc039002a007c07d825b18d20154035806d80de0824616406b81f60054634801f00aa161424d801b02460a5c06781fb037210bc6168c73032d00e600a801b0ba6171400f80fb04b631a40358039094633a41168431085a06c45c3806d18ce09cc15482d50482038a036c06f033e0834109406b802a007c07d806b170e096450d406b81f631a405f805380b20edc035401b803e005407d809901b608ec00d805307360f52029c0fb017603ec634805301f615a42eb85af1cee01b470580fb18d214dc0e381868037005406d823b0132126c00f80fb017631a400d81b100aa064c0c781710a6e026e28f89f28037096c63485690bae16bc70585850296026c0b281d300de006a06dc099003e03ec12d8015093603ec634847902da07d40d881cc8133007c00a8099047613d407d8c69017602fc02c82d50076017c50b40bf915a015200dc01b16b1026600f80fb0132005205dcb8701ca286a04ccc69017e026402c8053017502fe50b80a11435026604c80bb81ca2e1a04ccc6903a20152039c139017602641fa80db017d007e66e801e80db27f450c89cd142a26bc4a784e506ee01ca00fc23109f6005400f8d19028208c407d806d00b2037451d83b7024e13440f1406d802a01b40a285d31a3205045d6823101f6056451d816b037a057a0b5c2311bb6346407d8275076e08620a0c23109f600540be805906ae01b42e9823101f6007c06e81411742068c0de83b702d5068e50b83b7024d03761ab820301ba39d413b414181f605020bec015046203ec634815900a905162e985c505da1a3c09482b503fd01b611881e9028a01b206ec35706ca0372036c0fb143628fc504806d146d051600a814501f605f20c7c73b0c021cfa0bec05918d2014a0a2c01501f631a4118814502b30b7473d8680828b11e433c41418a62147c51c412393ce003c4f441098a3e2e1200ac1d9002903962918a3e80df09ac0fc8108802b00540a080e501f60f5409180fb195600542d184fd00de0514513406f809e00ac0f0806f031e065421c4145876e05f2091ca27028a075206ec20301b9014e23c81b0802b005402940e5894613da050c5190a662dea02fc5370246147c5cb405381f60f5200acc4b0436014c02f804f09fa08c4072816d08f20dbc0d482b3066e00540db8278802b00ac037801504f1017e07d821b00a6168c27e823105aa028402f803a814332ac11981b102b20c040c685d51976069202fc4fd0462014c10d82d504e603ec12d85a31956128c0e181c519ce017c1db88590ef61e9c2838c1080bf06c405081590602065402f81a51cde1752029c4f701f613f4029814500b608c412d8179037605b423c81a30efe1e7c3af81ab03ed051661e84f680a713f40f084fd046203ec029814503aa00ec119cb8704ae2fb20a2c0fb09d208b40a285f30bda0a8c2a1859c845b15b4674414598c20512029c4fd046203ec10d84e90946070c0d48053068605161db814482b3064c0ac421b847613f206ec0dd198d06c60d887bb0c021eda035c06b0f51044e2088112843312f416641d1987a074210bc43d0465073e1bb8ccc8207040c0e74191832201da0c3c4790371042613487788037040c00d814b0212042c0c388c103f7185430287a48297194c0a583bc83eb33d461682090395065e0cb82e5033503ee62580fb079628320f1c7a909861e9a0f0c1bb09ed076e01582b7054a07ec4a68015198d05163d587870f5a1e742d385ff028905f60be87aa83b3126c27b4115939e04544df41d781a2295453141cd839a2e1a06ec0dd002a253460f41d583aa183c30987c283ab1e8430487a283a3318420081ca839b1dcc132877e838f071c22d846516ed071e5c4845f16e905660d8815883731e7c30387ba8363184430287c483571edc267875e82b305643dc405580aa184c30387c482e305c45d041a997422d6429b8bac82eb0a9c16b415f82ea057a0d2c9f91386048451541a38346228c30988928347183c3068609112102863b380a10ec905f63d485f90f5905de24c8ba082eb05d417c886682eb1e0c182878c80ab1e8430087a4807700ec26784cb0f7d014e029805505ee0c243c14171942604844de416b8ee21e1c18782f90f561a3c3c741698d5e078c27c4167956e045457c41619c220ca415d407b805e01ea0afc76b0eda0bc43b741598c121eda0abc15d08b235b20a8cb5b1a122db2089c11302a6117472b86650cc619646108dac829b07946fe4027804e0a820a3cb6b10fa2bda091c53502ed) (q (ReplayFast.packedGroup 6 0x2609e80310106088c6f88ba9048a025c0048972813b01f4511407f80fe082c033807d0056003c6f38bd280ff019c03e8e5080db01b404c407d8a5e019a037c3e71b11019e5ee809f014201fc0378073009228446f88c4700622e8403e822b02de075c07e809d016a386c38e864301aa19640834035806a04bc3368066816b2e844e8834d0e9101be02480730142027c03f8a111bca075c58c841500dd01d6105807481432f8403f8a8500e600840248a11027a00c46f880831742088c04b80d6813b03fc4b64097827a11d46e28e2f0b92346c04b83fe80e7008404e8bb9013a2fd403f809d0092028405b80b500e6387205bc049014201fc04e80b5151e116470e86b50d32267c0ab8d6d1b962ca40a78cbb057d02d6050809d0132016472840a197ba02762978021175e02745eb409f80fe2a1204ec07f150a01241bb840b09c6089c1228cc5000a085201bc377006e330204dc377006e1a42037c3b9048a010e321808c804301bc02180210133003c5e9406f80de355401080431ca101ce3598c2116a2267c70d8a8e80e311845a8406f8086288a036c3cb180901ae0078a0c808714bc010cbdd0042010a030c2db04de32d409d8c431742088c5eb800d1631017e23a85cf059501461c38c4303761c22021c52917b500865088d551422017c024802118a22f2c4ca8bd70086145c5ef83d3042a2a12010c99500a22d1c1da8d3f15a6008402e8a8507a6145c5ef4051932a11ec0198bd7168e01440308101174208ac71f834d0b76055463183191632034c1478c9280c32d1c0748d3f0e45017e1d48a1080a3085c5a3404996fe2f642978bfa806f192c0594027870e01c470a4011802203ec29b8108802308c40f480fb002200dc0138be90a422dda01bc6c1005f004450f4027802203ec28f8bfc80230054008802f009200dc035802700a204cc68740519742118c07d80510446017c2ef852115f20a740888155090e0d6c369405f96f607c4590405188c603ec6bf80510bbe148457c8e83156d01462318b7b16422b7465183f0804f17dc01340378d82004400a80fb00a20f3401b4051802200bc024801500c208c407d8dfb174228642ef834f08c617dc07a889500de26ba024c02f08c6004400a85f701f611f40248ba1069e017c036837300e6047c2db80511922224c36386d118d21a8433488950bbe026454383cd179a026c3ab89968137193422680f88133056c07c407397ce14845ba4051869e118c2fb85b7112631a4028889480db1b04036406f82b6053442e406d80be00bc008804917422f5c02a8377023e16dc711405f802203ec02f86c113f901260178463002203ec024805f00da01bc42a823f0a422dd40398ab680df0044017804901f6017c036852113d101b623180fb17ce286420580fb10aa08fc56e811d03bd017e5ae85211769012611a802f08c60044024806b10aa01b42ef8dcf021a04c402f806f15aa3a0c58d406f83be077455186d3089d01b607d8be71a8e2b72035c0111421015607d8a1880a3177c50c4049846a00542fb847d005e118c00880fb176a2ec42ef89fd10aa03d4564811d1d0621040988b0c805f00545a380118a6e0042013c47f01dd0046013845f002a03ec28f802f002227cc2fb80fb01ce0dcc59f847f0bee04b2008c51f08be03ec024805100aa08dc07380811d0a34dc00885f7046e03d42fb81b103720b646fe8d3106e10156042845f01f6031401183d906da01ac35d848913f619a41a7816113ae0d044e280d51c99014607d85f70a3e0124028847f01de08dc6bf8d9f0a3e117c02a895f149e29e41ec80d502360d3c65040559b3e117c2fb815b1ada268a028c0fb0a3e2892024c6c113c900e60998cd6805f281c5a18b671b3e08dc4c98d7f15a21e143718b14804f00542fb847d01f6147c0138051005e0f340078b70805f147c22f802f010a00e405b845f005e0f641b686b50912322405a8a2f037e27ea01cc049010a117c11a8039018a027c42a80551b9d00e611a845f0bee0db424484f918d228946e78321037100be4f28b57046e34dc040802f021a00e455840518a3e117c2fb8a07177a2d0c5b38d9f046e102c69b8993010203d4017810d03722b440ee834b01aa32b2013c51f08be01b40378b8d13e629d459f815b1ada2614013805116b1009e42a80271586334c582406f8a3e117c037851f08be026404e809b1b3e28bc4db89fb02b6014608f80510519027622f83d90d6a1acc6448c211c362a5c0df8a788137117c4c58957134e257c1a7811f046e102c0ad80f30301026611a809b0132367c512409b87b20db43598489184213e470d85b5152e26dc35e8855149d02664ab89a710aa25a4039c11d007101be4f28b57046e102c1ec86b505f6343a036c45f1502281c5de8b4316ce056c6cf89930dba191c333828d184e2e7442a8ad080d71b14718405987461d6a028c6c9192100560288059002a014400783cd17a101666258a1480a30144290805880bf2c7420a8b1a80a3017c028806b1a1a2842035cc4b13d10146035837700be016400a8051174201b44f48b7502c604dc57c8ab703da362a036c51919ba01b2028c01500d2017c02c805119ba2dca028c519126a0142036c5f701f6285c00d8be502c604dc11b845b03da00e456c40518bee03ec028801a80d72ebc02fc51f00b3) (ReplayFast.packedGroup 6 0x12c24d8001041608f40e58d0f0056003c03a8d8709fd003e01f8d0f047a013c0088015001e05e45b5802100f6051a027c03f0096126c000820b0396004425e800f0056054403a8d871b8d00e6291803f000200ac0228d0f047a02bc6f7810d0071012e008851b0a462e0201cc011002a2d6401c8afa808b00444f5401587ae000400a801180fa0f2401f8c4b0002013c022805907ae03ec008404580021bc401f8231040602141eb80fb04ee09f41ac83028053003c1eb8029007f0114291803f00d9011601f8b830d8200fc511404196a2288c65a8bf4807f00fc04886c10a2a01ac1e58a24807f0f3c3e583c90d82145403f4015802a092a009cd9f1419002620a896e8003004c004800101050026000804113410006000803f00120004297803f00820f3c602400984c20f5c29b8008802714bc00940418a46004a01fcc4b007e2542017c22509ca00ba01fc03f18960f5c029403f8a460002014c0fb17a90016171815306b6190c6918005000623fc10f401380261b04014403985c6054c272824f1c5a190c32c8673044203da014c00112a1009e0ae8cb8802725f4000c0010026009c0488b82804f0f3c00080130792003c5b7851516e10086007824b1b562ad2009cc4b0025007e05288a0802727ac000c6c10132007c00d80270042004c00082371afe00a40188df119ae37bc086803901aa2a2c1b68e1108c21e1424486bb14a6140433486f314c100a66868a648003009c117801b003e009c01080130052008c1bb8d7f006237c466b8def021a00e406a8a8b06da384423087850d6a1adc35d8a5d11c6237c34c80450c7619a4245837d1a2200040c2817f0192010401f82c706560a7a01cca49148a05845204029845e1fb453240138042009c00f801b007a00e411b8d7f00962294570803d114a08dc01180d51a6a36fc014845708d61224077850100262cca025c2371afe34340188df11bde2bcc0258af307ae03ec01e8377155e22c4558404b969a069c5a040398042009c00f8039045e00f44528d7f006237bc0258d351649012e01e806e80730084013801f0072006a009c1331bde004c0828d1b029e10e422b8d6c807308bc01e83770fda012c5a684e31b0600e4579404b8fda2d42010c021001e0f24541402187ae006c00f80270096018c07d82371afe022402582371afe008c0188def012e0d4c5528d6f0a362ab40108ae2812f146c5a7851f093633b45aa4063804e08bc00d801f004e018c025801f1afe006c1e78089804602241be83e716a62b9c06a8d351b7e368459540898d2e1a7c34d8c210c7e1adc36e8d1302f62d4a031c515045e012c0118d7f057a31d2025c13d19ad009e01389b0805f10546c84027804e00bc01e8096805f009c00f801b07ae012c07d8a251d260f5c1bd802f0042289a025c09f004e3324035801f0036288c512808900460ddc23a804b029e1b743218a1f0d3235441be841507ce1aac4e7404b8962364c1b58475007a0ddc50f84e31b06273c09481051a7a012c3144027813a009c04e8062804f0f5c74980271449027628a83cf144901be4528ae0803f1b0400f801b013a28741eb80fb06ee288c0378a1e813f1034511409d879e007e04c8a2500d6006c50e8377136200f41e48a1f0816387400f86b281330f340354097943e22944ef40618462172c1b585010c5a10cc13a84a11cf21682010c5cb0c550046008851b1d0100461eb80111475006e00d802100c2006c5af406180360f2c030409187ae14ac033406187360182041c3d701f6267a00dce8b00361b04749839b00fb1b040354055975601460068b2a804f03ec511401b8d822894360801a801b08a4006401b879601aa00ac015003601f407d8026802b006c03e80510792005200dc01b16d2003c5b9801b80fa03ec02885f700aa342400d40558106015465a806a80ab014403e8083196a148402a408380a214dc03e8051002a0f44542807d189603ec04189fd1426282c50c89bd186636a4321408380fa312c028801501f635e45098a0b14322734619841105d101f60418b8300fa14ac028408380fa14dc028407d96e62f74296805080c3028c5c0405180c2020c03e80511896003c1378cb5179e003c621822300ae2c5c5cf800d17a501f60418c4b00fa0f240308083196a01f409b826f012e2d7c1e78b7d01222e0c57d8ab909c2073a04bc52f0131024656180a71609020e04183c900f9020e035806196e628446258a11196a01f40418bd700ae2e8409b826f00c22c7c56d809505fe0f3c5f740839422186403e8a11196a2f5c09b83d104de07b40488ba1012e2ecc53d8b0d0b76104421486cf0c66020a04bcad301522c62048cad307da2eba041c27f0d2901f60338c4b00f901fe0078a0e80fb27ac0338a1101f60242039c64b1b6d019e0338009170501c608d8b5880cf00245b980670796315a037c40b040d019e0108b7280932cf44be80d5157100860078b688013008400480491771017e06a8aca809711d4381805f033231042cc80ac809314bc024401d8266371421c85c9003901260108009175d00d601a8e26801301f41aa807d00fe019c0398049001201bc0258c4701a2020c0388d6c810725e44b98e2112cd01be03f800900ce01f40248955007a22945a8400980fa301c039809d0092008403e807f08ea00240d6806f1b95)))) (q (q (ReplayFast.packedGroup 6 0x8c51280c3143e102c01583dd074a0e645108d65141900ae5128477002f144c513401381660f14059803b002602cc04b8a27002e289403b895119821914352804d13fe031c0158a20809b28940268cc080ef1d1403b4097944a1484009c01313d5005e5128017002602cc4f589ff1c2e01de28e8a20802f004c00b89df0d2201362728096802f102c05989d902b601cc03b40138026008c5124013816613940618a1f0026254466e8a211a3227fc04c89df1cc20132009c0c3143e102c46585030166105c00980c91a12005c4ef815b00e5032605980130186287c20584e514420de43548cd0818f385c05940c3878602ce00a86c1018d01fe272807e800f02cc00380c301671044270807f0166000c32f8e0e818f312c01f80ad0a2e01ba062cc1b1a99010e02180070187002c615404382a6357402140c181aa0fb43e440bf848a309432286a5008e08941a680c1017901ce127807301bd02ee1e08bd48173008c5dd40b780462d4a05acb7f078600fa058c02315cd02be6008cd917a502b60118062814f0ddc05940a587862ff2051c1c116d102861e28c04813f032c37a409187862dfa033c09100ce01bc01f851700c5019e625801480732ae45bf8b3d02e625f2002c4e90072005402284e31be205dc114800500ea37bc1178066813b2c1c12282251b4d0266457808c812f192c046406780ce00fa046c377192d0186205808d0d7e07f45ac402380c2008a009c3c10025008e1e2806f079e0f1404b826100cd007e01180950fe205740ce801f0c85025e1e280150d8200fa045c095021e054c04540918d820052033c52d00cd021e171808680a70d341228052811b09140ad840b011a0ee43214087848a021c34a4027804e023203dc0c30395016e03d83c300b50006000808c80ef0f044f3402d805a38942bb83a7192a197401980f107fa08e40d981bb07c6052403b83c3018e0a8c0f282eb0215023e32e8e25005a0e9c0dd80b100ed022612787c88107096c3e44019840a126c17e862b0646006437e816918ce39ea040cd270db901fe6ae86431a4501f609d8d9a80f304ec6a7405b825602e2010c05b0091005e1e08021075630543a28e33042201e400b83fb07ba0644736819503162ba40668ca5020a13d41f28345067e0a02034c14f1c4e0342030c3c501f501761a6825b00a70bbc0bc81530e8607ac3bc40279a92190a00dc6c11896006c0138b808037147400d403580c21b0428e803e804f145c600401b8a222e0a008ca1d001e00544d8801b002205e42818027078625444f58a1f049233040ad86450d4a00ac13181e713ea0d3412d874313c21de2015cdf70051009e00d8cdd0036009c51385191441009e1188cfe803726c41e08011004e385c1338951144628344ff84e106f2008c1e18a1f1c3601746c186430c8a03544e786990c7626fc097840e802326c41e081790022006c1d580530936082c3ba81e713d609241e1802b141a287c4fa804709ca056c1128e4b0db2273c0d080350205014e008807c80770f0c50f402f88e204d200dc9b1002227ac1e0801b144100462818011005e08c467f803b009b1464513403b8462080c13b827d0672098403488d3007500be2818011004f288c2888a20802315ac101802b07560b14702804d00210016088800480230a4c16f84ba801f003c5a58011001e009c0228053151200c465f8e171bd60f0c5be8bb717462c8c5f8824906ee00ba029c6c1004f003c50e40218756398a007c00f13be008459e8c4b0a2e2d42010c6c113bd003e64d89b100220054010800f12a2009c09c847313d6385c02989fe804f140c09c83c3078211cc13080e100d20f7464e83a507ce0fd473288cd143e28344ff807f144637ec68085c51a1612444fa8a27004e0d0427d85df0cf20bb44e78271049e0b8c440407f804600f41be869718421a843b18da30c9a1124283808e8043008403e849b09ee172c4f58521144d01f64f585171445009e2398e6504ba060c0cd402188e6003c28183dd07860e9403e8e3b004226c450f89bf13fe288c0da89cf022a0ddc01340219c7604a46f180210ae501f61af813f0776397c10680ed0546097c10740018002091a03ac001163101be0008bdc80db00045bd406b80022b4a031c00117bd01860008bda80b300044ca404f80022a12010c20506d639f413d8e7901d9003e00783ab08e60f72008c011143a2fcc360851d16f900460278011169e277c62583c100422d14614851114cd004664d801080a7008c66086430d3216c2020c1f3004603aa008ca21009e00444d883c113d6006e6148a0c8023013c00d8011144100a61e08a0c80230f0423980411a32004200dca21009e0f04130805313fe00a400d40538782140c71283a718fe1e9c2548a0c809f00045eb8001168e326c00a404b8d822cf2022c00117ad00ee0ed825e805300a41bd803b007e2cf465a847300830ecc1ee403f80022dca01dcd9f046e34341d9808100723a141ee403980022d1a014c9eb13be288400a84730a0614640308a2680431b0464d8b3c80371444020401580022842008c5111445003e0008a11196a2d1a000c00f079a0004014400f87ae0004007803b007d0006291801500360044007800107ae1d5c536401593d60046000803f1b3e0364007c03f18960f5c01f80fb144a148c01c8045007e) (ReplayFast.packedGroup 6 0xdec00e4017869a046c00b401f814e0002007c025000a00540068471002210f4000800f0036326c1ee8517075600e2007c00500462cac05d8415002a00440098023011602dc6288cb50172007c4d0400d80221b040018085001a003c006800b02b6008400a801100262e1c2318027192a25f402480811be201c2013c001004e004c00684e106ee392400a801102662bea006c021016e008400a80111be20dcc011831b170a00540088df1000214b40ad8021002a0044009843d004602145d6811b001a005c64a89ac804f00040118025004e30242968b84804f004401280050036385c0058b5e804b1b0400840218022326c00a40198046000c042800f1341005600886c10029005e0ad80d50e8e386a00ac02300062fdc00080030a2e2df2002c015002210f400080030062001200ac1790006021400780ac8023008c001808500222892009c9bf01621b04000851715710036099816f0e91002e28b8000800f0214001800e8003001c03780150046000c0428031047a343c08680ad008a003c01a8df11afe37bc00c817700d601d404a8153010a008c12d82e301ee196c323800100a601b2000c0850001001e0058c4b191e002c3608085000e37ac5d4800d193637945c18b51165209141e2805c801b000c5fa4007800e002c360800317062fd464d8df116a202fc5d44007933e0f0c5fd8c0100062fd470b800b1be22ea464d80230d8202145c18bb916a230140038ae5059e392c594400b8006021400883c51449001e012832c8007003400986c1002e001c0018101001600840138b0f15f625bc58380411982047c1a68517164e190c3248b2909361a2c33d823d1b8e02742da822503de01ea013c021001a004c360800b000e009c5af897d06ee00f403f4027801a008412484e50085008600980b30006040401180170d8200345c28b2b1756044c052400b8026000c0808023002e1b04006808504b6002c5c28b2b00a62eaa005c0130d82312c64a810d0cba088c00b800d09ca093c005841102a6009a005cafb0a2e2ca2001c017001a05e400984170126001c20b83fb0046005c00986c1001a05e404280e90042000c5878aa515f625bc03280d50492020a001c021001a004c36081530016000c01e8e0f018a25f2005c00d004230ac005807e8043001c0118017001a02e457389a104da2caa003c0b3078a105c0598013001a05e400b80291896385c04283c1005a008401b80070a222c9a01bc00d15ce268469a8b2a8053004c625800d00261b0400b8037004600a457d8007170900a60068017002602cc080808f006e00ec0118e17069a145c4d08029180500ee011800d1756001c5834037801a004c05986c1011e040470b8b83175230044cf834d005307cc01e8225017900865728c05015e267a00bc00d0026121401080170d8205e4042802900462e6c05c8b5f04b609441a685170ef22ee40ba823d0e3e197402f898c8053008400984850052008c00980b30d82385c5c083c101462e12014c0b31c2e004c360800d02f2105c04282450052008c016825b01d21c7c2948ae301aa2672014c0b31c2e004c1ba80b300460f040148bab18522e7a014c00d017e14745ea40219bda004a00bc013090a1b046f68017010a0dec011825b082e0fec01082450efa02ac1f6851715cd00861bb800d01662e0c0308090802f02141bd8023002602cc360825b090a00340bc8417047a016c32e83fb01d2005c5c2871b12fa0084044401786f6105c1fd8013047a197404280230d82096c1228017130e258c11283ed10e1005e122800d02f2004c11e865d01d20dec20b83fb010a008c360825b007a0304562801715ce14745714017802608f4006849b1b8e09141a68225017a21bc0f78d74801b004c00b800d00522d446e98b4e805302cc01d8e17002600340148037165200c465f4037801a00dc0148bb906ee004c09b841701562b941fd8503010a104408b8095049e31745d4807d00f100ee009800d002e0dd201bc0b3078a004c0068c4b1809003600b8023006e00346018013004600ec3608b848077004c011803b134237ac00980b3026e02c40118bab008e00cc65f83c31656069c5fe4047802604dc05880231756048420b80b907f60fb4399812500a100ee05980230e8a14b4604400d8a2e004c01b86c11bd6204c0188cbf001a2bea01bc0130096145c05b4017802e00dc28880b6806f00dc2888013004602e40198057197e015201bc013026e008c28880b1006e3254137813b165602a45d540378026008c4d086c1004606242888b84802f004c6258017014202ca00bc013002e011c0148b51026e2b9404f8bb90066015c65f8ba91652025436082ff1705005e0148016805704dc02540299896004a00bcc8f0165004e00989df0186287c0ad840b0046289405980730051004e05983c30026008c5128a230166287c0268a21005625443a28016805700ec5068a1f009a28840098023144a288c270802b13fe0ddc3828697011a19dc205803719d627ac4df82051c3227d4114824f001a01cc10e89cf029e046201dca1f009a28840098023144a288c059839f007501360098023144a288c270802b13fe0ddc20586a70d461c1434b80b31876123466889510e1628341d089be8057004c0118a25144602cc0158951074e00ee2898e43144d00ae05980131446)) (q (ReplayFast.packedGroup 3 0x2bec006864b082a007c5af4007800a000c00382d10022050c3608c9512f9001e00380050046000c007800b17ed003e00780110046322c00689a0801f004400180ad008a0164327801a800f001400880010046000c09b8007192a050c004c51717ed001e0088005087a00040118003010a26644c689a100320b3c004809a800b00440028015001e379400e8021001a263400880050042003400e86c1000e2d7a006ce170035001e0108013003a00140068015001e00bc00380171735008600e8005001a0054007802f00221b046f2801300462eec5c289a1175600cc640801716a500760088015000a0034238800f005e) (q (ReplayFast.packedGroup 2 0xe53680018006002c00080250169000e0118063014a00060008023000a004409b843d010a000c1678009165601a4003800d007a37c40438baa8013002c0064003801a0004011800300110036002800305a200440a1800d19ae00fa006c011000a000c1688007087a008c04281370d8200ac1678b851c36) (ReplayFast.packedGroup 1 0x400483c7000300041e2800680030004005800318960012001c6c10a2e000a000c0011361002e0008a9080130f4c03340078002013a002c001151d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19005 : (runProg 6 (evenMask 217) (s19005,get4 s19005 0) p19005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h72 h82 h85 h103 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s19005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5103,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1026 82),(R Z6995 u6 6),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z2169 u108 108),(R (R Z7827 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u56 Z3269 56)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5531,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7135,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u57 Z2490 57),Z3572⟩,⟨⟨Z645,Z6226,Z645,Z645⟩,⟨Z1509,Z7339,Z1509,Z1509⟩,(R (R Z2805 u102 102) u120 120),Z3863⟩,⟨⟨(R Z801 u8 8),Z6825,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1737 u38 38),(R (R Z7669 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5137,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z7018 u6 6) u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2348,Z3303⟩,⟨⟨Z455,(R Z5780 u36 36),Z455,Z455⟩,⟨(R u91 Z1378 91),Z7176,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u82 Z2585 82),Z3642⟩,⟨⟨Z690,(R (R Z6506 u44 44) u108 108),Z690,Z690⟩,⟨Z1542,Z7375,Z1542,Z1542⟩,(R u56 Z2868 56),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z830,(R (R Z6867 u44 44) u108 108),Z830,Z830⟩,⟨Z1851,(R (R Z7705 u44 44) u108 108),Z1851,Z1851⟩,(R Z3102 u108 108),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5177,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u85 85),Z7037,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2386,Z3382⟩,⟨⟨(R u27 Z518 27),(R Z6040 u6 6),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z7235,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2651,Z3719⟩,⟨⟨Z714,Z6666,Z714,Z714⟩,⟨(R u91 Z1591 91),(R (R Z7437 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2930 121),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u82 Z926 82),(R Z6911 u6 6),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7760,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,Z3181,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5373 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1201,Z7067,Z1201,Z1201⟩,Z2444,Z3463⟩,⟨⟨Z603,Z6106,Z603,Z603⟩,⟨Z1447,(R (R Z7273 u44 44) u108 108),Z1447,Z1447⟩,(R u37 Z2703 37),Z3786⟩,⟨⟨Z751,Z6752,Z751,Z751⟩,⟨Z1647,Z7647,Z1647,Z1647⟩,(R u57 Z2951 57),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z6940 u6 6),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2093 121),(R (R Z7802 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3233,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5109,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1030 82),(R Z7000 u6 6),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2221 u108 108),(R (R Z7832 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u56 Z3275 56)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5675,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7152 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2541,Z3596⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6268 u44 44) u108 108),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1513,Z7347,Z1513,Z1513⟩,(R u56 Z2815 56),Z3874⟩,⟨⟨Z809,Z6836,Z809,Z809⟩,⟨(R (R Z1763 u97 97) u102 102),Z7673,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5155 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1104 21),(R Z7022 u6 6),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2354 u38 38),(R Z3314 u120 120)⟩,⟨⟨Z484,Z5860,Z484,Z484⟩,⟨(R u91 Z1382 91),Z7186,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2600,Z3663⟩,⟨⟨Z701,Z6546,Z701,Z701⟩,⟨(R u27 Z1558 27),(R (R Z7380 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u56 Z2872 56),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6875,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1860,(R (R Z7715 u44 44) u108 108),Z1860,Z1860⟩,(R u57 Z3112 57),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5184,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z7048,Z1158,Z1158⟩,Z2395,Z3388⟩,⟨⟨(R u91 Z544 91),(R Z6066 u6 6),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z7249,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u56 Z2658 56),Z3743⟩,⟨⟨Z720,(R Z6720 u6 6),Z720,Z720⟩,⟨Z1603,Z7463,Z1603,Z1603⟩,(R u121 Z2934 121),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u82 Z930 82),(R Z6921 u6 6),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7766,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z3196,Z4970⟩⟩,⟨⟨⟨Z181,Z5403,Z181,Z181⟩,⟨(R u56 Z1208 56),Z7108,(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2451,Z3475⟩,⟨⟨(R Z613 u108 108),Z6130,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1494 u85 85),(R (R Z7277 u44 44) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2753,Z3811⟩,⟨⟨Z764,Z6762,Z764,Z764⟩,⟨Z1651,(R (R Z7653 u44 44) u108 108),Z1651,Z1651⟩,(R u121 Z2973 121),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R Z6974 u6 6),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2126,Z7810,Z2126,Z2126⟩,Z3246,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5117 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,(R (R (R Z7009 u6 6) u44 44) u108 108),Z1034,Z1034⟩,⟨(R u37 Z2285 37),Z7851,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u103 Z346 103),Z5735,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1329 u18 18),(R (R Z7156 u44 44) u108 108),(R Z1329 u18 18),(R Z1329 u18 18)⟩,Z2568,Z3614⟩,⟨⟨Z674,Z6288,Z674,Z674⟩,⟨Z1521,Z7357,Z1521,Z1521⟩,(R u56 Z2860 56),Z3880⟩,⟨⟨Z816,Z6845,Z816,Z816⟩,⟨(R u103 Z1797 103),Z7679,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z3074,(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5162,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1134 82),(R Z7026 u6 6),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2374,Z3319⟩,⟨⟨Z498,Z5986,Z498,Z498⟩,⟨(R u91 Z1387 91),Z7200,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2626,Z3670⟩,⟨⟨Z705,Z6582,Z705,Z705⟩,⟨(R u27 Z1566 27),Z7389,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2876 56),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u82 Z914 82),(R (R (R Z6894 u6 6) u44 44) u108 108),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1867,Z7742,Z1867,Z1867⟩,(R u121 Z3144 121),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5199,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,Z7056,Z1181,Z1181⟩,(R u103 Z2416 103),Z3417⟩,⟨⟨(R u91 Z555 91),(R Z6084 u6 6),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z7255,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2677,Z3749⟩,⟨⟨Z725,(R (R (R Z6724 u6 6) u44 44) u108 108),Z725,Z725⟩,⟨Z1626,(R (R Z7471 u44 44) u108 108),Z1626,Z1626⟩,(R u121 Z2941 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u82 Z934 82),(R Z6926 u6 6),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7777 u44 44) u108 108),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z3201,Z5065⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5422,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1229,Z7114,Z1229,Z1229⟩,Z2475,Z3512⟩,⟨⟨(R Z617 u108 108),Z6188,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1501,Z7290,Z1501,Z1501⟩,Z2771,Z3830⟩,⟨⟨Z773,Z6775,Z773,Z773⟩,⟨Z1655,Z7658,Z1655,Z1655⟩,(R u121 Z2977 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z995,(R Z6979 u6 6),Z995,Z995⟩,⟨(R Z2140 u44 44),(R (R Z7818 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3260,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5131,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z7014 u6 6),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2330,Z3293⟩,⟨⟨(R u65 Z441 65),(R Z5754 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1353 82),Z7164,(R u82 Z1353 82),(R u82 Z1353 82)⟩,Z2579,Z3633⟩,⟨⟨Z681,(R (R Z6466 u44 44) u108 108),Z681,Z681⟩,⟨Z1531,(R (R Z7370 u44 44) u108 108),Z1531,Z1531⟩,(R u56 Z2864 56),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z6863 u44 44) u108 108),Z826,Z826⟩,⟨Z1845,Z7685,Z1845,Z1845⟩,Z3096,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5171,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1138 82),(R Z7032 u6 6),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R (R Z2379 u102 102) u109 109),Z3352⟩,⟨⟨Z506,Z6006,Z506,Z506⟩,⟨(R u91 Z1391 91),(R (R Z7231 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2645,Z3692⟩,⟨⟨Z710,(R (R Z6636 u44 44) u108 108),Z710,Z710⟩,⟨(R u91 Z1584 91),Z7394,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 Z2881 56),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u82 Z921 82),(R Z6901 u6 6),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 Z1882 37),(R (R Z7751 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3177,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5248 u36 36),Z139,Z139⟩,⟨(R Z1196 u85 85),Z7063,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2437,Z3443⟩,⟨⟨(R Z589 u44 44),(R Z6092 u6 6),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1427 91),Z7268,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2695 u120 120),Z3763⟩,⟨⟨Z732,Z6736,Z732,Z732⟩,⟨Z1641,(R (R Z7636 u44 44) u108 108),Z1641,Z1641⟩,(R u57 Z2947 57),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R Z6934 u6 6),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z7798 u44 44) u108 108),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,Z3208,Z5072⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5464 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7126,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2482 u108 108),Z3545⟩,⟨⟨(R Z640 u5 5),(R (R Z6206 u44 44) u108 108),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1505,Z7335,Z1505,Z1505⟩,(R (R Z2801 u117 117) u120 120),Z3859⟩,⟨⟨Z777,Z6790,Z777,Z777⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7663,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2981 121),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u82 Z1016 82),(R Z6988 u6 6),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2161,(R (R Z7822 u44 44) u108 108),Z2161,Z2161⟩,Z3265,Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5105 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1027 82),(R Z6996 u6 6),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z2193 u44 44),(R (R Z7828 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3270⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5587,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7138 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u121 Z2516 121),Z3574⟩,⟨⟨(R Z665 u69 69),Z6254,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1510,Z7340,Z1510,Z1510⟩,Z2806,Z3866⟩,⟨⟨(R Z802 u8 8),Z6826,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1752,(R (R Z7670 u44 44) u108 108),Z1752,Z1752⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5148 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R (R Z7019 u6 6) u44 44) u108 108),Z1095,Z1095⟩,(R Z2350 u38 38),Z3306⟩,⟨⟨Z459,Z5850,Z459,Z459⟩,⟨(R u91 Z1379 91),Z7180,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u82 Z2586 82),Z3644⟩,⟨⟨Z698,(R (R Z6508 u44 44) u108 108),Z698,Z698⟩,⟨Z1545,(R (R Z7377 u44 44) u108 108),Z1545,Z1545⟩,(R u56 Z2869 56),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6868 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1854,(R (R Z7712 u44 44) u108 108),Z1854,Z1854⟩,(R Z3103 u108 108),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z7041,Z1148,Z1148⟩,Z2388,Z3384⟩,⟨⟨(R u27 Z522 27),(R Z6056 u6 6),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z7236,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u56 Z2652 56),Z3721⟩,⟨⟨Z715,Z6682,Z715,Z715⟩,⟨(R u91 Z1592 91),Z7451,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2931 121),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u82 Z927 82),(R Z6913 u6 6),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7761,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,Z3186,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5376 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1202,Z7074,Z1202,Z1202⟩,Z2445,Z3469⟩,⟨⟨Z605,Z6107,Z605,Z605⟩,⟨(R u21 Z1455 21),(R (R Z7274 u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨⟨Z752,(R (R Z6757 u44 44) u108 108),Z752,Z752⟩,⟨Z1648,Z7648,Z1648,Z1648⟩,(R u57 Z2952 57),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z6942 u6 6),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2100 121),Z7803,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3234,Z5081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5113,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1031 82),(R Z7001 u6 6),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z2278 37),Z7837,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3276⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5677,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7153 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2547,Z3599⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6270,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1514,Z7351,Z1514,Z1514⟩,Z2824,Z3875⟩,⟨⟨Z810,Z6837,Z810,Z810⟩,⟨Z1765,Z7675,Z1765,Z1765⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5156 u36 36),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1110,(R Z7023 u6 6),Z1110,Z1110⟩,(R Z2355 u38 38),(R Z3315 u120 120)⟩,⟨⟨Z488,Z5958,Z488,Z488⟩,⟨(R u91 Z1383 91),Z7194,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2616,Z3665⟩,⟨⟨Z702,Z6558,Z702,Z702⟩,⟨(R u27 Z1559 27),(R (R Z7381 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 Z2873 56),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u82 Z910 82),Z6881,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1863,(R (R Z7716 u44 44) u108 108),Z1863,Z1863⟩,(R u57 Z3118 57),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5190,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1160 21),Z7049,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2398,Z3390⟩,⟨⟨(R u91 Z546 91),(R (R (R Z6074 u6 6) u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),(R (R Z7250 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u56 Z2660 56),Z3745⟩,⟨⟨Z722,(R Z6721 u6 6),Z722,Z722⟩,⟨Z1606,(R (R Z7468 u44 44) u108 108),Z1606,Z1606⟩,(R u121 Z2935 121),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u82 Z931 82),(R Z6922 u6 6),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7769 u44 44) u108 108),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,Z3198,Z5011⟩⟩,⟨⟨⟨Z182,Z5405,Z182,Z182⟩,⟨(R u56 Z1210 56),Z7110,(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2455,Z3508⟩,⟨⟨(R Z614 u108 108),(R (R Z6142 u44 44) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1495 u85 85),Z7280,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u56 Z2754 56),Z3823⟩,⟨⟨Z765,Z6767,Z765,Z765⟩,⟨Z1652,Z7654,Z1652,Z1652⟩,(R u121 Z2974 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R (R Z6975 u6 6) u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2134,Z7813,Z2134,Z2134⟩,Z3247,Z5088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5127,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,(R Z7010 u6 6),Z1040,Z1040⟩,(R u37 Z2290 37),(R u56 Z3282 56)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5736,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1331 u18 18),Z7159,(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R u82 Z2571 82),Z3616⟩,⟨⟨Z675,(R (R Z6322 u44 44) u108 108),Z675,Z675⟩,⟨Z1526,Z7359,Z1526,Z1526⟩,(R u56 Z2861 56),Z3881⟩,⟨⟨Z819,Z6846,Z819,Z819⟩,⟨Z1801,Z7680,Z1801,Z1801⟩,(R Z3075 u44 44),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5163,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,(R Z7027 u6 6),Z1135,Z1135⟩,(R (R Z2376 u102 102) u109 109),Z3326⟩,⟨⟨Z499,Z5990,Z499,Z499⟩,⟨(R u91 Z1388 91),Z7228,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2641,Z3689⟩,⟨⟨Z706,Z6590,Z706,Z706⟩,⟨(R u27 Z1570 27),Z7391,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 Z2877 56),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u82 Z916 82),(R Z6897 u6 6),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1868 u108 108),Z7745,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3155 u109 109) u117 117),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5214,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1182,Z7057,Z1182,Z1182⟩,(R u103 Z2417 103),Z3420⟩,⟨⟨Z565,(R Z6088 u6 6),Z565,Z565⟩,⟨(R u91 Z1424 91),(R (R Z7265 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2681,Z3752⟩,⟨⟨Z726,(R Z6726 u6 6),Z726,Z726⟩,⟨Z1631,(R (R Z7472 u44 44) u108 108),Z1631,Z1631⟩,(R u121 Z2942 121),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u82 Z935 82),(R Z6927 u6 6),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7779 u44 44) u108 108),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z3204,Z5066⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5431,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1238,Z7115,Z1238,Z1238⟩,Z2476,Z3519⟩,⟨⟨Z618,Z6190,Z618,Z618⟩,⟨Z1502,(R (R Z7300 u44 44) u108 108),Z1502,Z1502⟩,(R Z2778 u38 38),Z3835⟩,⟨⟨Z774,Z6776,Z774,Z774⟩,⟨Z1656,(R (R Z7660 u44 44) u108 108),Z1656,Z1656⟩,(R u121 Z2978 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z1008,(R Z6980 u6 6),Z1008,Z1008⟩,⟨Z2148,(R (R Z7819 u44 44) u108 108),Z2148,Z2148⟩,Z3262,(R Z5092 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5132,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z7015 u6 6),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2341,Z3294⟩,⟨⟨(R u65 Z443 65),(R Z5758 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1356,Z7167,Z1356,Z1356⟩,(R u82 Z2580 82),Z3635⟩,⟨⟨Z683,Z6481,Z683,Z683⟩,⟨Z1537,Z7371,Z1537,Z1537⟩,(R u56 Z2865 56),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z6864 u44 44) u108 108),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1847,(R (R Z7690 u44 44) u108 108),Z1847,Z1847⟩,(R Z3099 u108 108),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5172,Z88,Z88⟩,⟨(R u82 Z1139 82),(R Z7033 u6 6),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R (R Z2380 u102 102) u109 109),Z3353⟩,⟨⟨Z507,Z6022,Z507,Z507⟩,⟨(R u91 Z1392 91),Z7232,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2646,Z3696⟩,⟨⟨Z711,(R (R Z6640 u44 44) u108 108),Z711,Z711⟩,⟨(R u91 Z1585 91),Z7395,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2923 57),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u82 Z922 82),(R Z6906 u6 6),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u37 Z1883 37),(R (R Z7752 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3178,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5282,Z141,Z141⟩,⟨(R Z1197 u85 85),Z7064,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2438,Z3446⟩,⟨⟨Z592,(R Z6094 u6 6),Z592,Z592⟩,⟨(R u91 Z1428 91),Z7269,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2696 u120 120),Z3776⟩,⟨⟨Z733,Z6744,Z733,Z733⟩,⟨Z1642,Z7643,Z1642,Z1642⟩,(R u57 Z2948 57),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R Z6935 u6 6),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u103 Z2042 103),(R (R Z7799 u44 44) u108 108),(R u103 Z2042 103),(R u103 Z2042 103)⟩,Z3209,Z5073⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5481,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7129,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R Z2483 u108 108),Z3550⟩,⟨⟨(R Z642 u5 5),Z6210,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1506,(R (R Z7336 u44 44) u108 108),Z1506,Z1506⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3860⟩,⟨⟨Z784,Z6819,Z784,Z784⟩,⟨Z1712,Z7665,Z1712,Z1712⟩,(R u121 Z2982 121),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨(R u82 Z1018 82),(R Z6990 u6 6),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z2165 u108 108),(R (R Z7824 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u56 Z3266 56),Z5099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5106,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1028 82),(R Z6997 u6 6),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2219 u108 108),(R (R Z7830 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u56 Z3272 56)⟩,⟨⟨Z300,(R Z5608 u36 36),Z300,Z300⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7145 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u121 Z2529 121),Z3579⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6258,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1511,Z7341,Z1511,Z1511⟩,(R u56 Z2810 56),Z3868⟩,⟨⟨(R Z803 u8 8),Z6827,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7671 u44 44) u108 108),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5150 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1097 21),(R (R (R Z7020 u6 6) u44 44) u108 108),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R Z2351 u38 38),Z3309⟩,⟨⟨Z472,Z5851,Z472,Z472⟩,⟨(R u91 Z1380 91),(R (R Z7181 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u82 Z2587 82),Z3645⟩,⟨⟨Z699,Z6510,Z699,Z699⟩,⟨Z1551,(R (R Z7378 u44 44) u108 108),Z1551,Z1551⟩,(R u56 Z2870 56),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6871,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1856,(R (R Z7713 u44 44) u108 108),Z1856,Z1856⟩,Z3105,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5181,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1151 21),Z7042,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2389,Z3385⟩,⟨⟨(R u27 Z531 27),(R Z6060 u6 6),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),(R (R Z7241 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u56 Z2654 56),Z3724⟩,⟨⟨Z717,Z6688,Z717,Z717⟩,⟨(R u91 Z1597 91),(R (R Z7454 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2932 121),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u82 Z928 82),(R Z6915 u6 6),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7763,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,Z3192,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R Z5377 u36 36),Z175,Z175⟩,⟨(R u56 Z1205 56),(R (R Z7075 u44 44) u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2449,Z3470⟩,⟨⟨Z608,Z6124,Z608,Z608⟩,⟨Z1470,(R (R Z7275 u44 44) u108 108),Z1470,Z1470⟩,(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨⟨Z753,Z6760,Z753,Z753⟩,⟨Z1649,Z7649,Z1649,Z1649⟩,(R u57 Z2953 57),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z6944 u6 6),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2112 u97 97) u109 109),Z7804,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3236,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R (R Z7002 u6 6) u44 44) u108 108),Z1032,Z1032⟩,⟨(R u37 Z2281 37),Z7843,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u56 Z3278 56)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5695,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7154 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2553,Z3604⟩,⟨⟨Z671,Z6276,Z671,Z671⟩,⟨Z1517,Z7354,Z1517,Z1517⟩,(R u103 Z2849 103),Z3876⟩,⟨⟨Z813,(R (R Z6841 u44 44) u108 108),Z813,Z813⟩,⟨(R (R Z1787 u36 36) u39 39),Z7676,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z3052,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5158,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1132 82),(R Z7024 u6 6),(R u82 Z1132 82),(R u82 Z1132 82)⟩,Z2367,(R Z3316 u120 120)⟩,⟨⟨Z489,Z5962,Z489,Z489⟩,⟨(R u91 Z1384 91),(R (R Z7195 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2621,Z3666⟩,⟨⟨Z703,(R (R Z6574 u44 44) u108 108),Z703,Z703⟩,⟨(R u27 Z1560 27),(R (R Z7382 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 Z2874 56),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u82 Z911 82),Z6883,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1865 u108 108),(R (R Z7717 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 Z3132 121),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5191,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1162 21),Z7050,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2401,Z3412⟩,⟨⟨(R u91 Z548 91),(R (R (R Z6076 u6 6) u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),Z7252,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2662,Z3746⟩,⟨⟨Z723,(R Z6722 u6 6),Z723,Z723⟩,⟨Z1620,(R (R Z7469 u44 44) u108 108),Z1620,Z1620⟩,(R u121 Z2937 121),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u82 Z932 82),(R Z6924 u6 6),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7774,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z3199,Z5061⟩⟩,⟨⟨⟨Z187,Z5409,Z187,Z187⟩,⟨(R u56 Z1219 56),(R (R Z7111 u44 44) u108 108),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R Z2461 u44 44),Z3509⟩,⟨⟨(R Z615 u108 108),Z6146,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1498 u85 85),Z7284,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u56 Z2755 56),Z3828⟩,⟨⟨Z771,Z6771,Z771,Z771⟩,⟨Z1653,Z7656,Z1653,Z1653⟩,(R u121 Z2975 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z985,(R Z6976 u6 6),Z985,Z985⟩,⟨Z2135,Z7814,Z2135,Z2135⟩,Z3258,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5128 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1044 21),(R Z7011 u6 6),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z2291 37),(R u56 Z3284 56)⟩,⟨⟨(R u1 Z411 1),Z5737,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1347 82),Z7160,(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u82 Z2574 82),Z3620⟩,⟨⟨Z677,Z6453,Z677,Z677⟩,⟨Z1527,Z7360,Z1527,Z1527⟩,(R u56 Z2862 56),Z3883⟩,⟨⟨Z822,(R (R Z6856 u44 44) u108 108),Z822,Z822⟩,⟨(R u103 Z1808 103),Z7682,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z3076 u44 44),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5164,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1136,(R Z7028 u6 6),Z1136,Z1136⟩,(R (R Z2377 u102 102) u109 109),Z3339⟩,⟨⟨Z501,Z5994,Z501,Z501⟩,⟨(R u91 Z1389 91),Z7229,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2642,Z3690⟩,⟨⟨Z707,Z6616,Z707,Z707⟩,⟨(R u27 Z1571 27),Z7392,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 Z2878 56),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u82 Z918 82),(R Z6898 u6 6),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1869 u108 108),Z7746,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3158,(R (R Z4882 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5215,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,Z7060,Z1183,Z1183⟩,(R Z2431 u109 109),Z3433⟩,⟨⟨Z576,(R Z6089 u6 6),Z576,Z576⟩,⟨(R u91 Z1425 91),Z7266,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2687,Z3756⟩,⟨⟨Z728,(R Z6728 u6 6),Z728,Z728⟩,⟨Z1635,(R (R Z7473 u44 44) u108 108),Z1635,Z1635⟩,(R u121 Z2945 121),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z936,(R Z6928 u6 6),Z936,Z936⟩,⟨(R u103 Z2009 103),(R (R Z7780 u44 44) u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3206,Z5067⟩⟩,⟨⟨⟨Z191,Z5432,Z191,Z191⟩,⟨(R Z1249 u120 120),Z7116,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2477,Z3524⟩,⟨⟨Z621,Z6194,Z621,Z621⟩,⟨Z1503,Z7333,Z1503,Z1503⟩,Z2797,Z3854⟩,⟨⟨Z775,Z6777,Z775,Z775⟩,⟨Z1658,Z7661,Z1658,Z1658⟩,(R u121 Z2979 121),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R Z1011 u18 18),(R (R (R Z6985 u6 6) u44 44) u108 108),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2150,(R (R Z7820 u44 44) u108 108),Z2150,Z2150⟩,Z3263,Z5093⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5135,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z7016 u6 6) u44 44) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2342,Z3297⟩,⟨⟨(R u65 Z447 65),(R Z5760 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1363 27),Z7168,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u82 Z2582 82),Z3637⟩,⟨⟨Z684,Z6483,Z684,Z684⟩,⟨Z1538,Z7372,Z1538,Z1538⟩,(R u56 Z2866 56),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z6865 u44 44) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1848,Z7695,Z1848,Z1848⟩,Z3100,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5175,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1140 82),(R Z7034 u6 6),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2382,Z3355⟩,⟨⟨Z509,(R Z6034 u6 6),Z509,Z509⟩,⟨(R u91 Z1393 91),Z7233,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2647,Z3712⟩,⟨⟨Z712,(R (R Z6642 u44 44) u108 108),Z712,Z712⟩,⟨(R u91 Z1586 91),(R (R Z7427 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2926 57),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u82 Z924 82),(R Z6909 u6 6),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 Z1885 37),Z7757,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3179,(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5297,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1198 u85 85),Z7065,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2439,Z3447⟩,⟨⟨Z596,Z6102,Z596,Z596⟩,⟨(R u91 Z1429 91),Z7270,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2698 u120 120),Z3780⟩,⟨⟨Z739,Z6745,Z739,Z739⟩,⟨Z1643,Z7644,Z1643,Z1643⟩,(R u57 Z2949 57),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z964 91),(R Z6937 u6 6),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7800 u44 44) u108 108),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,Z3210,Z5076⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5487,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7133,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2485,Z3564⟩,⟨⟨(R Z643 u5 5),Z6222,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1507,Z7337,Z1507,Z1507⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3861⟩,⟨⟨(R Z798 u8 8),(R (R Z6822 u44 44) u108 108),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7667 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R u82 Z1019 82),(R Z6993 u6 6),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z2166 u108 108),(R (R Z7825 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3267,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5108,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1029 82),(R Z6999 u6 6),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2220 u108 108),(R (R Z7831 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u56 Z3273 56)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5674,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7150,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2537 u97 97) u117 117),Z3589⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6266 u44 44) u108 108),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1512,(R (R Z7346 u44 44) u108 108),Z1512,Z1512⟩,(R u56 Z2813 56),Z3873⟩,⟨⟨Z807,(R (R Z6832 u44 44) u108 108),Z807,Z807⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7672 u44 44) u108 108),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5154 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1099 21),(R (R (R Z7021 u6 6) u44 44) u108 108),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R Z2353 u38 38),(R Z3311 u120 120)⟩,⟨⟨Z481,Z5854,Z481,Z481⟩,⟨(R u91 Z1381 91),Z7185,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2594,Z3661⟩,⟨⟨Z700,Z6526,Z700,Z700⟩,⟨Z1553,(R (R Z7379 u44 44) u108 108),Z1553,Z1553⟩,(R u56 Z2871 56),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6872,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1857,(R (R Z7714 u44 44) u108 108),Z1857,Z1857⟩,(R u57 Z3106 57),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5182,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1152 21),(R (R Z7046 u44 44) u108 108),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2392,Z3386⟩,⟨⟨(R u91 Z541 91),(R Z6064 u6 6),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),Z7246,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2656,Z3742⟩,⟨⟨Z718,Z6702,Z718,Z718⟩,⟨(R u91 Z1598 91),(R (R Z7461 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2933 121),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u82 Z929 82),(R Z6917 u6 6),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7764,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3193,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R Z5379 u36 36),Z176,Z176⟩,⟨Z1206,Z7079,Z1206,Z1206⟩,Z2450,Z3472⟩,⟨⟨Z612,Z6126,Z612,Z612⟩,⟨Z1483,(R (R Z7276 u44 44) u108 108),Z1483,Z1483⟩,(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨⟨Z754,Z6761,Z754,Z754⟩,⟨Z1650,Z7650,Z1650,Z1650⟩,(R u57 Z2954 57),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R Z6973 u6 6),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2117,Z7806,Z2117,Z2117⟩,Z3245,Z5085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5116,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1033,(R Z7007 u6 6),Z1033,Z1033⟩,⟨(R u37 Z2284 37),Z7849,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u56 Z3279 56)⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z5708 u36 36),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1307,(R (R Z7155 u44 44) u108 108),Z1307,Z1307⟩,(R Z2563 u18 18),Z3613⟩,⟨⟨Z672,Z6286,Z672,Z672⟩,⟨Z1518,(R (R Z7355 u44 44) u108 108),Z1518,Z1518⟩,(R (R Z2854 u117 117) u120 120),Z3879⟩,⟨⟨Z815,Z6844,Z815,Z815⟩,⟨(R (R Z1788 u36 36) u39 39),Z7678,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R Z3073 u44 44),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5159,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1133 82),(R Z7025 u6 6),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2371,Z3317⟩,⟨⟨Z497,Z5966,Z497,Z497⟩,⟨(R u91 Z1385 91),Z7197,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2623,Z3668⟩,⟨⟨Z704,Z6578,Z704,Z704⟩,⟨(R u27 Z1565 27),Z7385,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u56 Z2875 56),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u82 Z913 82),(R Z6893 u6 6),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1866 u108 108),(R (R Z7741 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z3138 121),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5192,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1164 21),Z7051,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2406 u39 39),Z3413⟩,⟨⟨(R u91 Z550 91),(R Z6080 u6 6),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),Z7254,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u56 Z2665 56),Z3747⟩,⟨⟨Z724,(R Z6723 u6 6),Z724,Z724⟩,⟨Z1622,(R (R Z7470 u44 44) u108 108),Z1622,Z1622⟩,(R u121 Z2940 121),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u82 Z933 82),(R (R (R Z6925 u6 6) u44 44) u108 108),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7776 u44 44) u108 108),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z3200,Z5064⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5420,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1222 u8 8),Z7113,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2465,Z3510⟩,⟨⟨(R Z616 u108 108),Z6170,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1500,Z7287,Z1500,Z1500⟩,(R u56 Z2764 56),Z3829⟩,⟨⟨Z772,(R (R Z6772 u44 44) u108 108),Z772,Z772⟩,⟨Z1654,Z7657,Z1654,Z1654⟩,(R u121 Z2976 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z989,(R Z6977 u6 6),Z989,Z989⟩,⟨Z2137,Z7815,Z2137,Z2137⟩,Z3259,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5129,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1060 21),(R Z7012 u6 6),(R u21 Z1060 21),(R u21 Z1060 21)⟩,Z2329,Z3291⟩,⟨⟨(R u65 Z437 65),Z5751,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1350 82),Z7161,(R u82 Z1350 82),(R u82 Z1350 82)⟩,Z2578,Z3632⟩,⟨⟨Z678,Z6455,Z678,Z678⟩,⟨Z1530,(R (R Z7363 u44 44) u108 108),Z1530,Z1530⟩,(R u56 Z2863 56),Z3884⟩,⟨⟨(R Z824 u72 72),Z6861,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1815 u97 97),Z7683,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z3077 u44 44),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5165,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,(R Z7030 u6 6),Z1137,Z1137⟩,(R Z2378 u109 109),Z3351⟩,⟨⟨Z504,(R (R Z6002 u44 44) u108 108),Z504,Z504⟩,⟨(R u91 Z1390 91),Z7230,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2644,Z3691⟩,⟨⟨Z708,(R (R Z6630 u44 44) u108 108),Z708,Z708⟩,⟨(R u91 Z1580 91),Z7393,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 Z2879 56),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u82 Z920 82),(R Z6899 u6 6),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1870 u108 108),(R (R Z7748 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3174,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5221,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u85 85),(R (R Z7061 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2435,Z3441⟩,⟨⟨Z582,(R Z6091 u6 6),Z582,Z582⟩,⟨(R u91 Z1426 91),Z7267,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2693,Z3762⟩,⟨⟨Z729,(R Z6729 u6 6),Z729,Z729⟩,⟨Z1640,Z7477,Z1640,Z1640⟩,Z2946,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R Z6930 u6 6),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2011,(R (R Z7797 u44 44) u108 108),Z2011,Z2011⟩,Z3207,Z5071⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5443,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7124,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2481,Z3525⟩,⟨⟨(R Z639 u5 5),Z6198,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,Z7334,Z1504,Z1504⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3858⟩,⟨⟨Z776,Z6785,Z776,Z776⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7662,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2980 121),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z1014,(R Z6986 u6 6),Z1014,Z1014⟩,⟨Z2160,(R (R Z7821 u44 44) u108 108),Z2160,Z2160⟩,Z3264,Z5095⟩⟩⟩,⟨⟨⟨⟨Z35,Z5136,Z35,Z35⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z7017 u6 6) u44 44) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2345,Z3302⟩,⟨⟨(R u65 Z450 65),(R Z5776 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z7170,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u82 Z2583 82),Z3641⟩,⟨⟨Z687,Z6498,Z687,Z687⟩,⟨Z1539,Z7374,Z1539,Z1539⟩,(R u56 Z2867 56),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z6866 u44 44) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1850,(R (R Z7698 u44 44) u108 108),Z1850,Z1850⟩,(R Z3101 u108 108),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5176,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R Z7036 u6 6),Z1141,Z1141⟩,Z2383,Z3359⟩,⟨⟨Z510,(R Z6038 u6 6),Z510,Z510⟩,⟨Z1394,Z7234,Z1394,Z1394⟩,(R u56 Z2648 56),Z3718⟩,⟨⟨Z713,Z6656,Z713,Z713⟩,⟨(R u91 Z1590 91),Z7432,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2929 57),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u82 Z925 82),(R (R (R Z6910 u6 6) u44 44) u108 108),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z7759,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,Z3180,(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5354,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1200 u85 85),Z7066,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2443,Z3449⟩,⟨⟨Z602,Z6105,Z602,Z602⟩,⟨(R u91 Z1430 91),(R (R Z7272 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2699 u120 120),Z3784⟩,⟨⟨Z747,Z6746,Z747,Z747⟩,⟨Z1646,(R (R Z7645 u44 44) u108 108),Z1646,Z1646⟩,(R u57 Z2950 57),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R (R Z6939 u6 6) u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u57 Z2067 57),(R (R Z7801 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3219,(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5493,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7134,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2486 u108 108),Z3570⟩,⟨⟨(R Z644 u5 5),Z6224,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1508,Z7338,Z1508,Z1508⟩,(R (R Z2804 u102 102) u117 117),Z3862⟩,⟨⟨(R Z799 u8 8),Z6823,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7668 u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R (R Z6994 u6 6) u44 44) u108 108),Z1021,Z1021⟩,⟨(R Z2167 u108 108),(R (R Z7826 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3268,Z5101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19005 ok19005)

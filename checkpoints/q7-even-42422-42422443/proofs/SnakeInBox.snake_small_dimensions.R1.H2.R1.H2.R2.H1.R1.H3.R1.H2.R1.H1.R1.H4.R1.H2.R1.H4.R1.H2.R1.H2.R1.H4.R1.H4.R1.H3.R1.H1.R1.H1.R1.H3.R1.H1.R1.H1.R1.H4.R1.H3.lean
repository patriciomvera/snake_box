import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s36649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889394241) (lf 140748226822176) (lf 57349)) (node (lf 105014032031887) (lf 1008901983707070510) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671697289372) (lf 1144046261109768278) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 53332555735073) (lf 84671790792716) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 92919001391241) (lf 3522863) (lf 140750642741316) (lf 92919001391241)) (node (lf 3154452519) (lf 9150422813661565763608) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 891811142845382682) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 666610817155891214) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 3342687) (lf 140753461313646) (lf 29139004497941)) (node (lf 11879702695) (lf 1080956280149180446) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998018190) (lf 14764925020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303419363505) (lf 7231817312605183361044) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85232590957989897410068490) (lf 783712101566103580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515687) (lf 9371810775139363586092) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 792708306576998408) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 7305793443383040573466) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597573) (lf 3318163) (lf 107763951239216) (lf 1597573)) (node (lf 53328528793625) (lf 131956428898400) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 1144046262183510118) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 7231916387398939181068) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3391803) (lf 120959567364166) (lf 112710479126669)) (node (lf 3288670247) (lf 7895918118056491204636) (lf 3288670247) (lf 3288670247)) (node (lf 5436383241) (lf 891811144321777712) (lf 5436383241) (lf 5436383241)) (node (lf 68726792478821) (lf 8781370833098833657870) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6641530511650192507012) (lf 3162479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 9371954882630858309662) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327672045637) (lf 630578719991365640) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 8781370836397368541204) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069845) (lf 1008913529518686238) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543145) (lf 9372062976718496792620) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 8191246156226359771144) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 84669375315994) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 120958090969136) (lf 4630683653)) (node (lf 106113677910161) (lf 6862891440528599253016) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691323553) (lf 135798813491208) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 891789697402585100) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124972175) (lf 3342661) (lf 14898937936) (lf 113810124972175)) (node (lf 12550791341) (lf 1080958479038251036) (lf 12550791341) (lf 12550791341)) (node (lf 1925325) (lf 990899682174271556) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167084) (lf 891790796914212878) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429708439) (lf 3539321) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849681) (lf 1080962877890134056) (lf 132503030849681) (lf 132503030849681)) (node (lf 9003002017000365523092) (lf 7231790284410349322248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131061) (lf 8781541973183208931348) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223348365) (lf 131956428505099) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629402) (lf 1144046258425413678) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664186958) (lf 8191345235418162102280) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17249050845) (lf 1153006175592972314) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 8191246189211708604484) (lf 11208302727)) (node (lf 1335331) (lf 1080956279746527256) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 891811142040076302) (lf 680003) (lf 680003)) (node (lf 1108016365720846534) (lf 9396092940) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 720655664502898824) (lf 3342675) (lf 140746079141968) (lf 720655664502898824)) (node (lf 15906250925) (lf 8486340029205837201436) (lf 15906250925) (lf 15906250925)) (node (lf 5436465223) (lf 135802974437446) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 122055320911886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101715094446217) (lf 107213659177000) (lf 101715094446217) (lf 101715094446217)) (node (lf 417811) (lf 9298167911833444024360) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 8117261021547782684680) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 8781641052375011262484) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 131951865495580) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980074677) (lf 9298276008120105762874) (lf 16980074677) (lf 16980074677)) (node (lf 140202699579551) (lf 8190993956846249820172) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 8707745996286051516448) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548869) (lf 141304358904001) (lf 8781641058972081029152) (lf 548869)) (node (lf 122608365592719) (lf 131953878761530) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 1117024664016584800) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695200) (lf 8781343810401557757964) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 756688309476966532) (lf 3326257) (lf 999906876395864132) (lf 756688309476966532)) (node (lf 6912532487) (lf 9150593950447406153752) (lf 6912532487) (lf 6912532487)) (node (lf 1035945575865442498) (lf 12013748250) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960547) (lf 7305604285601620901902) (lf 7449960547) (lf 7449960547))) (node (node (lf 46732801187861) (lf 3424615) (lf 9445732885811436437596) (lf 46732801187861)) (node (lf 97318524477583) (lf 1080958479172468766) (lf 97318524477583) (lf 97318524477583)) (node (lf 102157552558725185994768402) (lf 974952) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837104) (lf 8117261028144852451348) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102815008776339) (lf 878307490923020316) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466535) (lf 9371909854331165917228) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 8781442887394336833544) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833435) (lf 8191237158922709663770) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1335443) (lf 3383707) (lf 8707746005082144538672) (lf 1335443)) (node (lf 53330676293661) (lf 1117018061578109028) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 8117360102938608271372) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 3350935) (lf 130855172161606) (lf 918828891648401540)) (node (lf 7046766601) (lf 6346436651858344083484) (lf 7046766601) (lf 7046766601)) (node (lf 1477237857080344584) (lf 12013928496) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1639370194860933164) (lf 8117360104038119899150) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681343016) (lf 6641602578033813061672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509764628) (lf 8707493781512778776584) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023635) (lf 8707655917696434176020) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 878304193193394216) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 8264952088618760306734) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 990866690986868744) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020102025499227619436) (lf 120956614574106) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 130853695766576) (lf 13221568645)) (node (lf 123705863938201) (lf 8486204919017992585240) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953526433) (lf 98415418343432) (lf 12953526433) (lf 12953526433)) (node (lf 134156258156770) (lf 891789699013197836) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 927837191354318991) (lf 3539273) (lf 17180917840) (lf 927837191354318991)) (node (lf 102266259734690) (lf 7895990175650529263644) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794243) (lf 1071964475467087940) (lf 1794243) (lf 1794243)) (node (lf 9298240007367613317292) (lf 891790798524825614) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619751945) (lf 3391869) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607913) (lf 9297996775047603634216) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104422856248672278) (lf 8117233999950018412552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 999880487445594132) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682637) (lf 1135043458626453624) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325083) (lf 9150422829054728552500) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424395685918) (lf 999873891047030792) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980484317) (lf 96767761055776) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 13153992772) (lf 13355835527)) (node (lf 3557105699) (lf 1080958478769815576) (lf 3557105699) (lf 3557105699)) (node (lf 1728707) (lf 135799216144398) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 8191345237617185357836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 792721505079361672) (lf 3408215) (lf 129757136912476) (lf 792721505079361672)) (node (lf 11879686285) (lf 1080969474154692636) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 1466448) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 140747018862606) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 828750302635278484) (lf 16107307019) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466515) (lf 9150611973642008690728) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 8781343808202534502408) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 7231844337501482516506) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572614550798358) (lf 131951999713310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953493677) (lf 9298167925027583557696) (lf 12953493677) (lf 12953493677)) (node (lf 9371954918371161194654) (lf 7231790286609372577804) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099733975230) (lf 108862389141536) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548871) (lf 9482770506747171700928) (lf 8781650066171335786528) (lf 548871)) (node (lf 8191210140627843104910) (lf 1116998270368809024) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 9372063005305799114848) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 720652911562194956) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 122891) (lf 3506485) (lf 9445804930211334963268) (lf 122891)) (node (lf 15503532199) (lf 1135039057694261272) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1062947928685772826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 693632414920163342) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 3228009) (lf 8781713149551467921500) (lf 99516071190675)) (node (lf 11745419407) (lf 8264979101420431556638) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 17180917879) (lf 14698602707) (lf 14698602707)) (node (lf 1007715) (lf 6493974571253223391252) (lf 1007715) (lf 1007715))) (node (node (lf 981886983952629915) (lf 1026927927893983260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023615) (lf 9371954890327439704108) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 8117450172732132589576) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 891797393983979546) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3178765) (lf 8117459201921619902512) (lf 872488965)) (node (lf 10625756967207516225564) (lf 138554572406908) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862583857) (lf 1112473779482869768) (lf 70922862583857) (lf 70922862583857)) (node (lf 1876069) (lf 882782498147827724) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 3506497) (lf 9445723866517553774662) (lf 9961448981879698046982)) (node (lf 101716705222793) (lf 7084306414808068325404) (lf 101716705222793) (lf 101716705222793)) (node (lf 647179) (lf 1112497972765573188) (lf 647179) (lf 647179)) (node (lf 139104396091627) (lf 7305793436785970806798) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838725143) (lf 3539315) (lf 5838725143) (lf 5838725143)) (node (lf 1369129474381414440) (lf 8486276985408123666472) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134705007206597) (lf 78074452492296) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 107762072190996) (lf 2056371) (lf 2056371))) (node (node (lf 10805813403) (lf 864785690951942188) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 7896071250339426730030) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1071931485487497224) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 130852219371546) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 882786900221427845) (lf 3326229) (lf 8707854091473201627184) (lf 882786900221427845)) (node (lf 123705863905425) (lf 6346391613663047041048) (lf 123705863905425) (lf 123705863905425)) (node (lf 17248559265) (lf 891789696731340812) (lf 17248559265) (lf 17248559265)) (node (lf 134156258156740) (lf 990868890010124300) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 97316511015053) (lf 3260747) (lf 1071977664975962192) (lf 97316511015053)) (node (lf 128655344124066) (lf 9297942725255005323292) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832738501) (lf 135802974240838) (lf 14832738501) (lf 14832738501)) (node (lf 69826438324271) (lf 9530114062) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330428896601853558792) (lf 3359103) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497320616) (lf 9371810772940340330536) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976533143) (lf 8781316786604770230280) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 1153002877057892372) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345237) (lf 774702708455473176) (lf 14832345237) (lf 14832345237)) (node (lf 12819325083) (lf 1080990366486544436) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862871) (lf 1062924286098735112) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 8707655924293503942688) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1122313) (lf 3277089) (lf 1062957271447371844) (lf 1122313)) (node (lf 6778331141) (lf 9297942723055982067736) (lf 6778331141) (lf 6778331141)) (node (lf 11953940565910645915652) (lf 882803943187972116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032807) (lf 9445723834631716569100) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812127763) (lf 3195229) (lf 129757271130206) (lf 1812127763)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 135804450734160) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 8781641049076476379150) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269787) (lf 878300893584719896) (lf 1269787) (lf 1269787)) (node (lf 12416622741) (lf 1135039058768003112) (lf 12416622741) (lf 12416622741)) (node (lf 14967070931) (lf 87970057289736) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 7231916395095520575514) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014166282395) (lf 131952670801960) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123821) (lf 1117024661869101120) (lf 16980123821) (lf 16980123821)) (node (lf 1843297) (lf 8117234002149041668108) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 87967910199328) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9482761497348356702400) (lf 1153009474127855648) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 131955623592020) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341855) (lf 1117024664285020260) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564941984) (lf 720652913172807692) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1206988890263601156) (lf 3424567) (lf 108858631127110) (lf 1206988890263601156)) (node (lf 15503581351) (lf 9372080980121890029592) (lf 15503581351) (lf 15503581351)) (node (lf 7047094343) (lf 10737836064) (lf 7047094343) (lf 7047094343)) (node (lf 1958123) (lf 720654011073822734) (lf 1958123) (lf 1958123))) (node (node (lf 99516071190661) (lf 3244397) (lf 1153043558988316766) (lf 99516071190661)) (node (lf 131403384938639) (lf 1080969474288910366) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1062971569863491678) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 87970862596116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 878296495940796446) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 9150620983040286703660) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 9445615746041636225032) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816731) (lf 8781541976481743814682) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 999895880608383024) (lf 1409392645)) (node (lf 123705863954589) (lf 1144052853481914492) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806492703664705503264) (lf 1112497968739041288) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315726437) (lf 882782499758440460) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370723245044522893318) (lf 3195205) (lf 1153030364848783430) (lf 81605370723245044522893318)) (node (lf 101166412513416) (lf 9297915703657241051164) (lf 101166412513416) (lf 101166412513416)) (node (lf 12175328519692063621130) (lf 135802840023108) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057627309) (lf 882783599270068238) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (node (lf 97318524493969) (lf 6862972514117985091624) (lf 97318524493969) (lf 97318524493969)) (node (lf 1098999269653364932) (lf 8781289765007005958152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 8781532965983954173972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230805) (lf 1116999922454822970) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416524441) (lf 9150548926545760272430) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 9127657480) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719069) (lf 8781641055673546145818) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617368583) (lf 3490073) (lf 1071953475720249392) (lf 2617368583)) (node (lf 8265006124671624773784) (lf 6420223625954293252120) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933327044768) (lf 135799081926668) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214755541699262988326) (lf 1071933684510752780) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 88520417976457) (lf 3211601) (lf 1071978764487606352) (lf 88520417976457)) (node (lf 59926672416781) (lf 9150395794262824747036) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 16577511494) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538449985582) (lf 1062927584633421838) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827363070096) (lf 8486466136592473571368) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1108007568553853078) (lf 7231817306008113594376) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 130851816718356) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 756690508969213980) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953542813) (lf 8486511182484352008250) (lf 12953542813) (lf 12953542813)) (node (lf 140202833862815) (lf 7231763265011608305676) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985967) (lf 107762877497376) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 92919001325703) (lf 3309861) (lf 122058944790596) (lf 92919001325703)) (node (lf 10773348923201055637508) (lf 7822257240352062128152) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 954875284410613892) (lf 990890334245060628) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738601) (lf 1071933684510949388) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 3162463) (lf 15972810856) (lf 10403111059)) (node (lf 61026049777679) (lf 1117024659453181980) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893165199) (lf 12013338704) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762097385646) (lf 1062927584633618446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85231410240267290920763402) (lf 1116999920173121560) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 466967) (lf 1080959579623637036) (lf 466967) (lf 466967)) (node (lf 16846119067) (lf 8707583853505326350344) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 8117360110635189665818) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282383) (lf 1026915282704957484) (lf 105014166282383) (lf 105014166282383)) (node (lf 16979959965) (lf 9372062987713613070400) (lf 16979959965) (lf 16979959965)) (node (lf 70925010329681) (lf 6493947545257412608012) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808577) (lf 122056528871456) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 90117) (lf 70926620958785) (lf 8191345248612301635616) (lf 90117)) (node (lf 122606218076303) (lf 1026916382216585262) (lf 122606218076303) (lf 122606218076303)) (node (lf 1135012671294636188) (lf 1080989269927690336) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 70925010313249) (lf 8117261023746805940236) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 6198790635083801870468) (lf 3178801) (lf 8191345268403510935620) (lf 6198790635083801870468)) (node (lf 6912548903) (lf 9297996766251510611992) (lf 6912548903) (lf 6912548903)) (node (lf 6912925767) (lf 98416626106394) (lf 6912925767) (lf 6912925767)) (node (lf 7449976939) (lf 8707529813608332689422) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3440993) (lf 999920070535397468) (lf 46731190542357)) (node (lf 12819243183) (lf 7895981169550786134046) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 14898937907) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419347121) (lf 7305604288900155785236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87421711769747) (lf 878297595318222876) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 8412670155297269645356) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 96766150443016) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 882790194729222170) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1204359) (lf 3449251) (lf 8117450194722365145136) (lf 1204359)) (node (lf 53330676293663) (lf 1117015862554853472) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 1135043461646352504) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 7305703363693911605260) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3440955) (lf 122059079008326) (lf 112711552868493)) (node (lf 3825606697) (lf 8264852999531353325596) (lf 3825606697) (lf 3825606697)) (node (lf 7046995977) (lf 1112497971423395888) (lf 7046995977) (lf 7046995977)) (node (lf 68726792478765) (lf 7305703364793423233038) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822122132367603810436) (lf 3211631) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 1080989265498505246) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995510293) (lf 76974940848136) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 8117360107336654782484) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069837) (lf 131954482855966) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543129) (lf 9372080991117006307372) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 891787499989942280) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019293) (lf 1062934181703188506) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 565253) (lf 3260687) (lf 122057602613296) (lf 565253)) (node (lf 123705863954577) (lf 7084252369413516525592) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744817) (lf 12013600776) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681093) (lf 108861046964236) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 783713206245908614) (lf 3162439) (lf 852048) (lf 783713206245908614)) (node (lf 15772016813) (lf 9150359765465805717532) (lf 15772016813) (lf 15772016813)) (node (lf 1695939) (lf 999906881429028932) (lf 1695939) (lf 1695939)) (node (lf 8855504637150434525356) (lf 108861181181966) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (node (lf 97318390276241) (lf 7896044225443127574568) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098999269653250196) (lf 7305577260705321746440) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566565) (lf 9445624759837960749076) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805813397) (lf 131956428505155) (lf 10805813397) (lf 10805813397)) (node (lf 1414197357364863026) (lf 7896044232040197341236) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 105784551419033653416149022) (lf 990866691792273416) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 8781713113267584204826) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 891820485338775620) (lf 13355786375)) (node (lf 319523) (lf 9150341748868272947224) (lf 319523) (lf 319523)) (node (lf 811075) (lf 78070694699022) (lf 811075) (lf 811075)) (node (lf 1108016365720846502) (lf 129751768203276) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 792713258540826760) (lf 3391829) (lf 1071986461069115472) (lf 792713258540826760)) (node (lf 1417357) (lf 9150422815860589019164) (lf 1417357) (lf 1417357)) (node (lf 6376005711) (lf 1062958375723958342) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 9530310670) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715631349897) (lf 94567664214060) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482931) (lf 9371954888128416448552) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 8191047997842755108872) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 999880488116797460) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 756691608480841758) (lf 52228882915343) (lf 52228882915343)) (node (lf 12550774941) (lf 8486466149786613104704) (lf 12550774941) (lf 12550774941)) (node (lf 140202699514015) (lf 8781289767206029213708) (lf 140202699514015) (lf 140202699514015)) (node (lf 140203773386943) (lf 8781532972581023940640) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 90119) (lf 141304224751857) (lf 9445723845626832846880) (lf 90119)) (node (lf 7010483411371519295630) (lf 1008911879311720512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 1135039062526099552) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976316379168) (lf 6493974566855176880140) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 756688309946753158) (lf 3375413) (lf 8781650085962545086532) (lf 756688309946753158)) (node (lf 11342766243) (lf 9298167903037351002136) (lf 11342766243) (lf 11342766243)) (node (lf 963883583311200390) (lf 16577151002) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255299691) (lf 693632413309550606) (lf 8255299691) (lf 8255299691))) (node (node (lf 83417800140907063963435012) (lf 3457383) (lf 1062970465587101788) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 9371720695450234617886) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 2023528) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541424) (lf 8191048004439824875540) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 120409073901723) (lf 954870333855924252) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466519) (lf 8412724198492798189612) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 7305793433487435923464) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 882790196339834906) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597587) (lf 3178761) (lf 8781532981377116962864) (lf 1597587)) (node (lf 53330676293657) (lf 1144039659342381156) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 806221308240166920) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 8191147079233580695564) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828892453732493) (lf 3375425) (lf 140750776959046) (lf 918828892453732493)) (node (lf 57728186064937) (lf 6420223628153316507676) (lf 57728186064937) (lf 57728186064937)) (node (lf 1477237857751449608) (lf 98418102698032) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1639378441399517228) (lf 8191147080333092323342) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369121227842879528) (lf 7084324435803647606824) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 121510330785989) (lf 8781280757807751200776) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023603) (lf 8781442893991406600212) (lf 2023603) (lf 2023603))) (node (node (lf 51129237020685) (lf 1008913530189774888) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526453) (lf 8264979110216524578862) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 999873890375827464) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14020102025499227619420) (lf 122056126218266) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 140749300564016) (lf 10000375941)) (node (lf 106113677893777) (lf 1080949682676662296) (lf 106113677893777) (lf 106113677893777)) (node (lf 17248559289) (lf 135798813687816) (lf 17248559289) (lf 17248559289)) (node (lf 129757741859012) (lf 8707754992490189996044) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 927837191354310790) (lf 3162443) (lf 999920069864292432) (lf 927837191354310790)) (node (lf 128654538801314) (lf 8264925057125391384604) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925315) (lf 108857020432435) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 8707754993589701623822) (lf 1957999) (lf 1957999))) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030800529) (lf 8265006128515753967656) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104419007622332438) (lf 8191020976244990836744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 81370840432660) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832378013) (lf 702645114417414168) (lf 14832378013) (lf 14832378013)) (node (lf 1532059) (lf 9297996781644673400884) (lf 1532059) (lf 1532059)) (node (lf 123710025195735) (lf 8707863076682223829000) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131228) (lf 8117360113933724549152) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 990899676335702084) (lf 13355901063)) (node (lf 6778331171) (lf 9150359763266782461976) (lf 6778331171) (lf 6778331171)) (node (lf 1859779) (lf 12013649934) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 990868890815528972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3473751) (lf 130856648556636) (lf 1204243)) (node (lf 15906250925) (lf 8412670146501176623132) (lf 15906250925) (lf 15906250925)) (node (lf 7449731143) (lf 974928) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 8191345238716696985614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 828746454143238280) (lf 16107307075) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 1080990365681238056) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 9445426594857286320136) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 7305631313796454940698) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550765582) (lf 774711504548495400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953493661) (lf 9371954901322555981888) (lf 12953493661) (lf 12953493661)) (node (lf 9371954918371161129118) (lf 7305577262904345001996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881518900173848766) (lf 10738073632) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 286739) (lf 9482770506747171569856) (lf 9445732852826087604256) (lf 286739)) (node (lf 8191210140627843072142) (lf 1135012668878323776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 9372081019704308629600) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 87970325725196) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 221195) (lf 3522869) (lf 13288210502) (lf 221195)) (node (lf 11745419427) (lf 1144046256949018648) (lf 11745419427) (lf 11745419427)) (node (lf 5436399685) (lf 882803943993278496) (lf 5436399685) (lf 5436399685)) (node (lf 1941739) (lf 8707556835206096961550) (lf 1941739) (lf 1941739))) (node (node (lf 117108257235091) (lf 3309929) (lf 9445795936206219739228) (lf 117108257235091)) (node (lf 12819226767) (lf 8486340030305348829214) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 999920075568562268) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 7231844334202947633172) (lf 1007699) (lf 1007699))) (node (node (lf 981886983818403986) (lf 1035935127148740636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1368215) (lf 8486529189186280128556) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 8191237149027105013768) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 108861986488346) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 8781541988576371720240) (lf 1409359877)) (node (lf 10625756967207516209176) (lf 139654084034686) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35737953509409) (lf 806241099449761800) (lf 35737953509409) (lf 35737953509409)) (node (lf 59930162520133) (lf 107761535320076) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9961593097067773902854) (lf 3522881) (lf 999907975907491910) (lf 9961593097067773902854)) (node (lf 828759099802173576) (lf 7822176177757792567324) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745539) (lf 107757508788275) (lf 745539) (lf 745539)) (node (lf 139104127639781) (lf 882783597659455502) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526761) (lf 1080958479843557416) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330671253) (lf 8117206978352254140424) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 8117450179329202356244) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 878304193998700596) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526441) (lf 8265006131814288850990) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701915) (lf 1152996279988125704) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980599021) (lf 140747824168986) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1105927) (lf 3375385) (lf 8781641067768174051376) (lf 1105927)) (node (lf 123708011454617) (lf 6862900447727854010392) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 891811141905858572) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 999876089399083020) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992841) (lf 3293515) (lf 1153042459476590672) (lf 88520417992841)) (node (lf 1417261) (lf 6862999529118679597084) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 13288128563) (lf 15906480325) (lf 15906480325)) (node (lf 69826438291503) (lf 990869989521752078) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855234388183685070992) (lf 8265096200508301541416) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108007568553951430) (lf 9445399573259522048008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549845) (lf 120956211920916) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832345229) (lf 1008889889079164952) (lf 14832345229) (lf 14832345229)) (node (lf 16845889723) (lf 1144046258828066868) (lf 16845889723) (lf 16845889723)) (node (lf 123710025162911) (lf 1071931485487693832) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726655) (lf 8781442900588476366880) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 2751668233) (lf 3326241) (lf 1071964470836330564) (lf 2751668233)) (node (lf 6778429485) (lf 6862999526919656341528) (lf 6778429485) (lf 6778429485)) (node (lf 125908377247941) (lf 98416223453204) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500754985) (lf 999876090070286348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10134659219) (lf 3244381) (lf 130856782774366) (lf 10134659219)) (node (lf 26941189316623) (lf 1080987066340999196) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 122052099571763) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 9445723835731228196878) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 32437673631771) (lf 878304192119652376) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443154581) (lf 1144046258022760488) (lf 16443154581) (lf 16443154581)) (node (lf 16846151899) (lf 8117288043145546956808) (lf 16846151899) (lf 16846151899)) (node (lf 13872496543863466164280) (lf 7305703371390492999706) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326811) (lf 1144006673993547816) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980123805) (lf 1135039060378615872) (lf 16980123805) (lf 16980123805)) (node (lf 53332690051153) (lf 8191020978444014092300) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 1062937480238071840) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 8781713116566119088160) (lf 1106053)) (node (lf 35736342749213) (lf 1008923973939626070) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 1135039062794535012) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668512) (lf 8707583855704349605900) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1206988891270258698) (lf 3473719) (lf 1062958370958999622) (lf 1206988891270258698)) (node (lf 15503515783) (lf 6420178592157042720796) (lf 15503515783) (lf 15503515783)) (node (lf 5436399625) (lf 12013797408) (lf 5436399625) (lf 5436399625)) (node (lf 1925347) (lf 87970459942926) (lf 1925347) (lf 1925347))) (node (node (lf 117108257235077) (lf 3260781) (lf 8781713150650979549278) (lf 117108257235077)) (node (lf 131404458745999) (lf 1080987066475216926) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 5239505895649074839560) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 8117288049742616723476) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 878300893987373086) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 1117024660526923820) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 891787498379329544) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816699) (lf 10335420442) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 106501) (lf 3326221) (lf 96764003221552) (lf 106501)) (node (lf 88521357598865) (lf 5829873772398985314328) (lf 88521357598865) (lf 88521357598865)) (node (lf 11806492703664302850080) (lf 74772159815688) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 3227973) (lf 8781713137456840015942) (lf 87420906365063)) (node (lf 828759099802173576) (lf 9371702679952213475356) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695949) (lf 13153894451) (lf 1695949) (lf 1695949)) (node (lf 139104127590605) (lf 8707745986390446866446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 8264925063722461151272) (lf 132503030849705) (lf 132503030849705)) (node (lf 990909030104334484) (lf 9445372551661757775880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 891794095449096212) (lf 2007157) (lf 2007157))) (node (node (lf 10537361549) (lf 1008922877850550356) (lf 10537361549) (lf 10537361549)) (node (lf 16711622825) (lf 9298122879135705120814) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 129751499767816) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249050869) (lf 999883786651680794) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4764852231) (lf 3522841) (lf 891820483728162884) (lf 4764852231)) (node (lf 8265006124671624773776) (lf 6862945483724127797272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1597507) (lf 9395658764) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1152998479011381260) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 97316510998665) (lf 3260753) (lf 1153043558988234832) (lf 97316510998665)) (node (lf 7315234829) (lf 7896044218846057807900) (lf 7315234829) (lf 7315234829)) (node (lf 15906480269) (lf 990900781685899334) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538181550126) (lf 1071934784022380558) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88520954929289) (lf 3539327) (lf 88520954929289) (lf 88520954929289)) (node (lf 434227) (lf 8412724196293774934056) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 7305604282303086018568) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 140747421515796) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165851) (lf 864776900026302492) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980123835) (lf 1080987068354265146) (lf 16980123835) (lf 16980123835)) (node (lf 140202699612375) (lf 7305550241306580729868) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 8117450185926272122912) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 84122371432581) (lf 3359023) (lf 13154189380) (lf 84122371432581)) (node (lf 10773348927599370584068) (lf 8264979098121896673304) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 1026932878448541828) (lf 882803943590625306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258153) (lf 8781713105571002810380) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161240211) (lf 3211615) (lf 17180917864) (lf 14161240211)) (node (lf 61027123585039) (lf 1135039057962696732) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040845519) (lf 16576741456) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 1152999578523205646) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590831888008332066826) (lf 878288799225069596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123072213014) (lf 1080962878158569516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 8781370829800298774536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8191147086930162090010) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326799) (lf 1035922481959714860) (lf 122606352326799) (lf 122606352326799)) (node (lf 864793395117523100) (lf 9372081002112122585152) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332689952801) (lf 7231817308207136849932) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023611969) (lf 10738270240) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 990879885931806752) (lf 155653)) (node (lf 122608365592731) (lf 131953073455150) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 1080990369439334496) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 8191048000041778364428) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 684626317392527492) (lf 3211569) (lf 990899677141106756) (lf 684626317392527492)) (node (lf 6912532515) (lf 8265006119719660945432) (lf 6912532515) (lf 6912532515)) (node (lf 98531217821735768159698950) (lf 84670381948954) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742819) (lf 6493947546356924235790) (lf 7315742819) (lf 7315742819))) (node (node (lf 29138736029701) (lf 3490145) (lf 8707863122861712195676) (lf 29138736029701)) (node (lf 11879702671) (lf 8264916051025648255006) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 852019) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541484) (lf 693635711844433940) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 8265105209906579554348) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 8117360100739585015816) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 107762474844186) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335431) (lf 3514795) (lf 8191237171017337569328) (lf 1335431)) (node (lf 35736342732825) (lf 1144037460319125600) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 1144050660901109880) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 792710505600253964) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523460) (lf 3506491) (lf 13288407110) (lf 774704907479523460)) (node (lf 3288670217) (lf 8412426952121298173980) (lf 3288670217) (lf 3288670217)) (node (lf 7047094281) (lf 98418102501424) (lf 7047094281) (lf 7047094281)) (node (lf 68726792429613) (lf 792711605111881742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622121) (lf 1144046257351671838) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 8190984947447971807240) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056439) (lf 8191147083631627206676) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 1135014319085289502) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705081) (lf 6862999539014284247086) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 8781541966586139164680) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492573) (lf 1071941381092147226) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 11812012080) (lf 9463472261)) (node (lf 88521223381137) (lf 7895909108658213191704) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744801) (lf 16577003528) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079493) (lf 8117459182130410602508) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 927828394321764486) (lf 3375433) (lf 15838576720) (lf 927828394321764486)) (node (lf 12550774947) (lf 6641611578635998052380) (lf 12550774947) (lf 12550774947)) (node (lf 1794255) (lf 107764152860740) (lf 1794255) (lf 1794255)) (node (lf 9298240007368015970476) (lf 8117459183229922230286) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 8264979106917989695528) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 666607517010395144) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 9932767252) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682645) (lf 1117015865977405536) (lf 121506840682645) (lf 121506840682645)) (node (lf 11585104751532957909018) (lf 8264979113515059462196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664186910) (lf 8781641045777941495816) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16980549869) (lf 7231916398394055458848) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10134610055) (lf 3326235) (lf 8781541999571487998020) (lf 10134610055)) (node (lf 1368227) (lf 9297915701458217795608) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 98415820800014) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 130851279847436) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 792721505079378060) (lf 3490133) (lf 122060555403356) (lf 792721505079378060)) (node (lf 1941677) (lf 9297996768450533867548) (lf 1941677) (lf 1941677)) (node (lf 7449747535) (lf 1153057307581481030) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 129751902421006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6789122479188201341064) (lf 123154966773827) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 8486529186987256873000) (lf 1532083) (lf 1532083)) (node (lf 6107586587) (lf 693629116385280008) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 8781650059574266019860) (lf 2040055) (lf 2040055))) (node (node (lf 52228882882575) (lf 1008893187614048286) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980074669) (lf 1080987068756918336) (lf 16980074669) (lf 16980074669)) (node (lf 9371954918371161194702) (lf 5682263784414951669772) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106334) (lf 9445615759235775758368) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 155655) (lf 141304224751809) (lf 999887085186564128) (lf 155655)) (node (lf 8191075032088930599054) (lf 1026926277821235264) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 1144046261780856928) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 7231844329804901122060) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 756688309946753156) (lf 3391797) (lf 1071964470836527172) (lf 756688309946753156)) (node (lf 11745435815) (lf 9371954879332323426328) (lf 11745435815) (lf 11745435815)) (node (lf 1035941177349128326) (lf 990890334647713818) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 84671925010446) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 3506535) (lf 1071977664976060508) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 1080959578684112926) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 15839158380) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525040) (lf 693635713455046676) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 837756402579759250) (lf 963877533110681628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564839) (lf 8486511174787770613804) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 882780299124572168) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255266875) (lf 8781532969282489057306) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597603) (lf 3211529) (lf 891809488611885104) (lf 1597603)) (node (lf 10625612834976808796184) (lf 131956831551590) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 806222407751811080) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 8781442889593360089100) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828892453707908) (lf 3408193) (lf 990900776652734534) (lf 918828892453707908)) (node (lf 57727649128457) (lf 6641584557038233780252) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 1062947930162167856) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 792711606722494478) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 3391859) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381430828) (lf 8264916056523206393896) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510330785941) (lf 5460875831733246869512) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 7305793440084505690132) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397525) (lf 131952670171176) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622761) (lf 8486340039101441851438) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 74773770665992) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14020088513050675347548) (lf 10335617050) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3227925) (lf 8191345257408394657840) (lf 13221601413)) (node (lf 123705863938193) (lf 9150287705672744402968) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953460897) (lf 806241099718197260) (lf 12953460897) (lf 12953460897)) (node (lf 134155788370116) (lf 8781541968785162420236) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 79724190736521) (lf 3195211) (lf 120953259130960) (lf 79724190736521)) (node (lf 128655344124076) (lf 8486285986010308657180) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925339) (lf 108863664291910) (lf 1925339) (lf 1925339)) (node (lf 69826438324327) (lf 8781541969884674048014) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10330320810210796666888) (lf 3441021) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607889) (lf 1080969474959999016) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248573974) (lf 666607518621007880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114389) (lf 1062930883168305172) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537312397) (lf 711652313672171544) (lf 10537312397) (lf 10537312397)) (node (lf 2056379) (lf 8486367063997741006900) (lf 2056379) (lf 2056379)) (node (lf 140202833862875) (lf 8781650052977196253192) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 8191147090228696973344) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3178785) (lf 999906875724660804) (lf 13356032135)) (node (lf 3557138473) (lf 9297933715856727310360) (lf 3557138473) (lf 3557138473)) (node (lf 1613893) (lf 98415820996622) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 8707854071681992327180) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812111379) (lf 3490135) (lf 140752253354076) (lf 1812111379)) (node (lf 130304007577741) (lf 1080980469271134236) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 2023504) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 990869990327156750) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 828750302635278472) (lf 878287699444989976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639445) (lf 9150620980841263448104) (lf 3825639445) (lf 3825639445)) (node (lf 16846135515) (lf 7231844327605877866504) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 87971265249306) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615255) (lf 1008898685172187176) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123829) (lf 1080989267780206656) (lf 16980123829) (lf 16980123829)) (node (lf 9371954918370892693662) (lf 666609716033650700) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9408965512754617893054) (lf 990879885126402080) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548883) (lf 9482770506746634698944) (lf 1062937480238268448) (lf 548883)) (node (lf 8191210140077751713934) (lf 1144019868133081152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 1080990369707769956) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 8117288045344570212364) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1155085) (lf 3359031) (lf 990900775847329862) (lf 1155085)) (node (lf 15503515811) (lf 9298275989428408090648) (lf 15503515811) (lf 15503515811)) (node (lf 7047012421) (lf 1112496870838009888) (lf 7047012421) (lf 7047012421)) (node (lf 16040943843) (lf 8781343811501069385742) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136283283) (lf 3178861) (lf 9445804943405474496604) (lf 117110136283283)) (node (lf 16040583343) (lf 9150422816960100646942) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 120953259130931) (lf 14698569875) (lf 14698569875)) (node (lf 1007667) (lf 7305631310497920057364) (lf 1007667) (lf 1007667))) (node (node (lf 981886983952621714) (lf 1116999920441557020) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023575) (lf 1080989266438029356) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 882780300735184904) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 8117459189826991996954) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 73733) (lf 3244301) (lf 11811815472) (lf 73733)) (node (lf 88521357631641) (lf 1135043455203901560) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862469153) (lf 882803942382665736) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315693667) (lf 8117450174931155845132) (lf 7315693667) (lf 7315693667))) (node (node (lf 9961593105863866925062) (lf 3547567) (lf 8781650087062056714310) (lf 9961593105863866925062)) (node (lf 101166882300070) (lf 8264898035527627112476) (lf 101166882300070) (lf 101166882300070)) (node (lf 876611) (lf 107764152664132) (lf 876611) (lf 876611)) (node (lf 132507057823917) (lf 107761669537806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 9297933724652820332584) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206549) (lf 8190993954647226564616) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859763) (lf 8191237155624174780436) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 1116999922052169780) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526425) (lf 8486367060699206123566) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 120955406614536) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599005) (lf 8191345245313766752282) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 999895881279586352) (lf 1006706695)) (node (lf 123708011454609) (lf 1080950782188306456) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 1112497969007476748) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 76972793921548) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 97316511015049) (lf 3342667) (lf 122052770775120) (lf 97316511015049)) (node (lf 3288702989) (lf 8264952078723155656732) (lf 3288702989) (lf 3288702989)) (node (lf 13758931085) (lf 13289021510) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538450182222) (lf 999877188910710798) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330428900450345582600) (lf 3408255) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827497320592) (lf 1080980470076440616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951382) (lf 5903651732698609958920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 9932963860) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117288054694580748428) (lf 131951597060120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16845856923) (lf 8486466146488078221370) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862863) (lf 8781713103371979554824) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634747966) (lf 7305793446681575456800) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740061028098481635332) (lf 3195173) (lf 1153029265336959044) (lf 9740061028098481635332)) (node (lf 10773132750418941853700) (lf 8264952076524132401176) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 125908377182341) (lf 135799618797588) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274537) (lf 8707863078881247084556) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403094675) (lf 3277149) (lf 140752387571806) (lf 10403094675)) (node (lf 61027123601455) (lf 9371954881531346681884) (lf 61027123601455) (lf 61027123601455)) (node (lf 14966972615) (lf 122057803939920) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 999877189581914126) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50031738724379) (lf 954870333587488792) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098979476296319124) (lf 9372080988917983051816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070875) (lf 8191075019440519381000) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283577) (lf 792718202181648410) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521357582479) (lf 864785696119324716) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980025517) (lf 1144046259633373248) (lf 16980025517) (lf 16980025517)) (node (lf 70925010329693) (lf 666609717644263436) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 1153009474127659040) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 7305793455477668479024) (lf 1204357)) (node (lf 53328528793629) (lf 1026943870007279712) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 1117024664419237990) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652128) (lf 8781370831999322030092) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 9887652997285959254020) (lf 3522871) (lf 1071965570347958342) (lf 9887652997285959254020)) (node (lf 8486285992611741450374) (lf 6641539521041959993372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047012361) (lf 10738393120) (lf 7047012361) (lf 7047012361)) (node (lf 2056427) (lf 720654012684435470) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 9150593953745941037086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995624981) (lf 5903588682303826657288) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056437) (lf 8191075026037589147668) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521691) (lf 878304192522305566) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 1144046258291195948) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 108860778528776) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 990876586591518746) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 1062946276331094064) (lf 4630618117)) (node (lf 106113677910169) (lf 6420169582758764707864) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575585) (lf 98415418146824) (lf 12953575585) (lf 12953575585)) (node (lf 64328745918533) (lf 8781532961585907662860) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 96216999387271) (lf 3260741) (lf 9445804931310846591046) (lf 96216999387271)) (node (lf 101166882300040) (lf 8412490002516081475612) (lf 101166882300040) (lf 101166882300040)) (node (lf 1679555) (lf 13154803780) (lf 1679555) (lf 1679555)) (node (lf 139104127590573) (lf 8781532962685419290638) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 3473785) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783057) (lf 6862999535715749363752) (lf 106114751783057) (lf 106114751783057)) (node (lf 1098999269653364884) (lf 5682263782215928414216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 108861583835156) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 1117009268907638868) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 1080987067548958766) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 130851011411976) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224653533) (lf 8707863086577828479002) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3162395) (lf 108864805060676) (lf 9597689991)) (node (lf 8265006124671624741008) (lf 7084306412609045069848) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 565315) (lf 12013633548) (lf 565315) (lf 565315)) (node (lf 127008828350631) (lf 120955675049996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 97317584773261) (lf 3293521) (lf 129749620686928) (lf 97317584773261)) (node (lf 1450157) (lf 8264979100320919928860) (lf 1450157) (lf 1450157)) (node (lf 1062970472097415308) (lf 999907980940656710) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735787) (lf 1152999578523009038) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520954912905) (lf 107212987154443) (lf 88520954912905) (lf 88520954912905)) (node (lf 483379) (lf 8486511172588747358248) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 693629114774667272) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 8191345242015231868948) (lf 991351) (lf 991351))) (node (node (lf 18144022421519) (lf 1008892088102420508) (lf 18144022421519) (lf 18144022421519)) (node (lf 12550840493) (lf 9150593969139103825978) (lf 12550840493) (lf 12550840493)) (node (lf 122610245099679) (lf 639588118269378572) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887615) (lf 8191237162221244547104) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92918464454789) (lf 3440943) (lf 129755526299716) (lf 92918464454789)) (node (lf 10773348927599370633220) (lf 8412553050711841521688) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1026937276495052932) (lf 1112496870435356698) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032745) (lf 5682263785514463297550) (lf 8121032745) (lf 8121032745))) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 130857722298476) (lf 7748434236364146507923)) (node (lf 11142328850567662002214) (lf 1144046257217454108) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 14764703795) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363565) (lf 8781713106670514438158) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85232590957989897477251082) (lf 878294296783290396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515699) (lf 9150449846254446313516) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 7231916385199915925512) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 792718203792261146) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122608365609119) (lf 131952939237420) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135012671697354924) (lf 1144046260975550548) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 70925010329633) (lf 7305604284502109274124) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590881) (lf 129753110380576) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286725) (lf 141304359002305) (lf 8707854082677108604960) (lf 286725)) (node (lf 122606218043535) (lf 131953476108340) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 9371981940512506298464) (lf 4362592315) (lf 4362592315)) (node (lf 12986944728738600452128) (lf 693631315408535564) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 756683911430455428) (lf 3309873) (lf 8781641078763290329156) (lf 756683911430455428)) (node (lf 6912598055) (lf 1080987066072563736) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 135800021450778) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 7231817309306648477710) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801155093) (lf 3514795) (lf 8781650099156684619868) (lf 46732801155093)) (node (lf 16040468655) (lf 8412490003615593103390) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1466472) (lf 6107586579) (lf 6107586579)) (node (lf 132507124990128) (lf 84672327663636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120407194837147) (lf 878304192388087836) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 1080981569856520236) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 8191147077034557440008) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 8117450182627737239578) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597575) (lf 3547567) (lf 882802290967740464) (lf 1597575)) (node (lf 53328528777241) (lf 131956697333860) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 1144052859924365436) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 96766418878476) (lf 15772459235) (lf 15772459235))) (node (node (lf 918820095555379332) (lf 3522875) (lf 129755660517446) (lf 918820095555379332)) (node (lf 7046832169) (lf 8486213928416270598172) (lf 7046832169) (lf 7046832169)) (node (lf 1477224662940811272) (lf 135801497845808) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1639378441399517284) (lf 96766553096206) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 6420241649148895789096) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 630578721601978376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023651) (lf 792714905257377812) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521685) (lf 878296496611885096) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825541145) (lf 7896017207143898185774) (lf 3825541145) (lf 3825541145)) (node (lf 8265136760400524181660) (lf 9127460872) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727329366109) (lf 1153006175592775706) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 129754184122416) (lf 10000343173)) (node (lf 106113677893785) (lf 8264843990133075312664) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953526449) (lf 990890333439754248) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820260036) (lf 8191246158425383026700) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 927837190414786694) (lf 3424585) (lf 15972810832) (lf 927837190414786694)) (node (lf 12550791331) (lf 6862972507520915324956) (lf 12550791331) (lf 12550791331)) (node (lf 1925327) (lf 1062957276212330564) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 8191246159524894654478) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 8486340035802906968104) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 81372987424776) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 990873288056635412) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805813389) (lf 1135030264486920288) (lf 10805813389) (lf 10805813389)) (node (lf 1564859) (lf 8486340042399976734772) (lf 1564859) (lf 1564859)) (node (lf 105785658228184424664121374) (lf 9445723832432693313544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980549853) (lf 792721500716531744) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 9445624786226239815748) (lf 11208351879)) (node (lf 1859747) (lf 8264916047727113371672) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 78073312182286) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 140746884644876) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 792721505079378056) (lf 3359063) (lf 14764802140) (lf 792721505079378056)) (node (lf 15906218125) (lf 8265006121918684200988) (lf 15906218125) (lf 15906218125)) (node (lf 5436465167) (lf 655411) (lf 5436465167) (lf 5436465167)) (node (lf 132507191861423) (lf 130851414065166) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 720660063086346376) (lf 125357412974692) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466531) (lf 1080989266169593896) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 8707556831907562078216) (lf 8255135771) (lf 8255135771)) (node (lf 2089207) (lf 1071938082557460500) (lf 2089207) (lf 2089207))) (node (node (lf 52231030431759) (lf 1026907586123563038) (lf 52231030431759) (lf 52231030431759)) (node (lf 16980074653) (lf 9150593972437638709312) (lf 16980074653) (lf 16980074653)) (node (lf 8265145767599913156766) (lf 5903624713299868942348) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106302) (lf 891800692518862880) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286727) (lf 9482770506747171700960) (lf 8707863089876363362336) (lf 286727)) (node (lf 8191210140627843104918) (lf 131954281414720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 9298276029010826690656) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 7305631306099873546252) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 106507) (lf 3424565) (lf 1153029265337155652) (lf 106507)) (node (lf 11342766215) (lf 1117024659184746520) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575395639430) (lf 135800021647386) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726115) (lf 8191048001141289992206) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371454885892) (lf 3539303) (lf 1153042459476688988) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 6862999530218191224862) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 15973376110) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 8781343814799604269076) (lf 958547) (lf 958547))) (node (node (lf 981871590655615122) (lf 1008913529384468508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564823) (lf 1080987067414741036) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 107761266884616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 9445615755937240875034) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 873787397950718084) (lf 3227913) (lf 108863462883376) (lf 873787397950718084)) (node (lf 10625756950164884652056) (lf 136355549151352) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738356162593) (lf 806225706286743560) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 7305793435686459179020) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171471) (lf 3440961) (lf 8781641079862801956934) (lf 1171471)) (node (lf 97318121824393) (lf 6862945485923151052828) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 891820490371940420) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 8781442890692871716878) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5838675991) (lf 3424627) (lf 5838675991) (lf 5838675991)) (node (lf 1369129474381430824) (lf 8412490009113151242280) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 117112149942421) (lf 7231763262812585050120) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 882786896194338836) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 1135014319756378152) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 9150422825756193669166) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 1062924286098538504) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050875) (lf 129752707727386) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 990888682024828976) (lf 13221666949)) (node (lf 106113677861009) (lf 9297861658262689251352) (lf 106113677861009) (lf 106113677861009)) (node (lf 17248559281) (lf 882803942651101196) (lf 17248559281) (lf 17248559281)) (node (lf 1099008066820260036) (lf 9395896332) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 88520417992845) (lf 3244363) (lf 1062970465587003472) (lf 88520417992845)) (node (lf 128655344107682) (lf 1080959578549895196) (lf 128655344107682) (lf 128655344107682)) (node (lf 1053962173398220994) (lf 108859637760070) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 61030076833839) (lf 9445624756539425865742) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10330428900450345598996) (lf 3539325) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7084346957107568115856) (lf 9298023796645367906344) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122609976631495) (lf 8707529810309797806088) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 1071938082557263892) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572181645) (lf 756688309945958424) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845856923) (lf 1080987067951611956) (lf 16845856923) (lf 16845856923)) (node (lf 123710025195679) (lf 9445732839631948070920) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023824991) (lf 792721502327144480) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 7305658333200028598407) (lf 3211553) (lf 107759119499332) (lf 7305658333200028598407)) (node (lf 6778429481) (lf 6862972505321892069400) (lf 6778429481) (lf 6778429481)) (node (lf 6778691653) (lf 806229005626982420) (lf 6778691653) (lf 6778691653)) (node (lf 57731273498665) (lf 8781641047976964751372) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5570207763) (lf 3178845) (lf 14899019870) (lf 5570207763)) (node (lf 15906218125) (lf 8486466129995403804700) (lf 15906218125) (lf 15906218125)) (node (lf 7449862223) (lf 120958292295760) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 8707854072781503954958) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828750302635262088) (lf 878288798956634136) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363716797751741530132) (lf 1117024660258488360) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832853147) (lf 720650712538939400) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 8117288053041151606810) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357615247) (lf 1026913083681701928) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953428125) (lf 1080990367291850816) (lf 12953428125) (lf 12953428125)) (node (lf 9371950412022486253726) (lf 81373255860236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105473) (lf 999887084515360800) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548899) (lf 9482770504547611443392) (lf 1071944679627227168) (lf 548899)) (node (lf 1318945) (lf 1026937272937513044) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 9150621013826612281444) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095008) (lf 8191075021639542636556) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1206980094170578948) (lf 3408183) (lf 999907975236288582) (lf 1206980094170578948)) (node (lf 11745419399) (lf 9372062965723380514840) (lf 11745419399) (lf 11745419399)) (node (lf 4765294601) (lf 98417028759584) (lf 4765294601) (lf 4765294601)) (node (lf 16846282987) (lf 7231844330904412749838) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525703317) (lf 3195245) (lf 1071978764487688286) (lf 117108525703317)) (node (lf 16040452239) (lf 9297996769550045495326) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 135804450832476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 720657309608706068) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 1080990365949673516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218715) (lf 8781532959386884407304) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816747) (lf 891797395594592282) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 990888681219424304) (lf 4630585349)) (node (lf 88521357631633) (lf 1144050654458658936) (lf 88521357631633) (lf 88521357631633)) (node (lf 11806492703664705568800) (lf 891811141637423112) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 59930430971973) (lf 8191237151226128269324) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9961593105864873598986) (lf 3178821) (lf 1071965570348154950) (lf 9961593105864873598986)) (node (lf 96768366002312) (lf 1080956280014962716) (lf 96768366002312) (lf 96768366002312)) (node (lf 876635) (lf 107760126132292) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 8191237152325639897102) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893319) (lf 3408249) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 9371720700947792756776) (lf 106114751783081) (lf 106114751783081)) (node (lf 134704470204565) (lf 639585920856735752) (lf 134704470204565) (lf 134704470204565)) (node (lf 1728691) (lf 882786897804951572) (lf 1728691) (lf 1728691))) (node (node (lf 10537361557) (lf 1035935129162006586) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 1080980470479093806) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 122054918258696) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719085) (lf 990876587396923418) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1543626759) (lf 3424537) (lf 8781650074967428808752) (lf 1543626759)) (node (lf 7084274890716363292816) (lf 6346436649659320827928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197630113) (lf 98415686582284) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798886) (lf 1062926485121794060) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 97317584773263) (lf 3178833) (lf 1062971565098647632) (lf 97317584773263)) (node (lf 7315267629) (lf 8486313007608072929308) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 13288529990) (lf 15906611405) (lf 15906611405)) (node (lf 13503516619794991923246) (lf 78072305549326) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954929301) (lf 3441023) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 9298113868637915480104) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108003719927611542) (lf 6493947543058389352456) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547861) (lf 129752305074196) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 711654512695427100) (lf 1302559) (lf 1302559)) (node (lf 12953542829) (lf 9150548933142830039098) (lf 12953542829) (lf 12953542829)) (node (lf 123710025097375) (lf 6493893502061884063756) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634616894) (lf 882793493264105504) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 84122371432583) (lf 3227941) (lf 120959433146436) (lf 84122371432583)) (node (lf 10773348927599370633250) (lf 9150395792063801491480) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1026937276964839618) (lf 12013699092) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121032805) (lf 8781650055176219508748) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161191059) (lf 3342685) (lf 15838576744) (lf 14161191059)) (node (lf 61026184060943) (lf 9298194926834138529820) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714439) (lf 122053777408080) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 8781650056275731136526) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673615379) (lf 1008913529116033048) (lf 32437673615379) (lf 32437673615379)) (node (lf 516153) (lf 7822203208151649861676) (lf 516153) (lf 516153)) (node (lf 14698569883) (lf 720650714149552136) (lf 14698569883) (lf 14698569883)) (node (lf 140754200477940) (lf 96767358402586) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 122606352326807) (lf 1008900884195442732) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980025501) (lf 9298276011418640646208) (lf 16980025501) (lf 16980025501)) (node (lf 53332690051105) (lf 5903651734897633214476) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808609) (lf 120957017227296) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 882802289357127728) (lf 1335429)) (node (lf 35736342749209) (lf 1035951069262037088) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 1135039062928752742) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 9445453618654073847820) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3359035) (lf 1153030364848586822) (lf 95118293082253)) (node (lf 1384489) (lf 6862900449926877265948) (lf 1384489) (lf 1384489)) (node (lf 7047094341) (lf 882803945067020336) (lf 7047094341) (lf 7047094341)) (node (lf 1941613) (lf 8707583856803861233678) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 3342701) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 9298167906335885885470) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 6493884492663606050824) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 720657311219318804) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 954870333990141982) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 8117459179931387346952) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 999883785980477466) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 172037) (lf 3211535) (lf 1071953475720052784) (lf 172037)) (node (lf 123705863954585) (lf 6641530511643681980440) (lf 123705863954585) (lf 123705863954585)) (node (lf 17248559295) (lf 74774777298952) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 9445615748240659480588) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938927759) (lf 3293509) (lf 14764703824) (lf 96217938927759)) (node (lf 11745468579) (lf 8486276978811053899804) (lf 11745468579) (lf 11745468579)) (node (lf 1794253) (lf 13154312260) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167116) (lf 9445615749340171108366) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 3506553) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 8264952085320225423400) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098995421161226388) (lf 5903624711100845686792) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131109) (lf 8117459186528457113620) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345243) (lf 1117010368419266646) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 9150593962542034059310) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 140746616209416) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249050861) (lf 8781650062872800903194) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 10134560903) (lf 3195163) (lf 8117459212916736180292) (lf 10134560903)) (node (lf 8265006124671490523280) (lf 8264898033328603856920) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 581699) (lf 98415686778892) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 122055186694156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 97317584773257) (lf 3342673) (lf 130849266532432) (lf 97317584773257)) (node (lf 11879686285) (lf 8412553052910864777244) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 108863664488518) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 120955809267726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349909) (lf 107212988088350) (lf 101715631349909) (lf 101715631349909)) (node (lf 417827) (lf 1080987067146305576) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 84671522357256) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 990873288862040084) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165847) (lf 1026906486611935260) (lf 52229017165847) (lf 52229017165847)) (node (lf 12550840477) (lf 9150620990736868098106) (lf 12550840477) (lf 12550840477)) (node (lf 140202699612319) (lf 78074720927756) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358756543) (lf 882793494874718240) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92919001325701) (lf 3457327) (lf 130855037943876) (lf 92919001325701)) (node (lf 1368103) (lf 8486340027006813945880) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 891797393312735258) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004648) (lf 666610815545278478) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1220629) (lf 3318163) (lf 140753327095916) (lf 1220629)) (node (lf 11142328850567594819598) (lf 6862945487022662680606) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 14765416540) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107185) (lf 5903651739295679725588) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957988797898440714) (lf 783712100156669963) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564857) (lf 9298023798844391161900) (lf 1564857) (lf 1564857)) (node (lf 68725987057755) (lf 7305703361494888349704) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754200477880) (lf 8781442897289941483546) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 87421577519247) (lf 1144008873016803372) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135012671697354908) (lf 9150621006130030886998) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 70925010313297) (lf 693631313797922828) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590849) (lf 130852622024736) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p36649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2362425c94510954abe85184f11d854ab6298852b25214aae21587e8a5530ecc15a48c79276231a426c93310994a9e49c890290bb21744a188b6a54b11ac34d84cea5471a7494f52a184ce00ba94fc69b0e714a7642e894310d94a6e02e80cd018d4a6618b9270a3f315a48fc5297819a460a94ac05d008a03340434873915221ca949d291099d477e3b591dea5231a5c34a8738a51f07ec91a528d85a20094065528b865a08c417881d7019546d685a909d09de425a85ac4e509c642d2471d1b511c5495e0f99256a5130efc16752878aea0642942c26705a148d63089234a5071f8c2f549898fb61bda4bdc97b04822622940c56924d9479e0d791e7014d49fe2fa858ea4fb0dac13e51e7897e063a258c4b1095a479a93dc15d010949e600e8192a4ef14642c852758aea065241dc8a9107521c64928870a4e7251447852718d321bda937c69905a200b4267526d8d32133a935c0cb24d3017407452678ad21f6c30685eaa4cb017406680c4a4c703d48ce526180ba034c062525f8062493a92ec3bf24b71a64168525981ea495e2ba818ea4ab136406781c9014d494e0188098a4a3221c46e524f895e48b2926c4bf0976492e3b587670bc949261c487350cc5491e30290eca48b072c12f524381ae490618780c6a47f07ec90f523d8796064291dc19b241203b48f14863924a218a91cc60121d548de38086f6a46b1f6c2f55233809202223d7c7af0f761ce2918c063091948be1539174a45b489c04c4445888a11541cb522b897a48a61b48367005d489e89a86aaa44b48148945223a1ca18047fc522182c602128b9c031055a45ca90fc317019548760a3822b01120a7c198521b90321b944095219862e031a90bc5ff2101221e47f8886a42b07ec2f35213892642aa908c4db0159483e233912b072e1234247828b09ea00bc2898554a41b0584044520b809e13442998478a2bf135c8af5209811e00e40d28096a40f021c04283b902d148160fa81f9072d480e01c809d226a1aa248ec8ff123917b626a80ac8bd317b426285e8a4031b8c36e84cea3ff04f42aa51af8ece10948d747e98ece1fa241ec1cb038614f2415c83d128620aa8fece0b03463f2a8fdc38306fe08528fcc60f0b55235646a84b8a3ef20ec45488de905f24cc41751f5907e47ce4a289168ef70ef43bd51f1883e202422c4f7983523de21e2c35d02e60f128f7c35d078947b61c1837f041525464a989508ef31d941dd8778a3d7158c0f1817aa3d30e3c22c51e781da05ea8f2d1dd013122e64a288b8a3c705ec8f0d1391061477e2858556a3bb20ec45488c0a3b723e44a188d6913f254c44f488f83463c02411c88f0786208c4514d55834635528ecc2910cc9475e09885050a950846108836ea3ab04048dbd1b706dd474e3b28778a3a31d943bd51cf883a11628e6c76507761dea8e2c4290de9239e8e288e691271d541ba4827904e224a1b7c35b06dd472e3b3878f0fc947264a588e29ed306847b451c7a37e05428e2c9531269470e084858502e63c228e0c8af127324ec49c51bf904a24fa108c88d126d0836106838f042137de0d08df6a37b08bc41991bb928a21ba459c827116524a67db8e6b0336401242bc93b10ad242e494890aa3731d943a783b10ef146de8d9814ea36b252c42a492b90a6053a414c82912561c628d9c88d10a946c63128664911b252c44651af8f361fa244ac829112a0dea77fc1a91dfd3c6e3ac837490b3068c0cd8f1a904b209442c51ad86ca1d9c3cd873886eb0d8c1ba51ab8f0e0f0a8d4c95311cd469e3c787e6a34b071412f51a1a34204328d1c13902d5468645e884f924a213a8cfc50b0a7d46762b7818ea3371dac09c850b0aa946663b2874b22fd465e3968648a3271d948c9517b8eca45ea328c769052a18b4331464b8e3a1cbc29e416f8c961c7c328416782de0e0c0b351958f7a20642d2919387761d343be519197e2308c3fa8c24a31f07cc8c6c0f5031d462e0e49189809a029a8c3c1c11227012c05348219042244a8c2c919117724cc45d454d8ec615328c1c4d90096073c053477f876e1dfa893c04d224d1236233848c8a871d942a15181809a1354054454387761dfa29dc53b0e42150a43fc92910fd05b609c816c857b0a4433342b7856e0e0415e517f87761df28bec3bd0efd45ee1de877ca2f30a643128662a2ef1d2c3bb517580760b548b9c09922e30cac8b7c833128a22128b6c0c5018e021c0428141084e0ee4895516b860e1bd28b4c6370d51459e41b9165924a23d28b1c639055209e28b0c7510e71457e34984cea2bb1a34267515b85ce1b0a8acc15d024121e647f8878a2af148c2c851558ae21ce21e4c3c903e206328a9c2f7016945462ba84cea26700ec8998099811e02623bdc7490ef502d604880b4a29f010c153863b04f1453618280c6a297021c042914987720ad28a3c3b508b145164a5892c9187250c4615143829208ba8a0c05b016944fe418913d928620f289dc15b072d44e64a1885ca26f217c4a2883ea26b247447f8838a26709e441a8877926621da898c6390d5144be2c187450f5524164838904a25b101c1e1c35d078544ae3b48291072d44a627f80caa24f135423d5125877204e42ab911f02d613d4031848ca24730743378b6ea2430a44331511f827215525ffc7610ec62ffa88ec06b0921) (ReplayFast.packedGroup 6 0x4de625d84c70d850dee485837aa6ef21dc41a809ca6eb142c2aa53738d1a1bfc361533389e64cca25cc86309714dc631886c2a6df03ac0bf536d8aba163289dc16322754dae46093699076025a9b3c949091d4d9626986450d8e1d4c23f532d88ae18441aa83590606480c0ad81f72659217642e935ea30b01048c2536380c602129b0c7db0bc94d7e07681a102f54d7609d813f005d4d6e89e80b2a6b3218c42180b2a6af03b40bd53558f4a1aba9a9c6a10b21217642e8508a6a3098492d515189f645429a7c2f101694d3623c934b8eae192205cd13701714d26318851908fd4d1e031802ea68b133449d52898f4a1aaa430c0ed0abe024443082f1016a20fc42f801926060984944486185960b3413083bf103e21840bf53438c6209e29a0c4bb014d4cfe4128152a67b23bc2c6533b81ba4cda8c2c6a9230a142299cc2df0149462626a9188a66f0b7c8c053358fae22a44ab533380aa454a998c1a301354cbe06f845704ad4cb622b80df04b94cae0d6918ca65310dc45088aca64f1bec2f486530a8a1212992c4f900d20bc406553238abe05f2990c52f0e714c7e22b870106ad4c76453895aa63706ac01c809ca633013c23f5317896e163a947c1ad251d151e00f82ca8a3b15d449d45098a4611c2077c51d0a8e03bc28453158e9618943245313802609e2988c7db10294c3e0ad9202a61b23fc36b530b8092018c0435305a272157c982817aa61314642c65307a272157c0bf9305802a2262981c55f01da05fa229c44108a54c060188096a58f057496352ff89a2013c299847ea5fb158c4a252fb80aa02ca97cc2d924a5055e0ab815f072d4bde27b848aa5eb035c18784ff01914bce02a80b4a5a7131c16552c589f201a490c529989f201a4065528f81ea048a946c099000202d2941c2f72281499e0f1892d2477003405952358d060bdc36c5203855e0ac41cb51eb89f201a406251e380aa475e418913d016946d62689248a32b0efc8b6c4ff2519449626b9194a16b01748b646978e4a1a5a4a9c0932475252e04792029293142c89249458072478a4a1c4ff258924ee27d9234926713fc947493189f64a0a497c76323ad24b604991ea90b3067c42c46598ec2196232bc7610cad11c622e847087830d741e045498ec615223b8c75d0ee11dbe3ae876e8ee71d743b9454b8ec6152a3ebc75f0fad1f563af87d4890b117c2424181812606020bcc09302f105fe049817e82fb024c0be417b812605ea05bc091016d02c604880b08173024405c40b3812202ca04bc08f012d026e047809a813b023c04e48cf919e46d2490c4ff2531241e27e92d2919f138485a48b589f6499a453c8b5114d220645a888090b722d442d48a99276233a44bc93b112d2196454886490a322a442848479152211a465c945119500664a2801890eb251443a48ed920e23b2472c90711c924464a5892c91f3252c4a448a19296228243dc95310f5219e4a98866903f24cc40f48e19266244244cc9431131206e4a1881a91a7250c49048d1928623e238cc9310e31233e49787188a13238428444b991a212e2466c8cf0971232e46684b89137234c25c4899919612e21bdc89b06f5225e44c837a903b225c1bd4019903a006240fc81f0031206e40d8018a28313b40489140a493012423d477b8eca1dea8ecc76923b147fe28991fea34f1d9c8d351b18ed246c28bec76522f945de3b291768eff1d943bf517f8eca45fa8bcc76922f10af63b482bc8923119c248448988ce122288ec46722391f963b387e48fdb1d9c3f647e78ece1f9a28bc4690a2d1df63b2877c8eef1d943bb447988ca11e23f5c7670fd503f61b480fc8ccb1da433246698ed219a2330c7690cc144863b491208cc71da433146678ed2199a247c467091d122e233848a8c5f11ac317447788ca11da23fc46508fd11f6232847ca23f1dac88f45538ed6154a2aac76b0aa915663b58558863313fc18c472b8e5649225ffc75d17fd449e2329126a5e3035c492c06909f2453247ec92511f9478e047819f01da478c04e52ef80520b140c952ed89ee133a942c56d25094bae15882af03e207b41cb433781ae057496482b1055e481419b8256a5d312ec26285a6924f0c241cb48ff91fe249a23dc46508f54b9e3e886d8a42b13f42b4860f2429490627f9240866f481406b8441066e0e5c03280c288a7114c970c05f25c14b9606e84d903924b8e16f80aaa5bf036496f52e180c20e5a96fc4d903924b7602280a6a31713448c5408d83664672045c08b0036023296dc699060e0b2a8a2c37b0e32451444b431980ce0c6406352d98a1a15ea96bc1ff072d4a162b58738a36b46d427484eb21b122761bd88b51139217e4a2885ea3771a6c94248f1a37623c2969c57504064b4a419c94510654b563d28bf291eb23d449288bca4df1b9493752d3831e4b4601180c4a59f1e643f4516f80620ab404c916f06614b3616184cea5970c4c1cb52c980ba4b1e0238082a58b1f7418d86f6a5870c5c89446978e5a1a5c33286fa9417285450587f714214b06301858ea57f0c5c34c82ca8aaf1dac2ab52bd8d3a1ce2484c93b12114aee34c82cc911322a444452b98a161ce2496c92d0e314ade0118194a51b0c5c34c928c90d7241c435520b88ca482a95ad2a50e714ace09a9206a56349cc46c52598406496248bc917128a)) (q (ReplayFast.packedGroup 6 0x541e8b3858c8b5f157427188ca8b5316a425f85aeaa0b13340c582d0a9d720cc89e94eb012d540e09f81350109540601e949aa9ff0214043828d229150de0229436a9fb1f442e352e383a64b8a913d227013953ee2ba81f30bcd53e602490b4a6bf157c9af54f785ce53d634982cea9e7219447b54f1a3ee140aa77c16106e204829c8c0df272153b641c8845013253ae00080b2a9d3130425f83cb29cf064ca72c029059d538e01c81ab012d53860d194df807a025a424d35308e112c60a4819901da0434424913d227212c2a6ec085010e04d49015341808a4d0494d54db81ea53661e58192a86f136ca1b54d789fe4a6a364c7eb0fca0dfc38e91d28d831b0426086c8a9ab1b8442ac2990cc51526097839d029e214c42a91a9111a1524387836e852700bc9148293072d1e4e096822102a51e463c88793099d534e20b87d4a9a30c6c0fc80c8a99f533c06a80d71ae1533e7e480d31b05533623284d1099d532e8cc919308f9532640b88150e9245faa63c03b0c725202a62c7410ee5530e03484f9018d53063c187d4a97f1b7c3f554bd881610daa5dc107029d470620583a58ffe0e943b891c1086d52e634686c48f1f1e3c3f4527f8aba49faa5bc56909f6133aa5ac03b29670b6c04c54b18002025aa57c6ff09fe1bd2a56c639226552ae21587eca9531a043d086c4a87350e48c654a7899a1b0aa52c1b30ade169aa51c6f529430bc48a053618c1a4d828a2c39b2289527e02581cf01594c8629b9320a93b00c4a4dc1a9012d52662b78192a6c313ec9b0518f835a463a9dec6c90d861e449de549783f6096aa4ac7bd0c2616ac26686bea9271694a48c6910d1e14c42958738a91f2474354548d908e237aa45c0dd230d52260ec80b2a90f1f6c2f45485a3ee025aa41c03129031aa489ad135013151fe2af88caa5eb07ec97a547d80720262a3dd3670e7151e619580b728ef44f4441547588ce18a4312802f091e123427a91fea8e718342d5547189e2078405b546f89ea466a949c467252551b627a848ca8d744f4a27546980460222a33c5750425519634686f6a76b1314060918ca61b1a649da489ba61a226aa31c63128c31e84363545f828e049aa2ac2d728a94e6e26d939aa8ab1a0ca2a941ea8b7034416f945aa8bb249c103c2070189516e18280a9018e130401282caa8b3189439c542d8ae650b2a2bc5730ae250caa2ac91d1135514e44e8940a8a3010c3208470a89f016c27680b2a89b227c1e1544b8b861514245529389ee4a4aa24c2f7016d42d627c8063091a42d42455423808a508a8a9c4f322a5511e26c81bd014d51161cf876ea887198c2485441a27205eaa1fc5ab0b4e1d4c3c88738a87b03b49fe543b83ae4beaa1cc4230325286e50d8483143d50de06d82ed01514fde0f085f727ed50d62bc85772865508602684d5284150ce32186450e7150c69b693f1285f211c47b542d8d3a133aa15c2df01cd12c602a84b0a5674acc042542983b24beaa10c0d12841509e16f80aca84b013426a942381b6508616f80a8a83f1904a08541380ba035449392032825507626b86c2a83718c4899541986d609d2a0bc0c3040307fc1009203282b0e5ca09c1612591504634186a8a29b01748a6533d8abe4ff42fb91392679503e0ed8952a81b1d44324540b8ad2457aa04c4ef1131249e0628927018d214642888f6a80f14b49df52cb86224b2aa02c20704120e5a493c427124d500e2898556a6db17dc9b6514d81aa4532a00c1b901ea064a28bc0f70a9e145a9ffc8a70e314ff60ed93fb8ac605ea9fcc65109214b5e0328067072d472610092d691d34efc26745058a0a152429391c911d14a7694e822ea6b3157c0ec935902f504ae233812aa7ef4fc4117887110854fd60368396a7e313c49f844b183b212c405953f381da04329f8c1e101654fbe02d84ed03b2066c9f6c0b3227e025a9f5c4d70f8614d42d653e98d1a45429d4d3a90e714f9e34c9150a7cb0b2c167828d08420c729f0c4db27c14f8e165801f01594f8617380aca7bf477428453dd85aa02629edc55f034605fa317c2670c5d4f660f18944a7af4f048a0430186020b2a9eac4f103c602da9b3c1210eb6048a186c30d26cd4f4e287853ca7a322549e7c85302a54f360fd84fd24c14f2e06984ff0632481493053c981a64f1e02e921989fe48629e2c6130b554f0e132802ea48713fc92153c1907e20cc04c53bf8d224ef63478738a7770b8496d53b981da067c496527d84ce1932237c51908de49f409253b7907623529dac31705a14ece027847aa763119426984cea75f198c3998554a75b15e41ea8192a7570b84361482ba66620ac03a539f89e24e7a9d4c0f70a2d04ae34692ec824b04ac00e8124a74f1a4c17082caa74b07bc06553a38aee1ce29d0c19f26ad4e7e0f180b2a73b136c02280d927370b9c054539989fe49929cbc52302194e56419809ca6c701249b1539381a6017411a81f903ea4e469018082a71f135c9c6c7bd0d7d0c3637f84f70d1a037c03184d300924d8c23c80870916058c0ad919b241e1f8c18686f6a6cf037c031846709a601249b1924908f2021c0ae8643055e198c9b3538b907e20cc04d538981ba0bb48c0538783ae10b412e5385906202729c1d13f01394e0640c88170f1e1fb29bfc0c7046e032a9bec4250f361fb29bdc6250cc5) (q (ReplayFast.packedGroup 6 0x4da447b53f5819e4bb60fd91eaa543478404b52258f7e1b02387c1a90a53541c04d452589ca3d621bcc5290e1e14920aac39d297505360aa83790299486e1cf8770a38300a407c9555042501ae03593f49df3135423c4ebba4ce20c24a0c9410ee52f8e026847e979b00a400f8126977f025c27394f0976343145d8907c9777119c9764bb98336537a5dac06909f2122a5d8c4a11b752ea624584f50c352e9e268847e96bb012423f4b5983c64bea484c4d108ed22ae26c81c9015522060e8812490fb17643dcc42b0fd518be317863b0c823be2317cebb0c723ae230fc4d903a602b208dc55728da1552089c11b022600ba2cdc0ed007255640bf447586ca0d8cab642c5a14e41f424990c4853b072c2004137826e424c250905c826f125c24d906880a31f04028411f826a0852028c11f2a96166c028861f00ee114443e4077823a550a028c61f2a9611d403b87b9023e133422888191026486c37e87670fba1b7c4408051250a05bc31740518b3615ac2b784c90eb614d420182c500a2056c89d92e101fa0a7403f802e80a3014409b816a9103166c1ff875b254121f617184028c3f15a408f87b9076a20640b18475098a15ac88f88130dbe1224aad447580ee1ee408f84cd2a961664298861f08ea21f41c283b5250a206440986df0c5d21f6aa5861f08ea006cabe87b90b32558c29985310b3655bc03b811f099a05ac1c98395026a4a14317952b244a038cabd461faa9614cc29885992ade1ee408f861f243611540b583952a9204da30fd57d00ee552c29887b90b3214cc2b4811f233655bc2b5856f099a132426287ef0d9654a4a969549250a04dc165861f08a205ac07e82d307ba2064409838107320ee401786df091201bc05784c509122ffc2b482172a62547c5d38415121204c4abf887d050e195c17f8881121d21f643e828116b921f620a82ff10fa21ec44b88ab06b652f45e64909882a2d6417f887d10f624244558657297a2f8a5acc281050e2d625d3cba9174e2eec5d891c117712ea65d48bb5090642925d4c131297a102c45788ab1272219c0f585b7175251145df51c18e824702abfc5b721dd55f6aa5859b097e0134abcc2e3015904de2648133826e04cc017556faa9615bc2b5811f02ba056c07e804902c601dc3dc85990a6255bc2288812aadf13243b387dd2a924b840174077823e15bc2b484bf09920da41b2838b06ce0e1c39192a1062e0854ab79579009200bc03b84790b3655ee228825aaaf30da41b1956f2aea0df41c5816b023d55d60e28533009e04a2ab7d56f19d2128465e556f8e46047c2b595752add55de01e8098aaeb0574621557389ce02d2ab8d571093e129461a557198921284662556f8a7e552e0e5954aaadb072c22887c107fd55ae1538b668f731ee48bd811e8f731ee43a69569839616a2ab3c8d70a05559632086391c71499e89c913d09e2499aab1c4570e022062ab0c49f1dc554be37e94b8823f072c08f5395a7aa54bc41f80052729557e2aa8490aa930d9c1339284a54354a4a96411f823e4a842b5856f099211443e082e304be09642d480d30176075c0fa95490eb614d429883ff01fa0144162802eaa930b8c18b952905a654b41b29285098a15ac2b485552aba54c4a8fc56f0ab6547c9059548aabb196c248555baa62547aaacc863106e0272aa4ce611f5a25147aa5529899a1314a86c7690ece1bea950c3170ad6133426282cb059a00941b38267018e44a412087c1080616a43ad9285235a1d94409411faa1a15bc2b484c9023e4a84a948423058a4d7410a5529a542047ca8695490f7254a42d455498ade15a42649549042a0e5409f813b2a5a0afc01755298b3211443ad83fea543047ca86856f0ad2132422887c1080610042d483630eb6108c10a8395027e04ec9509284823f15a42b7950d23f654a422887c1080616a408f95438eb60dd2a94c2dd05c60b4caa1845104be55342b785690ab643bc7718fad2a523982aabc7b90eae16a2aaac4270846496aaa9c7832982553e3d588f912a9550eaa1954b8f8216a2aa4c391084e54b2aa1d50d0ade15a4aa19549042a0e4421384232a595526a86954308a2552412f85990ad215bcaa7954aaaa3139c05b554f899204ec09f839507164a14133802f0ad61c0429f954d808e012c07155498b3215a42b791fb0ad6133426495492a961df440987670fba1b7ca968215235a04fc09d82670c5e11d4017554b903220543be87dd07060852aa4c315042a0e0c3be921aaa871664a86856f0ad2156c26285350a621d343ad845108060ffc409881905a60b8c21186df042a050488e953d2a4e550aaa3d06d03c63acaa22c74128895516413894eaa873e447208f3b212e4f64760554199aa1264674553f8ed21d9c378553d89321254834553b899a12fc0569539803e0b3aa9bc885106651f2a99c49b1b7154c6a9895332a6b12746d35533a12654c624c84a51b3954be9ea892da26e24b2a96d25b23760d9c942552b8dda1b844075529a7b23d52a93c49f09324172a92ccd5092632f2a91d52316de19ec60c55238cfa19dc5b35521a5c20222a8fd07b2a3b36e4a8dc4972149546634184e511314d6e02a935b1061545e354863108f948de3ed9236aa2b06c4a74551383ae54462a285c8aa1f0b64355550d88a20962a85c1a30abe05eaa84c1ab29c6) (ReplayFast.packedGroup 6 0x1002b3fc0f5032959f625d84c70d8d52be38e872d0c9904fe18784ff0d1a52bc92086f706a60d54064813f08560ecc895567b8ed605041cb56798f7e1e3ab3bc35306aa0ecc15c527d8d2649f4167567589ae1f240e591f8ace7067c0bc52e789de4b9ab38c159259159be09a8168acdb18c43d086c08da312bc368445381be114a987c0df261d46760d6919cab3f034cacf54758e4e51d29acc19d26b12176020885ca60f024c983530581264c123eac7410fa91bbe8e586eea51b139c946558b8346562a8e0d1c104194f662b193d88b37067c2cd549589ae5252a63c2db298d4cf60ce933c81df117c07749498ed62522aeac6112ba958d624c9532896300cc25854ef808e53ba028c61300a152be18794ae8a130104284533985ca58d28f3c0cf23cd19be06e93388c4319bc310555d89ee5572aa5c6132a954b8e26c92e2a98b0e7ca6254d189fe534228ec1f30a394c0e0d09302a93f1364a4f4ef9809a3be25f1c4d517c501de1d78076acd704e48ef51ff8ed647fab34c74b0ef1599e26386c494731f4450aca37142a1ffc51c55e189ae5782b32c0df089a0d62b31c4f508ce502ab30c56f036616aab2fc1f12479597621a832cacb7106c18e56598d261b12b2bc55d0b85595634186d6aca70f2ca72818c8da315742f986d12b06476c2e3565190662364adf564f81ea0f2422681ad29b60f2c16e84cd2c1e0b3c1fd82cd03da009400f83710525593640f8840ac971464947559799ce127c6824453808e49ec0ae81ad261e114cacb5649860e558a947c04702ba4a3a8e2d1c50de1591e0f8844104b559163129120ac870bc4ab156418ad258fe30785a6a7bf00f49ef94e2ac7b17fc28145ed809a17b2085c1490215498e0dc9262ac7715b4a19541f85ae507ab1cc56f037e16b21e4c1b107914c3eb1c8085261e021ab1cc06100be44ec901808aac6f07cc2ba81b1031d58d634983c7059958ce2ae9508a4f7011c93d563185ee45d2b17c2d923ef56fc8fb95ceac5b19545165341853e09e2053c05d008a029c9a084bb2bb64992b15c4f5099d58a60c784c5018922ae06782e71155589e277889aac4b44fc5ac4111822200bab11c597099d5076349941cac4301549f848299052251c3d5543d833250f2b0fc0d124814fce0cc93f2ac3b1d343bb561ba4e647cc2c684b70d51586622f855d09d222628c7c575231d585e0d18528ac2b1a4c165561389e2512ab08c04908f156a60f084f10bee1574ad4540989e202ca98ec55d2811486e02e80d52481239e16a809c8fab04bc90d88e70a991be6209878b07864c743ea46f38df2131c379560f81ea0632b06c64d09a61922b05c13902d11bbe3f591af083e1002375c6eb0dde133ab04c7870f55581e0a08214ac0b04bc0a7489f913e46aab01c89f111558063a3836e901b20341db91d0abff072caf855fd8e82486aafdc4290fd557e63c187d6a72307dc0fe9390abef139c9add35b260157d63b888f98f5623e449b55af89e656ba1d2c73d074957ce3078258ab17157cac591e1013557c63e085aaabdf07847d555ed875a3c6aaf5c74f2bd557a6af4817a912f015c02c8896abd70ec43be55e9895a02caaf3d5e71eda068c7fb55e7833606a47d455e58e061efc36255e3abc63a6c0ed8ee0abc7078c0ec8ff8abc31f2436255df8be2140aaeec1a11c01233645d88cca3cf07bc0d791e7014e008c25d80c4abb7109c04280872a064acc0b0828d072d57663a6917aabaf0a6418e55d58fbe07f42f555d3a2fa150c04555a9ab52170aae8c8471201573e0d4809aa9af0c5ca6b55cd8be217aaac7c04501b2563aae5c3d1250d0e8619583a106595726171861ea7bb00ec9ee54d98ade5362ae3c7c70e7148f62b781bf2479571615282d5066103c6078812d02f5536e0db94daab8701a401755c1a6660bdca3b4b5989e22d62940c467250151dea3b832a81570b8c055557983a613640259578ab7f180428155bd885a0ff29b7c3bf26dd450e0d39142ab771a6437d55b9862e1c1aac3c06911ba561c47f84b70da956bead780b4ab6f130416752b1a562163aadac4cb005d56ce18794c28a8f0b7c2a341dd80ae077405955b1879646ea995c41f09fa1faa8cec0f5265615dc8ce93670a72048aad7c84511fe1b62ad6c0250ca21232ad5c6250cc156a648088470165569e16495a58052064aad1c1d7028e17c412e55a1832a00a4164559f80ba0ac41579205018556768b8809aab37157c4a255999066538a922c44d2489565e0f88256a673071c99c559589b206f496e559381f207b40c7559185c6563e0e380a4ab1b06dc92c558b834605eaac4d4f129c5561e27c88dd11ae23fc46885c70b82075c2a280cb09220bc432986da8473093411c91eaab0b032c12180c6ab0717ccac0c4e30a0555fe228844d0e1555f627284e32115529e25f94a6aaf7012423e46218506188432c556f89fe01a432d848caadb1394281556387960b32a2dc68d09ae52dc96784ce92af255c3eb454781a20c142a380a90036007c96980c68a8f0c1425d84c10a8e516aaacc4db05de02aaaa1c55f033a05eaa96c9170d51512e2ae88d1227a17dc9f881e100a6512a358c4d7099a1ac42d6552b85b20262a94c6430c8a4a142d2551f895e537e16d86a8a97b0b6492754bb82821552a36c139240d4da60d488f78b1e)))) (q (q (ReplayFast.packedGroup 6 0x158444c56278ade0652a6fc19b27f916ce341808f013220e4418883311fe546446c86d50b66140aa2ac64129bd45c68b8952aa7eb1394b2a511b8ca61b5a5d8c4e322350b161b2836724b5029e236845d014e0b14a2a80cf23ce5a54b5d8bb12db2431c03484f927ea1234a6186830ca60bc486096271f355aee1629035058a029ca2a91e71f3643149e696952d5d21762af885cac4f024c2b19626ac530dc409251e7ac52479ab57c093243e158c8605695814e5154067972f2d29487e860921f218d5a56053973528ab0b14727539981ee14e292ac60f0ad224c290fc4ef28a942d627e81fb0195226e0f7921e858b029cb9680cf0942124c162902f1b0632a402290b4858b124c250846d27325cf416280452c522ec46af96bb1b7a5bc46db42c58942124cb9e9399019e11b422e91e724aa0b14b4a8d9d1abe5aec6de8db700d213e4a61848d0126158c34182f10ca6226ab4ac05d2d2a5cfc23396aeae7f117485190a121523e4c79e85f32e1a23bcb9c42c597620b1468690b4a9e75ce4a79935ea733124c24f84a11b720114067805d273202140b1823525ba48ac9e590b519b15cf69e693f51b395cee2a281d72cad58a600d801d019e07bc0d79628ae73157c29181a10b195cde2ab85eeae6b033cac8573382de289ab5dc4e509c65aec9fa8dccae6314642d4572f80364862b42c0cf062e5a12b96c49f1cc15cae0f7923cae5307ec18b9298ae4f075c92e523f89fa48fab92c1ef01190b0620182c107fd5c8e93c8f74ae431e842d4571f82923d12b8ec68309d62262b8dc68309d6232a8cac1d723295c6620f87eaae2f139482457158c024102b4ec65f09210ebe27f831712425a74065416da3fe04a409183af02d95c36049970cae2717cc6ba54738ad251cab88c1d702f95c3e2728dbc927b1a0c35546ed8dda1242485c90b1279517e11780eb28bd56ee27f87670ed20c5cadd525d805203ac92e570d8abe5462b85c91d0d5d5c2607c802eae0f1804826570585c602a2b81c1cd01495c06023815901e6048ab7fc05d25854cd60db819285eb0bd499a4b3b864e0c8c59d56fd82b203cc0a256db818e130c26384fd005e0b44061813b2db556e6236816f0c8256e451356fb8bf6488a9cbc32d1883075c9924c39840648f2053c0a7272e5b2461c8c41092e334261cc4a1092630e2b64c4f92d914e5e0538ced0ed61da402e848f0926336201bc19d006e05240769396a5a313f410192d10329507ea0f90c6adf347fc01756f7999a125467c535783324d5a92ed25d03015bce2af96f299c7127c2508db892cf124c72140a7814e33a4250849318861cd4391846d00ba5bdc6298ce3019a0114914864f0c82259ab7bc05d08ce48a40228c5cadc310d4b709354a6a30efc9a853e389b2074c17193e2adeb041c11756f3833a1632b78c0930ac65152104c31b041244a2a2ac45d28a95bbe21a85fd04615bb600f925aab9b024c2af95bf2a32235a491d5bf260a235a050c68311b2248cab695cd0db1009e2ba820309fa0c5c06580c90046009c0c780a124d95bae07c8194ab9b1f34ae656e9837a15bc2d656e78ba64a62b72c1db0ac6170ab71c0930ac612e4a1e56e1adc20cc293cc2e3079606eca74953b24f202b2989c915123244e443b93132a855b868f98884adbb069c291936cada706f4b3fc56f032150062ba967e965f0f2c20043b98c820b5c3544183a87e133a053cb2f098613e427e92652dae5b640668045252a029c02e8085077253fc15a80c307260e34132820f030600ba932c49f21bb124c8524b2f88da5b7493296d302de0adc86e84a32802360431b82d7054e2cba86ec2b708da05bc86e903b1b5a0b5c32082a5165f0b8c5975265adba499472756df8796083aaaad555041d5b76250849f1b72499473056db8846062410756d9adb212542518d9aadb3426424b8dacadaf395424a8e40a4cb0174066804524ca576c94d56d5886a0cc2a96d52d2b015b4e69084a31ca950066d7849f1ba13dbe2b794009dff3e74a1e8f4690b3216477f81a503563dba77fc8591dfe3c22b68c5dd0921081e0328206ad9f157c0d1858ea56f080c95b9128ad9b113420156cb897e1334362492781ae01a48f581f5124d5b263b4876b00d21242b63c1ef03211ac626b86c10d621b1ab62c50b0a715b0e06b830b03f2030ab60d6b101155afe2af855d1ac55af627284e3220d5aee27284e11b49373e2f985ff1b9d5ae667f852318ed53460ae92c8827f035c187968529a21a3427f86ff0dee04fc1aa873108ae1fa2a0ec2eb28394eae34993aaa02717cc2ff9012ad6f40140d58f1ead6b5ac406a94c306160c248f584f908ce01740239671259248a40b094132cf65ace3b48490ad630354a61830b23d613e490d805d05621234245872b028244aab57d22921695ab617595e0ad5706a49b656a989ae1afc26685a4accf12ecb3356a7a186128c6d356a58abe15747cf545d89fa017406a945cad471a4c18282ccad430da41b28192a21317ec3029108ad3f1a0444c569d83ae1f342e3569b8ade536a9bbc03d05aa4ddc8a756998af24e8ab4bc05d2d2b034c93d55818bf65602b49c8332d15594e3499652ad2300a40c6568f8d261b1ab46c4bf099a1b1ab45c8d92b055a262fd84e329e15a1ea788096ad0b13f40fd80c8ad0713f406556818f92) (q (ReplayFast.packedGroup 6 0xb84b51961508465eb2ae3c2db2b8d212606a892510915eb600f94dcab8f1a0c4a547b58f6a571a884c60122115eae30190ca9e2b3c540d2819b1e053dae0d48f469e2b3dac0cf8f14af530b7416557a7a9e202626b0c52d01ee048a6aacd550352066c6b057a5a8ce064a91dc1d92476550abc9d5152f261b0ab32c261103550760e5844d05d61f24201941d2bda5992149c293052e0e5aad3c3cb2b4d4a7e2b781cb07960a740c987b50f8e00a407d929f059d5e4e3499792af47068c93357a18c0a42aa406c77b101a097abcfc0f5035a064a6e3cdcf1b8217e46e353a989ae4fac2d687b127515e7617086c4ac7f15a40e2963eaf37070c226825eaf33076c745522585d64892bcbc4cd0b595e562728ef686930d2412f48e391c6053abc9c3cb0d8a1f1493e579181ea5e3e0d68120a8f7099c09a947aaf1b0764aa1578b87c204a2bc4c15d01155e1e1819338aefb44f4bbe4d738f92135c36347298e5214e26aacd551ae55e160d18d5ea9fb13cc2b181e329f91ac63e486b0af070784a27569586d25a5231ec1d10c795e060db918c86b3113c1ac577f89fa080c062516b8d3245aabbec2f1016d53660df94d8aef707644a25779835206946a4577785ba5dc2283c507105156961e5956305921334ad2511d8ca24472282c12f0a095dd6183925aaee71f6c938c30724e15dc6a6d84cd2ac55dbe1829298aedb113c1a85769889e0d52b60d71f1fd5288e3e68a0b0ff21fec51145818b02035cbb494c32d815bdeb7b849f0926337ab60d6c12ea94e0622b80d711811fb69c094c922fe1c743f653af83ea4ebabb5c7a107f95da61828580ad83035c24f84a11092342c6838db909f25b040b18926aecf124c8545765a182124c8515647a18e12846de51dda636477428453b78d064edaa8ecd47231e357aa8dd51b2a3a12546ce551b8946546a89ad1350d5d224e200889307f54616278889894531e9449e45818b021904bb282db007a5d9c14f8a29013a20e443c827904c2574a514d6a72ece0ac4bb2975509ee018c246865f0ed2122c06f927b05b6065c6748f45230a067c85f8f9b0ade564c9018a292c8e183c8ff5767aeca5d54b53806301be021c00f95d385ba4b6a514cce91e8a0e5c0cf83c91f351606250849f05b6160434f803d08da05bc3208ee31b7243ec04c84e701be20e441995d3123a236451486af0ffa140abb2c2dd2ec95c2eb858838a43f0b6c01e8641243d5d9616d85810d3e11b4382816f0c822e52bb1cd5d033e3512bb0c8390d06523abafd1650b215d76031848eaeb7008c2454c4b989631241cb575995d21ffc57c564f8aba162a264d4db0992593aba9ce8b033e39fab98c371072d45a61b1836507f5437625b858a91830b741a7458185b65d3cba988c1093e18dc86e870101be00f4baa90c700c61a0c93d91691e8a24648c2894b0b0222ec85f819708e21f04b9848c1a1ba1c04320803d2eb202622c0cf45007a11743088613218242fc46084f1263606ac2918580a1bb190434f846d02de037c5134849a1ba5d522c0c8490b015d6641c891d2eaf504487c5755a186125484957539dc6127c76857518eca1d9c40b574f99c65a9aba6c1f303620f2c9435135807a44d2ba5c25f026a096aba4c65b0e712306a2888bfa17e148c7a24581811e22fc45b88c1123a226441d86ad0b020272ba3d69903295d1676884931d8546960ae91a4ab3320fcacc8f44ae8700f4b9ec099106a22eca2885192a954aae2338bbb0dee52dc2b692aaa30b00f40d58523230a212498d56fd80d2122ab77c19b03b65bba424c4b7106e459441a88bb10914b063d292c0a8bf537c0ed945ead5f1d7c3b086d4ab7315bc0df85aaa90335442918dc4a83f1f7c40b52bd85a246ec95e52e9833e025a053c0a7206a4ade24f9044a43f1a0ca4042f583365212053c0a705ea5a9a053c2f5014e431228fd6fd0aa6142c0e19700814f147c9e682f5014e0b6486096971e8a487c27f926103ae07bc97e8f9aa43f430404796af243e3e6c2ae81ef247a42fa31ec4bb098a13f4974973d0b59147e17a96a7014e00f417a90c52a5620e448e941f00ba0bd405390c5007a3faca958839062e44a40eb8831227221e448e82d9077212dc28f8f45008e430c24a914f2126098423396d9005e49747cd451f85ea4314053803d2a5620d445d94510c8220e448e82d90d5e1d141dc86870d0a12dc0eb883710e220c489c8ce719d60694284851f26ae3e6c10190c12dde20a2319c2a505e245d217ac2f50942127c249973f1b72429406995b92985159e2ba92b685eb029c01e809508da5cfc16c952b107220c441a8833123a221c47f91391176236424f84a1092636e46848ffb214a341402e958109f2123487786532e863eb417a90f90c820ee4a28951f0d5e12dc28c85032b7e1e8418b85f121ce4a642d481d726ae07447aa42f5807a54ac41988d92b0220e447f891d10620b64047845d09ca1a0cab694112a324fd436a86050c7a18cc2b2856705e95d0e329846704064a6417893f52cba43e487d86e9116a13748a841b983724962ba0c63b21ed5cfe24f90f6ae7b1f0430d567f836659fab9ac45103620962b97c1c50b51489e0d587a5244d5bc61f88258acab595486f52a183364a84a6f56d98796496ab5dc43504655a561b18126acab125484e45618d16) (ReplayFast.packedGroup 6 0x3546a494b305b64b4aa59c4e5270236d26a4c0d51a8e01a427c84e50d0603549048839106220cc47f913911b255b41a985f11b7e123432993f50daa0bc43e692992986075c1018d5f2ce61f0422783bf102620541a395eb07f934f631596a301aa348c34180d5011e52cc46c88d7106648246a58d3d1a925de498e8009012d34f606a94b311b220cc9048d4b10be53440cd8d3ca9a3035404b800527fa34f6a688d3ca96756046db462bad4618aca5956db86824a62a59c4a51ea9515601894b28c575a8ca2a862b2d871294730462b8066052403484f92d9213943659209034a4e0441c8835106623fc42688d92ada560425285f12dfa123432993f505e24a64877854f04061774873872b1f5a1344a6680ed0c56043428c96b58f6a1692a6ed4dd21815a8eb518e4ead6318ac33156a38d06531c861568199d21ce2b1dd0d30bee436aa6ec5f7217d515606a945529ba363c06a95a7893e36e2a6ed4dd28aa567e252907aa9bb1284a2ad4551c9d534618282dd066d51568348f450d06482441c891d28a9523e2528ffaa8bb236441994b4a82f00ec04c541580965c0aa09c5191df14f0e10180caa727236cadf53818c025622969d7791a92594404d52c18f7a5aa28e4c4d72f652496492849b2391486e2b5963aa39324947eac49d218524967ea8924a29b1a4c9d84fd581aa58d279bc0d51a4538ee27e940a999356fc6da4a0183b64bf2492c0d51b4d212610194008d9f03d499a463d8abe0674960451f89020354a8d44eb85ba558a25cc4b926bd0cde2b781bf2b4d035606a96c919b2035467684991a160352100c3cb0665056648a941081ab212402e921b02b203541038cc881ab08040ac80d524360cdca7c90a8866f212406a921b124a4192184c83b120108060ac921b0402126487c4201a436431a0acc15900ba0804103c465009248a2100c849197905662a38158830b46240238085022e3be20acc1850612080410396b52146061418482012d6a0564721433385c25a8a0acc18506120804b5a815906663fa4b5a8f9305eb00ec17a4333830a0c2410096b5212505660ac81848613081c02396b500ba0354b6194d1066e480c9c9851e84030614103820121de12640c2820721820806100823d9cc21264727420781aa13f4103945d06fe504a100c309047a06141008ffb09323faa100c5b100ba035418280c32436011cb6d8651229a13ac32a863d0c2e080485f83330bee0b74bb48b8d05b64312275c05d0186075c2d884eb0c7a185c86185fb040228043678fad21ce579c4914e0f8076025a31ec5330c790c2611e805d08ca061402380f5005e017406a830504ca505a100c5fb143d056606a805d01ea011c0ac80c70186130c9e18200847b54f411e420181aa080217ac2f52b0108f6424907a82b3011c02e80d506120c2ca0a8159240506160c280d524360c14acf808b27025eb4382823c980f11341759680830b151c0c247b990ca24021a9c6050a0506160c282d300ba035418280c32f824b4a0c2c0d5030a017418280c300924aca199c61b219217f43e887b9180d061606a8925030a0ccc42483531bd238ec182884901aa017406384fd1c6e3834ac088d910be50f46fd805d01aa031c26382e12ac50d4e0c284e51092017406a8305018e13f41a984991e5a3f54707906086a7017406a80c709fa212479b418581aa24944248e311fae3cbc199907120b60c1442480d500ba031c27e906d018606940eb884920de195490d92fd1f060b84b5197c7030a194455f433386a60ccc16980d50092017418280c70186131c166842329b9383eb44920886670d4c341805d01aa5ec415882af2d6251741998639291e1aa448a891f227220ec18280c323925f2c24c8dfd1c8e37aca1e8e0eaf9700ec04e84991e29523e199863924360d4cbd896b10562517446782af053e0124341805d01aa0c1406191c9291e37fc7088ded1c825f4c729548f80761aa448c887704f20984b6d4333a4360d4cbd896b10562517446782af0d06017406a948f1bea392422f97cf23920ccc061548f8d06017406a803b2f96031c25d8099249220e4318948eaf970354199c333067627f2bd8c04900ba035404348c189a216aa1a9c8492f960b4c34197d909ca0b6c1a98de91c1a0ac4b58914d060a517471784c71c6e117cab196e31bf50d4e169869f01aa486c18288c12f620d4abe5c0d5124a2124bec97cb09ca3cdcbed863928215f6e48f891d10762374bed958109323f52bedcf351c6e48247ee4f379c723cdc7ef9089241217eca7855c78c72571abecd06f1c623f5c7978639034a571abebd58120f108f602e96c322760c2411e57d5807600fc6f457d388be5b8abe8c91728215c0e1749702af9f39cc70c96e31c0d5f3627e8206af9713f48a657c98e4e1932be3c305274d5b5e4b396d6af8b127c7245755a4ca5d52be1c6010be6385abe0c01f25655efe27284e31ced5ef6af683fcaabf099495e48c1860a23021abc7370e56557a11ec05d01aa030c11e8356ace3115c309825ea82b59c4a0a57bb8d221f9abdccf1b07f90d661758358af6f0504248576985d61c0cbb4567381da59cabdac64d0eb21d5c5e652d3a29a0c1496943598e060d620acc15901095ece3e495b8af63113c38257af8ba61552424c3051092127c06a94c32ea95eb602e80d50186))) (q (ReplayFast.packedGroup 6 0x244e0e68912ae0b080c2f5570389f65dca988c611262151662b88573099a13ec3ed86fd2a5e1b0c37887b728b14ab695694f6ad6f5adc92456f785de5aee3df952ead7349249a596108ddb176c37656b7a8ae4ec2b51c1a326015a5631882e50d815a0e018809cac670174b41462d852a18b4332531783b2513a356c09b107220dc48e9165262e1ab27b7c1d101ea5e2c7b741c1838203648c447298e361ca287ad0f521da17cc8644a138fe2284ab13ca23144943d62fa85f9217d439687a90c10bfe4392ae1c8d92ab320cc9ee5543a8664922a7bc46509a252da7afc0c7084e03126facdf52d6e38626facdf51cd606947af4df5834e06a46fa478b8f160f0aa7ac5d50b9a133aa75c4d70f7a54ba493c4f9124d50260d18096a7a3180cb5d528d8a2604f407e527580aa5022934c74d23a5494603d8cb4a3af5504683518783ae24ea8acd7751a1d383e03484f90919346642f817a99bf011c66f4d1389aa461a66fc36306d20574bc74cdd808e456266ac4a11855331e27d898899831f24ab44caf838e556264dc2a522e9324e1b3836908ce570a648c1b32d45323634684d7296d32061ce93d098f703540534c7186ca0d8c174844d07f50b1617882c495cf0d941b481ef03620632114c9a71a1902f62f9963280f731c403d849b188501ee5738229017a01ec18f8c7101d2530c66a4c7180f60c7c4d38229014e31c2573c07b063e269c11480a715ce31c6bd68cbc95cf01ec57382f122ea31be1528c42986b0d9c1b2930c845331ac11482f100f60d9c1b282f724b6343a114cc9b15ce01ec18f899905a631ac2738229251a02dc41c8833110e236419682230a0508a641f8845227a20cc44388d701360cb4114850295cf02f462e4a5589fe29548944a85a4a2597252ad269019129461538cde939b0e241c3837d07165bdc66f8cc509365eb462549a385a6268a4d3c2e513470d9c1b294f4817b02f403d831f1346011402e80cd24565c124d1c2e3133102f6171807b063e2664436837d071201ec18f82b3017a0d9c1c58369014e324c6638c3505ae0a944d3849b195e01a4017804b02ca31c40a48a56817b01ec18f808b05c602f402e899987120e1c1b3836505920b3c34c831c92bf257c110821915cd257e542821d148502f6045836706ca460416480bd01cd21b61b3836529ed01ee65497db19365a8403d408b88ca0134914407b98d6139c4368c6f03b2066c03d82d306ce0d9401d809710625df4164407f91b253ac46b407b90da31bc0cd809b18f6139c0ec8831227a02cc0008053001e20d445d94ed10f20e1c1c581710416257c024895f008e01ec03e807f1332273203dc95f008e0df41c5807b02d2022a03dc95f008e01ec4d1899914a1268e4af807b008e0d1c52a899998ee32f4686864128a2041c13d495f86ce0da44cc895f068e268c017495f92be48a24ccc999245131ee63781d910da066cafb8c4298df21b46378c7b00b632242739467032e026c4188833227a236464080b298f731bc02d886d09ce0d9c1b282d305b63244a338197059200ec17891d7012d31be6448c6f10da519c0cb8c7b106220cc89e88d91886139c02a95f719034fc40eb8c812b7e344a63dc19724124c040db8c2e98df21b4637883118f6519c0cb8e0e98f752d46484c6f98de31ec6448c8186ca0da4b134c7b870e0e2c10581bf28cd31be89e84e706ca0da464680b327e2075c64081d71982018c103886d18f600f46374cc186ca0da464892751a31323666e8d0d0002014c103886d09ce31bc66097b1270231c2637c6412f6231bca338197012e20d445d96b908e131be64693df18dd337602982072a493206640927519b951ae17485ec90db31744368c89272706eca334c4789b2508a436d7e318ba0e1c1c5817104160764273886d01da311caa188632725336e0229346988f51ac62380db008a4d1c66d82e92302124c660546b8962128428c8ef9198121b60ec84e706ce0da443680db008a257c0178053016644f446b8cff2e0631e267fc4e72b7d21b64368c792fce30ba436c1d909ce012c67f8c470c0206742af946b10da23bc117858d028e1464b4a4cff99fe5f9e27381d925f644f4bf2c8d72b7d5f8e62e836706ca0d8c97181d305d20fec19e82c8afc3235cab6577586ce0d94bba56a1afbe32a2a35d13d227248eaa33c38707160d941b4818d28ce5a82661d46b106131ee1b2836903ae07640f08c7b24ea330a689c36506d2323493a8d12afbf0d9c1b282e129e95f76178925aafb732a406a8c432fb3129468357c1af82126c66a57d38a6633fabe7c4d702555f2e68683672f8d5a260cd968926015f0606a8925186d5ece18784ff0d1a1bfc37a534786ce0da42339346af63119c1b38369008e4d1a968c57525a15eb602e8206aef3018c10356fd81da4d62b51c56f2d413cde0ed8aa299930b6cbb094b48c5718ac79b862b2d865a8a315d6a30c560354b7e920b1992482c2728d3d2ed3129487356fdadf20354ad3d5a71b1d5be6250959eadb701a427c84672dfa56b4b7c56739b26127c6e45651a8ba55b2491c19d12453326a2e8cc88017002c00895189993139466454d18a3211f299ac0f5079e4cd2a59c2032edd4b4eb6d91ea8c57249406a862b1b3a18acb5189251a9312948524d3daca25272315d6a301aa18ac69e8d2309ca) (q (ReplayFast.packedGroup 6 0x5dd46528cab093e327cbbc84991941266661a899898c3336c630849918d961863249860b0c731ecbd68cb4b0c31c8c39b985f8a7a2f8ac29c1c723115f76bee9476aefb44f4bee9572ae43245c28155b59072150448e85192e421aba8f2c415025a2252474c64511d13f360308086983b3f34c298fca8a8300f48f2847088d311a423284bd0b56150257ccaf3183a2be27b4d77d05990abe1c682af08b13c4e26084789e233064af04f0188360cf422c4df1833a068c0d08e0b1fa260cc7884de590b237947018df1033238526f4cdfb1c6a06846f44df79bee3da47894df7833a069c7804abd8b122af26f3c4a5210937966f28df71bcd37960d3819d1bc94e8e02280a496af03a463d80e4852f56d4132829705912d4e5ab8b530b0e160c5594b5796ae2d842c28ab89cdb0b5416b8e6c8d9f1b3c99a93a2ab6b0994ada82ce96a72d4c55a585daeaa41eac2dc0770b5161660f194f29ed73dac78b492992523eb40ce81a31c313ed68018e6903363ed2aeecdef2bba3972c2bc4d308fd0f1620883c4a54f4a9c30440c380ba030a98cc4d32631615601482d0b0a717dc2f98fc6958715bc2d2466d8cda2b0abd2c4db0d7d5e5eb298ff696a72d4c2c48b60ad4f1ff4876569d897612fc2f550f5883a083a872d0f521c9448e03684f72d3930763fe8afa98331304bcb4c17adee41bc5b6d6f72d4d2daebae848b09ee19425b4c7650ece203a55fcabf0ce219f45b54b658ce22b8255fcc1d0cea2dba105c4cb041519b63368abe8cef2d94336867b0cee2db25b2cb650ce219d45b44b6596ca19f460b4ac3982a19c460c4abf8cee3072335cac30cd62afa265d7a5031900b6265802d05a115662ac9123183161462c485871375613e8668dc3093642b2147c67b0cda2daa08cc6f526f9044608c811085170a3c145584d819e344ac15c0cd29f10566b868158afff0574bff578faf1e60aaa1fd2a5287d512e278944ab09744fc9f853c1807a4f049f847498eee45dc3a486be99ff139c0ec80b3227a235c67f5849808a0334054584783c25122c22d1af0de55996b3282d0b0870c1c95d428b851600bac20c7970fc91ac60e886b0b07f148ca84583d832e4f82c1dc28d0639457627f915cb0735d8404d469b89821a6ca1f55efabc63db4af78e8c84fb1a4c1664277806a01d2003c27d000e09da749cfbd03c23a4ac1bc63920f5121e2438fdea32f1c748cb58358e661cb42bd501588da190424390149fc31ccc38f85388cf307840ec8fba8ab315645b3866b16d5156633c86731829121e31c863b1fc1050e8ff802f090e050c2ac5833839a5f8ac18c38d06fe0aca474c46528ae23a2c17d457294d60b60e697faa50313d494057e18d1a13ec9d857d189a65842b7cc1ef24c146ae027943308f52e460cd8b90a3235464bf04b91a4ce20c45dc4b89a77244dc5ac4b85819e32ba585d7d12ad92c16014819486370c6c8944b0383ae4d7a2dfd40903463aea21dc025235e496a21cc41123550dde21d8377087116e61ea92bc8b6f1fe45b745b58b6a2e1458285bf172116d62db8b030b6a2c2a2dbc5b70b722e225f4d6f923222fa45fa582b80c601249b1808723365914bae53a980924ea2c14c04d05ce4f848c081c901cd609e9f8948d2b014b7606692dcb04b01a4a6190b501d1550e2699542ac7f1344b1f580180925bee0318088adf31f34c0048938ff2224ab1cc4d12c714f1626b93c4adef5be4ad35653842e5beaa1cc2e52ca5404e3009012924f5b2449340ef8aba03ba91ac4f3246931c60e38c708f1703d4a1c441388261e2ab24c4db2ded145e2b88516a9f35eb4a7c52258e06489292ac1fd24a9500e34c9648a6eb05049ba413d827a500a64bc07b192d21860d08860a64f13ec993446f808611ba907c06b241d4496ba89124ab0f13bcac3543f899a50fac11c797099d52c6aac883ea897512cad48831296160860f780d723d5607e3ab853cb03b13c4048913d113200449f8571d8d0613bc36b540188be5c7291bc1a309e60764982883129360004002935887a313ec91b4205840a0f44a00581b8a5220e428c891d2a2d4f2e18b82032c65488602e93cb01a64882bedc8d92fb6235ac0cc0d1014d605e46c857f2ad960563998648b0270b5c13c51f5a82247d49415811832e164aa87c6832a1d603e17b922eb01b1ccc38f853ca89313cca2453758ba64dd2b24c2dd2c91541e29181ab2a0e4c6ac05c15d0386095ac04c2d726a9601e37284290fcd047e213811eae831904ba0580597d24642c00d19117d26002c01c42706392fa63fc8be8b0031fc45f94be98ffe309a449c7f10fee2fa2210c37f087a1084449536b807a4dac2385477a8ee02d2bffc04723395ff60d393f68dd31ba414c96b0aff70b8c2f653358af24cd29d4d24900c651d4b5c52e9a50a4ea28f0c0392742478497457f9819e462a8dec1a5237a4822acac0cd2b2958e60248f6f8a663dbcb1c57f789fe53329e2c7bd2789236e2f9855d0b1a459446d9582afeb5b2c2d557f380c6189424657738092492423c87572ee55fc627d86fb0dea1f6c38657ef814e038abf6c6310d815fae34884c700c65844aa1850b091558ae2ba84672c555fa6177861eafc7012c9f057db90be44f491d578f89ea5e2e031848d2c8a021ab1fc5332c7d5df634997738d361922055c1d30155) (ReplayFast.packedGroup 6 0x1b6c25b86530b821514bae4cab87c65a3a479c5692bfd23be291845d0b1a23bc479889911761a049b885088b1f49cc46594a90b1d329626a93a8993f0b64a088915123e44f441d9153000254aa649d4f1296932262f995889907171c17887cd0ded31e626893a898ef1a0ca634c71ab7e2364419803b293531be024978e98db0b5c15295c098cb568c13b4c5f862e609262ec0d329f1313e34984db099d313668c883e98970f2c16782670d9d3126a818212855b0ab4ae04c3d89e20bdc3e886da986f3d7c107406d80da197c2464c3385ce5852528c50d0a79273626d82e7309105a617b8915123e24742de88d31112237491a832d0ff655b2099c13302d1262634686ff2d592586aed80c491cb134caa1852f2c21202e269804f30ae145c474474f8a5e048a39bc4fb0dfa262239ac09123091cc6080814f237e57f2395c587070f04241c347238b42588a389c3a90e7a57d2373c3b723a519de20f92ce8a4f135c64697bb29e91036024828b246508ae115840d0ff6053c3eb895110a512c63a783b106e90556096822102a90e2e3a6919e8713142c08d43878e8a0dbc448882711ca253c29387130f550d9ec2091cb0d890d96272963c86c70bbc0e987c92fe90b7e0378cbd05be5a84686433f8d0613cc46a42df99d232a403d85810576335403d8c7119510aee654836706ca0cfc16f82ba867f32a41c3822906c60e242c0833e8713315c1c38a5119510d8e1b18ca904521a0c1c3838914a2315a1c4d4c704510e1e03782290d3e32a492880df01521cd4391864f12c2289a1b1d159195101be0378357aef2475a19dc65327e901be654833b067e01bc0d8844d05ba45a21a3c55d0be623da037cca906760cfc037834706ae065c1b183691912068c0cf8c79009e5f4c094435786c60da4aba8c89033e31da1a3cca9089a0d941b183470f4231221a3c06f0076025c41c891d045201bc16d8229127a45621a0c7a124ed0cfe03d8cf8867732a41be87230efa5dd41c4837d057202a43958abe838301ec674406f838231742a3833b011613541c4838b284601ba19dc04d19b6324c6388c3d18ca325c9c98c83066a60b46394335a82612c20e0cc5d267601ea054c33b0382329403d8335195a02a416982db189a071c4cc916908a21c2219dc0a905ae08a219ac9a301510706bef80a905a60d9c1b2822903820e1c67c86390a8e0b2493c8c7118ca0d046418c9723024b8ca0a81d9196a33bc42e8c72838302a4114833500f60d941698363089a07041fe880b0e021cac39187350c920d9c16d8c5f05920cec33b433585b6315a15dd5b72845070622682ba81531cdc0e097cb01510aee398872306ca0d8c1fe83fb03961f2a0e0c0a90e6e07041a3833529860aec67c833f19990aee054873703820d1c19a94c32f81070639b80a901aa0704ab887370152035462541c1815230cc39b81c10576035c3158c96857702a415d86e700f60d5c4e682bb01521b9c03d83570e6e02a406a8499094a30da1abc38b00d213e497683568dcf02a415d872b19f20cfc7078ccc867f1cdc05480d5093a30f20e0c0d1230102a60e08737067e315c16f8737189e070419f8c5701b601141b383652b6e02a219fcc330e6e08a4341836706ca0d8c01d82dd05920cfc3734c4f838230cc39b8c4f18ca30f462b84f305ba0d9c1b282c905e231868f19252989f313c39b82df0e6e0d9c1b2918106820b22627c1c118661cdc1b3836518ca30f465a822909e6015434186410d52245489e82df269e0b22625ccb5187a128c67c41c18e6e07041c3cc7100f507060e08387045230cc6259411123e20eca0b8cd5189d312e1c38c3304521cdc3208c6d189d0e1e0e08c3304521a0c1c4838706fa0e2c63094c72fb2312a636c22900761a0c91687a100f60d941b1844d1891318603d873726763172624c2dd07f9070661981c118923174635803b009208a41b38365013220e4418891d227a50443189249098248ac029957305e20b42624c1c10e6e32f4528c22900f6160462e41c199b65494022807b09aa0704528847892c318e44b04c338576343a4abc2f709e651da2dec4e50d06245446996af123e222489e82f7246a454c05b832d0742103400585bd112e1e244ab4c2b89ca1a0cb57913d05ee48d48a980b7065a0e843c1840d001616f4488c89712ad22b61b1836919b921b648888ad06ed1cde15d82290d3e1c1a373d76b2459191ea00883085771b9c43682292eea191c373838906fa0d9c1b282bb185632ac6248cf900f61cdc0678c6d00aa139c63797dc8e6f01ec39a87230e6e31bc32489ef0c8233145f1918b1a2614f2615c6e70c8e1cd43918649224e55c461e84a3196925863208cc48c8f327c3738961134e336c32380d900f6333402d84ed19f20b146154a518e461cdc96f853c8c8f1cd4391864709aa462448981d330c1191e1148cdb0e6a1c8c3238c3314a2318431c8ca185c627e2630ccf909263312619c31f06fa0e2415a82e313d525863738c33063e01141c4837d18ca33e402e80cd24520a9c15a8960986730d46304c2b854e51da373cd0718560d9c1b2925b0dc21b9c9189540985730cc62b8c2b094a317a619c2291866328467c82c522e630f2650cc3518660d9c1b28ca1189231b497c80552efa20c2650c4a5188530ce64f9775194a32ac2528c32993f))))) (q (q (q (ReplayFast.packedGroup 6 0x16a40928a7902123d4a0a9c3b724d1053e1a6841f10120a641f883ef07ae0fa40a787e9300e1f9c2d886df02a6085c12a821114e629045418a7f14f61ff42c38671254e5112108c75d075208445b28ad315c22a7ca928ac684230ea410e812d161e2c4c3388210843b0ea45a98bcb178a1cf43fe8587254e1dc20a9c41f10120d3414c814f0fce1b7cc0387e907e20fbc1eb83e908b20e641d98657043a09fc2938153133908763ae86dd167a2c3c5698bcb174a2f1c5e2812d0e7a0a0420a8673043a1ff438a94530edd1b763ae835b0dba2b945708a9f15ba2abc56389af0ce61ff48f2893528891b763a0835b0eba04041b7888b0dba2d1c57f8b390e230a1c8f246dd8e8204041b7888b06b61d74a7c8b13175a0a048f246578dbe1b2c539897314822a0c5378a7f14b60a04339852714f608743fe8711288a242c32b45278dba53d40518a5501c90a661279146829f0f5c1f4814f073e0ea4539414f8f2e1e6439683f107de0f5c1a6841f10120fa40a7825508b20e041d9866904fe0a644b9861d0c36149c3f087088533054c5878aff29f22c4a0a9c219025a2d4c59e8bcb0e7a054c5e3867310b625020a9c07302a509fe5698a4115c22a7c55782830ce61d041ad875d0ee624d413791e515be2b1c35a86e50e11053e3cb87990f021cb41f883ef07ae0d3420f880907d209fc22c8381076619a40a7821d14822b8454f822111f1087614c8a5314fe08743984299844e1c4a0a7c34d083e20241eb83ef0f2e1cb43cc827f08b20e0433483b315ba2c4453d8bd90432053a13fc3d707de0fc41a6841f10120fa410b827f05322f1456e8b11237e29ea14cc217162e0a645698ae514822a7c3fe95fd127e20943c98071056d0a663c0871314e62a0c3a087fd0b0e1eac4a689390ce2511213fc2170f2e1e64396875d07e20fbc1eb834d083e20241f488f9162e2f645e28add162229ec334835b0e82040413f829906de2eac8f2888a962f085c3cb87990f021cb438e872f0ece02a45a4871314fe19a414c829525791c4e3898b17179646fe0968b538e8247525a4c7970f321cb43ae8ad315ca29045708a9f06b61ff433495fd04fe0a648df893491f31e043b683f107de0f5c1a6880907d22d240a7873115a62b945208aaf0e821ff4096867320961dbc49f82a5267d1cc63988a5b14e62a0c33987410ffa161c47c876e8e6304b43988bcb0e271ff42c38712829f0fbc1eb83e9178a2b745a28a7b020219cc096814e9693540c57f473182021cc40a787fd0ce62d22555c12d10d526be1418287155526ae4d789ab16a65a9a334c6df297e19a423384f52a5f133c35c8708aa4b0a1c1ad812d298a053c49a8101237f4794563414fa98a46fc0a75503961e2c5454f8a5329f319cc108489f913e222a108c74102020844a6254bda8a65312a5dc6f105321bda95ad42d256952a603180872a06483a8d5c4d3235551ae269847888d718b4332846b005d4d3e27397db0a05322e3d285ff19154bb618b8a5497031354066891296fb2df45c051ef8bfe5c849aa5185807a54aa8b4c1fb04b13a5627397a6991752f49284c139812302c3ff8be4853b304c0cf829d1abd28e630995f08f8f57ac1728402884709643be80d323f50a768c29169034a067c7b68b9f032e28e47c281a5033e3db48b480df053a4d8c7d684991f250a760cf8c8b22d206940cf8f6d063e0b7c14e8049261d0a760cf81a51eda2e7c8b480d5053a139c2718e9524aa3a3a14ec1a5033e3db48b4819701fe2e7c01c829d0f8e058c06f91ef013220cc46c837505ba11041fd84232bbe096a8f7c44105a60dd41e383fa853b065c0cf81a51eda2e7c8b480df053a184cb38985b25d90a760cb819f034a3db45cf9169147203fc14e91eea5db0b74b6651ef81aa3ebc7c28e8d296a1344273883323f2236497685029d2b139c2728e94853b037c26b829c947347bc26b80df01fe0a763e49675283a11341758ba308060a74381937d2bd63ecc7d58a391f6147be2c08faea2d3067c8f1916923de2e7c0d2819f1eda00e40cb934f0c263e14a358f93033e12647d6546b89a257c49a3c4d12c2214ac298924900c60124262856d227e4d1ca3a8738a82f1b7c409534fa69e3e129c9c4e30bf249429a7c4d11f5e0b64a95934f107212bc48e86a926e318c4924534f89a20b64a959251107224748da86310d5e1e848fc92ed9f6617e47d552e3a2ee58745d35251a9e254aa90dc451262147be0cb819f034a3db45cf91e3007245a47c282e505aa026441988d919160124b3a87c90d3e08a426b8fa90b5616b49e285f12922578438585032442139c2718e8ea3c7127c7d651d78bf2467eae18502a31744f434188990022454a609cc13230b067c7cd5169833e3dda8acc69305ca57820c1d285030544fe3b5876909113ea690d968c9edf1e84a874f5faa5644fc8a94c13833e30462528fac97d7304460987ff17d52e8e37f94b897434a14295929129992e7e0cf81ab1f512dfe7a981a31e0d1aee1c1837f04251ace35986bb099d2df65cf8b7f0fe22df25cfc7f90fea2e7a5c0cba317021ffc5d04f118f923c4268cc04f09a23dba689c7bf05ca54ba686d4572fc133e613283112c2933760dd946a914b1774a5d486b882247bc0f4886b1149335620e8212874b10241d24cc5836250e2656c7d125ce) (ReplayFast.packedGroup 6 0x4f22c3c049249211e43ab93d28acf056c1b481630092008c1288087225618440ae87670baa17442e6913b261e0a342c385670fce11f4a3591968b0f5f84bf8858589825dca2b3c5e70bde183c308864b0fcd10a621482d08a9b15bcbe745498ad21194298852b256914e60eb8cc48a4f1a4c1e582e5160a0b3a282c1b103de50e2261c3cb05ca539a25ec12527320482234c58f11b1116e0ec95e8883f3d442fa8f4888372e7c4478f32882b52ec8d886f0881f22fc83443e9adee0e665b69068870f19d45cb435d9a1a134c23d435babd6464c093428f851e2d9c33a8c14869b018c14d8664862b61540c9429985b2255c17b800122e10a2618a8699078e0b42143d84b24110a163a5877c850347cc93985ff0f4a4374944427f8b7a24f2137c4d10a565842113c05f2e1108762ba84fd2e09086682281eb9dc603546dc4177a08e3b9406a8dba82e7143429c40c9883a106c0644155825a102c44a414b873a04043a391b682630504bd741098b120e1a082d6690d8102ee2b485aa8043041420f814b0892008440487990176601c10c84cd069a0a641f783d707d25534c2a8120820b052c01088090cee0fbc1f884bf23f215d4140807101b2082c082402b913e00aa082c41f101200843cc87e70dbe601c33b85b10bb6052c12a8217017604241ae834d05320fc41f783e904de04c45628acb147a2a6c568898112fe2b34564839d025a10443c3886b0a921e4c0bb810510a6219c8d4889503d6153414282892c9a4502098c41f101200843cc87e70dbe052c12a80bb02120d3414c83f107de0fa40988aa715ae2bdc5788a49073a1e1c0aa84148263042420783ef1012008433b85db083e1e643f386df04de052c12a821701760d741a6829907e20fa4143835b02e6293c5228131043a0d3420f880905320fbc1f48a3f073e089a0b9c39915aa05cc13f841590a61e4a1ccc12d073a09fc9e7435b954228ec54e812f19010a060a58449004220243cc80bb300e08641a682e301c509be3b0876315dd089e3bf8a4c843b207445084388433202420f8767015205d4371932a842317d42f98fa68417577414e8b7e82eb4b5c065417387520e9c56c85431559008616983e907ae0fbc1f881090176052c010817302ea20241a6870c82eb1ae49004173869a20243854155881e5132016c72f0e3a192c460853e80570e74b004021832209541a6841f10120a64216802b004212f409085ab04165c643f3871d0f0211a401689771342263c4e389bb020605ccc288f08805b16c425e85ab004200ac090845b0322085c0aa802d05e208442c28219134a25bc4ae899b0e8e040c1ce96011ec23c247918891104e05d41968905129e220c30395190f5908662c291c302e625c40818f088423267c4ba8173155505564b6897b130a265c4c5839d02aa041c8d99600841712f4261926e82970b8c0a5414fae8a3ad20a5c34d101202ec07284150dca295205dc3ef07ae202420f834d048211641c1814b0176082c66a802b0bbe480405180e48177052c37286df0482107c1a6880908b20edc1d983990706042414c83f107de0f5c1f480bb029e1fa42ef85d90bc2159c5ff82110432028c07496ed0111086637286df06ba48042d5802b004211940908219132625f44c6896d130626bc4c28673025e103ca5e42199bca0bbcc0c8df71e663f6c0cc8f868423107c404834d07d20f5c1f78299048211641c1814b029e1fa42f085d90bbe16c41db8219240226d44bc8995138a26fc08082108433052c05d841f10120d341eb82990482116437280a301d25bb41d98088829f1b943cc87e1044d052e120841f069a202422c83b707660a641f883ef07ae0fa4b8c87e710fa052c2d885df0bc21c740158021097a064c09085ab08d2053c4da8979132a27244df89bd02021d1cc288504829f26ac38486b505de37944c2826f13210426404841f069a042412084590702053c37280bf0639053e0a781090482107c1a6880908b20ecc1cc838305320fc41f783d707d208643cc821d2e32089e10781930052496a10ec34d083e2024084824108b20e0439687990f2e19a40a783b307320a641f783d707d21f840a589a9136e25cc4d994f9130d08663f487e70bbe17642f0821914e625cc5208a8314b629ec90087fd0d721cac1378a7914fa46ec3ab84730c9d08662d8821915a62f145e18227025e087210cc6df0e8208641408101044e0dbc5a28bd9111a19cc49b94c485031b7c2d8828084331b7c2d8821905032b945708add15b61ff424187d484331d04080836f11222094b028b4329f22f520a7c41f069a2024084824108b20edc14c83ef07ae0fa45e48a8115c604040a787e90b6217642f08bdd17ae08461138548829f107c1a688090212090422c83b707ae0a641f789b907660e0c3cc814b0fc24804109820f014602ec0c980e9003a02220a5c7970f320d3440497190bc654ba084c3f107de0f5c1a6841f10120fa40a7810904222f2458a8ae317c20d6c1ce8219025a0404b00888b112220940a5807105021cb43cc87970a4e2ebc13f8bdf0dbe52fc334838105361c248f890b505de038a293c809069a1b9420ac2e50e110a06c0387e7175e1b7c5ef827f8ec21c42108c8090efd04261eb834d083e202414c83e9029e2a041f783f1076e47c412a81531506290453d858714e6)) (q (ReplayFast.packedGroup 6 0x1eb602e87ac90a7214c83e4ac989f628fc5644b0193662c0458880af00b6126c2498cff1b2a2c346b24b1193661804270845f0936374469b84931b2a140c46c88d724f260b442f8d651a9a5c342af930326ae46546e94b0f8a02133a586ccdd0376039c8c44b0581ce25da580c49b1b692bfea1b8e6095ef0074a344aefa86e38ca572c49315ad2b8e27d879115912b86349876e95bf18c456a4ad9a1ce2b647304add89a629e42ad8d0d14e62d74494930895b7075cb7f4ad9936658d402284db0c020bbc9f0984903763b8c9a78fac95af126c6c74ad589b61a4c8ad4ad3ae020e5c0b0962895a344f4bc14acd83ae149a46fc01f10e70c5c16545678c0210d4adf88df10e6159c1184ac989f654fc8aa84ce958f4ffc21c4ac5a4f23562557c0e72735267e340899e955b024ca3f4aab89f628fa4d9c9b31fd12a7e37f8a9e954f26fc30d4aa185c253aa54fc2eb0f6652e254ec1d72b152a6e1e682ce950717fcb434a8183ae0bc49934465a6ca271a113c465044d1ace23286b294ff119495a472388ca1c8a53ec46526b91036232840c85271194149413388ca04ca53dc465189d0a2e232828a822311940884a7988ca45720a1c465028529ce23293e894df119471d46eb88ca1baa089c4650225296e232940a94a71194a2d4a4d88ca49b2524c46527cd291623292288f2311943c84a4188ca52da51fc465285928f62329150947311948af494988ca2522267c465099d00be232802e946b1a0c047803b05b652d491688311066605ca004a2991ae560a189c3c706260b3248bca29122e0d924e4c0a105e258ca4e3c46505ca344c34684ff22ba0c5c99c92bb2c2a0f34133862d0e721bec2b8890a938b404c80549bf88ca32320a6c85b029924b6496939e937b1c04b8149bb808a5722465c52308ba49cc45c88cb0b221424340946290c300fc43049b9832e23ba4dbc5230b1909d61308274936b44f49cf49b389323fea4d7c49f1ff526ae02695c89353127c6bb49a588ca1364c2484fd0ad24b3494d49a1804a574a4cfc7a12f492676026899b85d2187a4ccd7b30c5a5f1a4cbc04d2fd105d6a028174932b15a49b048f388ca134c9b98ba3061e13fcbd9915d1a1a1e448d8943307260e041c6857711e5264e0d883cb2d8d264634982d0931f034c061435f86be0d8440d475b8eb60eb41ba498d852246c24c5cd8f01aa3ad24c3c5f10d3e08a438187bd0c8619145b484d7250a1694a48979c930b4d34924498380b633fa4c0c1e309e2068c9f6468f8d1e4ec47f0497f809e14f24afcb1916020c94586421b92be088c10f821b148d25f63ab92b892f7157c4a94979839e527c2b7897092ef0b8c8c04975819e614a4b9c5192af525c623280f50096063c3c5821325de4d724b7cf9b1e8a3b4486093b91c9d25b63fa87f91469167e2cf859d0805258602d84ed26b200149f7495daa3220c24a0d48d308d24fea4286b8927349ac072492b8a56169a14dc465052a0a6c017490b88ca4b3cc1187e882ab0e8c0aa892a91f3134427e854891e7083c0ba48e99a4e06ac6a648c1854e374a0b1c56902c522fe0cd938b262d229644f819b1ef1227e8fe8f6c9123505c40c433b80d2530c27c82f106761242447c8312969222e1e581b12d220b42441c2a5055241521eec2d107ba0b2a43ec78329a521ae228881882d31a0c0b486a890cf180483b47ab89ca20cc0504797835216f232bc58320ed119e3d595452c01119632b846508ce417483484990f2d214e63d8ee4904f0734740482580b656a21e2c36f2c060f1240ec1bb27c1202617b87d5807a4f5a3c3cffb0bf6430a203c40726521e1a3b2c7650ece20423d6c961018d1e5e232846730b91e1e3c3912c8ee70a34c014429833610a2261c69309851dc60e58a388edf0bacaf2460d8c1a23ca157c381055d1d8e0318b6a8ebb10b4c0240ab89b202aa39ec3bd23451cc628888a480db13dc036472baeea266238ac19b28bd1c4e27b92aa8e231304bf546e3897e516236ecc91253d042e01c9226806700cc08546b989ca0d4a33bc6292f69158627785608ce75d9cb2a467188be5c6a229ccdf08a519a605380e68cbb078c7b6465788ce5d52327c03b1d29181e20d8de88bb30b9416745d5863a0b2a2e6c42b234d16f60f093ec8b535ce49f9822126bd161e2af94008acf075c96145138c024d3a22dd7db2b7d10a6009800f227244f422d43a989a623a202fc06300be155a097c12f0752471c3b84369aca65372142c38323d10926031848a83071f34a884163809212fc2b89249303e11e20adc15d02b6183c124823f0ace161c26084bf097600a4ae5928d050a17ba0adc15d02b601240b184bb09ea13ec23c8587027a143c07e81f32cfe17a43cd842511e61f9a0b1c36902ba056c024846502c6492423c85870a62143c2b494cd01fa492c31381b30305058e01484c102c607f4b4e8285884a10a20b1c4d3249a12fc1b4802302ba058c024913b261e16a42de82450476093c2f3813d251a144c246806d250e1974383879b235a1f9c142847d2bb21d4c40c4285850a1d4440c45bd89a649341b4802302ba056c0b18049010e483c09e94fb01fa1c84399850f0c9211f22d4d24d097e0da40b1969d0bca08eca54813c8acf0da4011815d02b6058c024860f04a2021c89585670b0e12ec25f85ef2462) (q (ReplayFast.packedGroup 6 0xf4601d8099106244f48a082f1029e1a7c51a8c150b0a43e41e890fa88a7342c02d89811f5a114c6408f549c7706ac9f64de98aea260a693c1c304b1110e221941e932b035c182844d06a90f4e01d848107a626cc03d8cbf27de41ec4ca8d0784d63eb24cac03b093626542688099107220c487b8d0b1b72247489e8049236a5e0c23c863121de4ab4bab4cbf829e07ae24d81ea997709ac7c24b1980e205da514cfa9147121163e486930a023ea4a6643d3a0f621140a7831f05be126c1e982d31b72342c024844d03961f2420083c7261d0f4e83d849b108a135c0a7831f05be00ec04c8831227a07ac8a082f11b72342c024924928d64c3c322852b28660b841e98f68908b053c24d907b108a265616d90f6908b482c268831f05be00ec04c8839123a07ac6858db921ee3d5492480490c624c3ca0890f924aa43bc9ec965f1f5920a62b787708f0b265445a81c51ac207dc2ab463f8f9a51922d7c2e513ed159687585f321e5053e249814e84e316bcb454235811e4c745144185a8123df20a7d04509c21204540849b27ba0b544188833227a236411a81852506363c0a7827120ee47dc693427185aa126c6c793dd106244f494184e10902053c65d8cbf107220cc46c956d123a023c22f857d04e241e42b493cd14de26cc58c86b92a32504449e88450f0a18d431f82031f0a15944144271890256042fc82711366420447cc4bb098a1dc20c2c235030a41fa11aca8127ba20cc46c8831227a20e448e82d5093637a4941956d0be238ec268920b1b7201248da84791a0e3b8c68586310eae14ac47c805d282243bc87b87870c8650cc06992850f6200b4a7f8085046a263a71dc2d509c24f74418913d250620cc46c849b090236e471d8e7d1366439c7719583279a43ba73ec2292b0247dc8818d171dda442c27e84d30d265ada71dca3521cd37a60c290f89ba309ac14e4d658c022f2a0c2c18520892f2e0d4968684e356046b289b2830b09c40c28bcb20f53596b7c92612d2e3e140eb92fd1e61349eac189b3279a41e25e5c4e1179654ccbd684d10076342c6938a790ada15aca1991b49a4f342cbd6804921ee49442c2922129ee33fe3c390ee99bf158c2cd919525f92f2e24d84e1090236e4bd6804921ce342c16a91f7244226ca138c2711dc506161388481030a337c9e48bca99bf2b946ef45c9924217249614bdd906223441d7427197ba2a0483d8cdf208a134467f827121dd33fe9ee8831227a513c0eb805b09025e0c9cf90f7136633147d64cdf89c2016ca5a8831227a02d4178869f09a258d42c28049130a53dc8dd90ef273e0f2c7d64bdd97ba439a663c5f91d292f765ee9044995700ec646c2db1d2932062f984e12b112f76540953317ba41ec270805b27ba20c489e80b505e2313c64090f721de43ec39bc68d0e6d320627093dd1062313c01d869f24a217c42c290ef21f61f6c4b94c4f85aa00ec60ac5ff1d292ffe9a28cc697c3157c2cd80ed077e59925eecbdd15012f7e1df826113212f762f98bd980762f5e16a8e9495032b94730497380b644f446180b51502513a140c5ff0a0623648f782810c6225ca5e5c49b1a462b9604a8481093206145bf8bcb15c92f562ae85f32562560a5e5c095090212645d58184979301443b848df8d1a5fa417788de978f1b1c5e2c7bf0e152f0e0a39386976734349b94baf81ba32ba5d6c60113652eae0e397fa974b0364c294b9f9866007c5cbc1c727c12dfe06c80452b212db61f38caa96d703349cd4b659dda03546e14b53808a19ba496c05b125906be0d792569693036ca0a4b47839a13540259426968b4f3475a4b43a3e64d549a48280967b15cc2674b3989fa4f0a58cc0a720f92c5e1908bb295af1b043db93bc8b93075c3e685c8943713fc5264185830a39824e4c4ff134b1344338484589fa2722135c56f04d50d8634982e51ae509ae0df84c2830b06144d9826b09260d8442289ab00b6609c83c4845892626ac422499789b2286a422c4d91d6a126c50d8d8e8f131a349c6475f819a4862338c56914990d8626c82718d322902135c1851366265c249827106c2126c4d5857d04d613646c794232041141e169861e86c3124c13889ab1366126c34184e108be0d846c78eb51e6256547c296e3134a41e21b0cad7252e3ad2138c49b137636f2135c68300b6024422f82d705ee4a0c4ab91f52b5e20fc42282710c6a18fc135875f23e619c44438019127a1e24b2e83610a0d265e0c28997093626ec6dd4997830a124c24d89971602363a58acf55066a3eb2580c0452fd12b662fd90f293070b741e595a0830b2b640c28e6090a7069c6f7418593662c0487388531306061493c8ef909aa49243188b15284a3ddc28c860109c2140c16b88d92c362c4e0cb97fa830b260c42990e7160226cc300818524f23be428c84d5249218c42708b13284a3a9a589c6010a060b5c46c92732c365bcc0d3982d1cf9260e42990e7160226cc249898324f23e2a4c1c4e108be573484694d713063ae24a4c0db1625214e87389b310a62c5c4a44b158c02504c58a4b17a4f2180477c85191f5e2c5698b942f2de52c4e17481bb27452526249907c90a7439c580894910a52c4626a8a1b85c661224a4c9b30c023b940c2cef909aa492402280cd00ba4a540428185131a252450d86172f9a481a429c8531601) (ReplayFast.packedGroup 6 0x7046b0915505aa09ac0a7848122be0714456906919da31328afc14f2182053c7cd93d91e894576836954725f92f7e8a393c90383053c7f58d6103822abc0a78ed100b62f7ca5893f08383053c240914722aa41a40e08464a2ab1204baa4d61937e0b12626c04902ba07146b0853325fe154c6265147829e369c7eac14f1fa931d663a8c730e7144b667696809333573cabb8fd692633f5c9f8906c91e707f44984861886a180c11848598362130a40fc5f51cb518fe022881c8b7b13fc0eb80bf0c7e171a162c2c5029e42fa220c039034a4e0c9f842c5858a053c24088f300b6218403785bd103e110442c912d0dfe266401d914722d52166a018858a25b54c481d4de9a18226047cd4441858a23cc430881f155e01bc2208de9029e00ec4e3883122aa3faa4e3d40929363db2220c86109a629cc16288f3103e2abc240844100b613b40a78bdf00761e5c7f5481f8b7a053c40f914722b9266626993b30c86013c34684fb2a7e10543f0932128d521660a7903b093a360240fc14f1332271a2dec8f300b602440a7845f225a16f48b891950072538c4188835227a44e48a082f110b2207c7d04859a25a053c4798861058a2abc2de919529c620c4269915f09f621628afd13d22820bc437f868d0902457a8cacf4b093a35128b8c2c528062aba42cd4e3106e45940d5814f10b2127434682eb0ede2e8c6d987a124fd21660a7849d1b5516f61628aaf0902110443082c511e644b4037805b0122117c2de88590076025c4188835227a44e48a082f122e2455401d881f1ed9455689e8049029e25848aa8c8706b945c60a78f1712c23c122dec86111e644b4269805b09da053c53985bd22e20a1c7f5517189a629cc5efc14f218116f67b58f171e9200ec2de481f81da4c0c5ef881ea25b0b14430806f09a623cc02d814f225a40ec67d8f4b1caa50dc17693891b5a4dcc7f881491a1a5ff486a512d938e44b48a348618902556c0a7848110c25d54837516b9f42260486a515f8dea18b49dd515db06639528aac05b029e4fc498b8f9e90c3455443088f3090211040a784951fae25848add4031f05455643084812ab644b60a78999a86e393a430c14f058a218481d48f3858a2664037814f0902271c17588f31da1271e1628aae93330b140a78481138e40ec4cc8ed6938f0b1455789c7029e035424a8eb2955f053c81a4861829e125480f42c5829e42fc0a790c3058a60cc16290dd225a013440e868d05ce016c276814f08be2abc4308f9a955f053c7a2466b972e2aba162c4812a6244b486e823d009245548ad82a727ba20c489e914105e20b143354b6d85961b0c130941a8cd7134c346814f09020b94689977126ca0b2c13e877704c218b413383cd226618c4c2b8b6d264219ac0d18c86a2b7455486e8049225a08f4269868d029e12041728d1326ca1ddc15393dd106244f48a082f1059609f4ab182610c5a44cc3188b6d0cd606ac0d18f04a2ab0b5411e5151886a180c5f2512d829e430c0a78ed1225a451e0a79534a25b120486e97ad08c943760a7953d218540a60d495cf107220dc4438871086a4a2a232c04908c9402e3018fea9fc352bc7f04fe987f25bc27f0d8350af61c843264faf81ee03d42bd4f87b06a133a7bec0f5005d3da6a1a84ce9e673ccc7b48dac9ef334349674f699e660a9c6c04515805e145407e4f61804606327a8c26105ca21ca799c2a5055240ea479d7b3027e1da447949c78902556a395c4db14f21a3427f83170e5656ec43989c72ac6009431687210e3a15ec96185df0df53c8e1c691b123893c4606691809d5b409c0538eac978b439c905907a8933124c24c907a967b2cf49bc478582ba1e1259ecbc52cf91a5e29a940688671f8434b42ab855610cc198478989ae1bf43c443cf8be6593a0c8c1b1079e0642348c691167911ae14d846a9e130c5c39b4465ab76119275cc1b7287139f63498e3b85ca558a232c4d30d1a0b942324df589ae1a3437f830705c24eacb0a8ba329d61d44316826715c5212642482c72c6537a624084409a2f1f242698703089e1dbc7888765292132fe26987bd0c265b2c5b494930d89203e6de80d51dcd115629594330fb2203c40a84550ef9053e24c814e9903184c8e44c4d8c8a190c974444181be1102571c30730862b8cc224ae58dfe0c1c17093a70c5a45ac379978709f659e4b33479b8abe4782220c6ff060e0b8496d984306aa18b4220845722d61bcc27d879b0fd10c6e215831a95033ea42d649a1a05209ac7b84995989a513a24dc9a12485114e06b949687a7185451043d185c226520a7ca810926053a0f5d4ef25c1053e0a78ae509c2120401d83d320f60f4422982d305b607ac02d93ef093606a4a4d93ed1062075c0f0913d22820bc47d68de921dd126e10b831f00de345cc27910b1f6e012426994030d264d94886876f1896443c6fa893e88a70f4c83d83d109c247dc1e990e68887075c98243d18076053c24089b307a20b4c16d8cbf21ce110cb1a844d01be43bc22994092e9a3eb2229c831227a44e48a0944f05e2075c87b827d198a602c1df8fad26063d52221c05b09c2260468590f71f5a13246628f5503ae38ea1e8c4811366053c18f806f007607ac24d90e71a1636e4024930f06fe114c87783d121ee134c92486450efa110c51acc1521f5110e30887030885)))) (q (q (ReplayFast.packedGroup 6 0x2f605e8feb0b97172c8cc8ee28b9719e402297e91ec619e447a806315ca46648f491f521ce139c34684db17761a7c11486011f5a342c0ec97db033a58f497b90fb0b96177437189e5013e2a8a8fac46d008a018c8e2c4db238947a631f8678a38b0bbc8e293e0a333127c7b1c8f50cf23d8c34f822917be3ad27b1c679008a5fa405e88f50cf23d8c34f822917be18fc8cc51e58c024d3c7c251c58d1a2eec27b8fe1294e1b1c3c883e70af6144424886e104f946667c2851320ed31368f2817a97bf01146268bde9ec7011434f82291ec601149f081972c9218fc7b6869f04522a147ee91b71fc93d8e7ec8c4d89ee31325efc68d09b62eeca1b80632c2214348d692f6953f492489f94348cf323d403180bd2332153433c8a9f17be3d8c24f8e91177220c44688f71137e3bd27b8c4e30bf65b942a292f69ec7127c74e4bdfae5a2a7e47a84f72332296c5ef867911ea46642a6869f045202f454f8e971d0e0bd475b4bdf8cf2466447a84551bb119e68cc89bf0cf1275e036914a8cf347147b888f52332153426b80bd0d1a08345ef849f0cf226240728bbb0ab63eb40cd8b9112a6275c0e88f6297bf2f7c7b8417982f247960069488a38b5cb47b84e19893e38627b8d199137e3dc28d9c00d27d93dc647a91990a9a46cc8e284d70d1a47944c484e700763dc40ec819b27da025c5dd800d1062156ca204f7180763e247b885fb17ad479647a845523312e862988ba0a38b466447a84f714b6471447a91990a9a02f47b68fd91ff2578c905856323c23c628e2c8f5233202f422a8e0ca3334664ab091c4a393127c77651c5a3323ad48dfc69f04522a7a8cccae523321ca427386012e5a06a401e96869efb011c7be51998d3e08a454f907715ca139c300919923671a7c1148a9f1c654676a4d9613106146660d4912380765a1a818cf731c652b9605e89af15c90d661ac919910212a7e47a84f700c602f426996112492190c97b806d227e25f454f80e526c645249854ae595ca02f447a8fd90d3e08a47b9c4f70092313689f835c95cb2b945efc0bd135d2b9605e88f5154f1a7c1148fd9150b13dc03184d32c22492432192f700da44fc285897d153e46a24fbca852c7923d68ca81c11d8602f44d981c111ea0114ae496490c7e5e84850934f1f2523d605e8ae50382039417289f711ea0b5472149f7936607048d184d32d765e844fb8aa70c39116e273903108b63dca4dac52317be4f7a47ac1c1205d02f69ce80bc861b142447a89b6817b02f48d9830d189a15344c491231c9e26242a690c31da218ecb3a9035054e0b549ee91331062003c7cd89b52181448eb3a8eb31c6241bc7c1901f20da551c15382d509e24bf4a3c8f2f05e2057417283610cee5852626c0bd236631348df8e4f218618ec81a8ce919da42fc16a93df245e15047a282f100da14640e1933915a5313618680bd20d11f768ee8f44817b0c340f891b3017a018c186967513121f748e38c4d093e43bc4c4849f007a411416a8e950bf243ea626d67520f247a462647dd8f92072cb3a854d0f121bf430984512aae205440c864d22f61f74aae960704b13aee4df90ee989b00ec74a85f9210102f618680bd03e33b8c24f8eb4817b47248d9830d238a46fc05e41ed83463aeca7040bd817a1ca424f90451f5a4f7462781a3106243ec93381f0817b1a7c11481ed017a1ca624f90e6817b127c8228f55189e148c87d80bd03e3313487741ed8362011c0ae919d2f224a3c07a936703e207b41b887292d8a448c1cb51c5a3920c348df9077238a00ec8f2940927ba3dc28f2c8311f0a40840d19267189e41e46269080a38b41dc8f29027189e471484751e58d1a47928f8c2f103ae55428f4c2d520414796810922f05e238ea8eac7372101472618691c7ae5a38ca8e2c2e52a2a344a8e1c6ff05c2610c8d79270a37f037c22686ff060e0b841aa51b789ce17e49339566a36707041868ec703820c348d1d75522d7549c831446f824611bc14f8af69d8f5d5482d437daf8a38ba186c30d06fa11569a397ce86fb0c340e0837d21263364721869f0452012422a9675100e42ac01d916b013220cc46c85031beb17e485144558f121bf430987bd0c8a1154a35437d861a0d5c6fa430d89a60c3476380632c22492497b806d0c8a142c29e91a302ba0df415a9800a35b01b48d4d19b234f600415a83830aa9468e26992492c22018c97b864309ee44fc4be850b00da0124325815d30020ad41c1835d0aa93b1e76391958382424a763c1c1214207047638cd900921a7c114835c9d8f0c3476381c1205e45c69ee883311b2560c851516b85aa40ba763c1c11c852b8e9b1930b00da4522379d64b1f210c361ab80df0dfe01243468ae32a7e0c343794ae381be012427b86f2900f138c2738ec68de71bfc269868d060e0b8496d936517460d54316826715c6201c379515fadae38c26b0d18f1d151c6e38d97c8989b1bf43df921a95370b9454d42c589ae15bc53c41c183820c7c16f84811bea0b125efd66d0b25237eba28eb2847b24b493380052709070616281c1047a2f7c626814f11be3b42626c14f1a42127472a4a5389fe135c346831705ca344c1b0933919f2294c8d886fa847b07045ef823d015e1204c14955a97bf0704580823c955f0bbcaf0465d83c219720e0cbdf029e3b448a382c5155e) (q (ReplayFast.packedGroup 6 0x43ea2decffb08aa06140d4845500762efc7714425858a0c1c27b868d0dfe54fc34f822928ca16f426982e130864eac5268d13084a3de22dec0b1182d061622a82c501621c540c285bd017a360a2dec55d0be6138c034803b063e49042de88fb1066526ca674883809e35320c2c4a5058a115438a888301620c5c2f984e30076530c94c80e903ae07bc5da85452cae23ec41993dd0309220e2ae85f309c601a492185bd11f620cca4e8ffa8e2b0b140588715110623d462f8db691eb13dc37f830f28ca4a6444f8dc891071c541628455016223d45298c5f062e17fc05894c3253203a411b81ef056e220c88c89e51f75294e162871511ea02c462f82c508aa1c5447a83170162530c94c80e9048608dc0f782b711063eec0d18ab491eb13dc18786ff28ca4a6444f90ee8e2b115416280b1094a1c5415b88f505e248bc6c148f58e2a23d4a619299304a03a411b81ef1b0e371c6b182a713cb1bf40d18ab691eb317c6c382a7245e0bc4a61929901d2090c11b81ef156a068c6b1471589ee1a3437f830f28ca4a642158715061e4a6427b86ff28ca227e2f08bb48e2b127c6c984d30ede242a2dec0690dfe0c3c92085bd25311b8e3008e128cf315142e045cb8fea2d822b3c0e90c3227b222ad6c308a9130e273913d11a2320caa844558162348a162c0b1058a0d760e08d48858b07046ce40b1816227342b389bf06ba43042e584c30dc61154058856706ba430c9ee8831227220e443c82d5058a453c00994df1f3511562e5856708aa02c4be79347137e0b14261835d01aa3e0c836901f20de066c0ed803b05aa0a9c04e88391062221c43c91392daa4fec83a801326861e222b3c35d217e159c2e584c301620d7433c90c303521a347a893768dc70d74058867981aa40d22e5c35d1c9d159e2b384c30cf2172c10b845506ba02c416a86e3113e41ac83789990e2a0a9c41c906d110e5b547849074913f5ec444f47158b62011c16a803b042e06a44e396a50bee20e441888370a5221e489c88710a325f447c1906f27fa1c54153801328311b8e2b3867905aa00ec26185cb042e11541ae80b11bca027441888372272459437188f520d25eb47b946e38dc63bfa47ac45506ba33d444f906c8dc75aac28c97d11f0650f4797467988aa0d7405880d51952227c80f45cb88aa0d74058868d09fe19e22b3c45506ba315c44f8e3089870d74058805d01aa130c16289bf0ace1b8c7e38e1105aa3fc47f782a70b963c5c02388f504c200bc07995552dfd172e7b680d51f8e0b5456d92fc89870d74058805d0986159c2e582d527923fc47f682a70c76477478b88f5002609847be8f6d153a5bfa47ac63b2265172e9e48e108acf02c41ae84552792325c44f8fd6898703549e48fc688ab46541aec0b1139a02c42e5835d0ace1154261805d01aa4adc9ee883111a2127c47a89bf21ce127c16a805d09fe119478490fa91eb3eb47b890ee8987159c22a80b106ba172c34f822900ba13fc44f84c327ba0b5441888d111ea3e2c7b89089137e42142328f09211d23d69ee883311b220e444382d5245e0a9c17895812daa475483c489f9ee62a12261c69f045203542618f732041130e34f8229150a408222ac4550162127c26147e3986e0312261d3c91ff511561ae869f045202c422a93cd1ee63f6222ac56706ba1a7c11480b108aa130c9e48a851fbd130e91782f12986034c553445589860d7405880d527923f2c22a8fc48987159c1ae85cb01621f8c44f857d0d3e08a406a84c318ba41ea44fc57d0d3e08a406a922f05e2530c06984c3950a130a3f1c57d007603549e380d31eda271c261889f183a157c41b84d32c2245949844567ae5a0d7434f8229206223d405885cb06ba159c3f197cf268e38ca3f1c69f04522a1471a45678fc61a7c1148a850c0201746fd8e370abe067427195810ace235cb7f92191c7e234437e85bc8fc7035427f868d0fc6388247ac0b111ea4f3470948f586ba02c447a93c91c3123d606a84ff0d1a4f2470687e389a658449d88bb500da14348d444658c0240a21aec35d0382127c852435d81621b8c0e08465137e42840e080d513661f8c1ae93dd106e459434f82290c0223d44df906319c22b7247ad3dd1072221c16a89b3038248bc15396d505e21cdc855435d8d3e08a480e8ca300920d72232c1c101621f8c47a869f045245c42328a5320bd23d634f822901aa119480e47e38d3e08a42328e2e8dc74f2405845cb81621a3418b8e3a89873f6c7e28e0d1fba02f6b4993dc816302c458080bd11ea02c42e586e3137e15341588e4e840b13dc55091c28163172c85f85cb2186279431d8205016202f42e58ed11f36076442e98331e89081631f80b18b9642fc2e590c3040a279405e85cb11ea2a7c0d4803d09ee018c346863b05623b449ef949b10624bdc036913f19d23e6c7a2913d227215440ec8429008e542c9bb800d206a02c437f82f10dee1f8c1cb920324190ac68608ed117223e6a102c5cb217e172c8618aa3040a15d40cb84c2840b279431d88f51546172c27b8063153e4f7c97b806d227e33a47a28551008e3df4130820526ee0e5c81a816105620222551c5cb1da2279402180bd0b9623d427b8a9f293620c4b0990c0953f172c72749e58b9623d43718cdb17be41a2371c5cb237e41a233cd06900c6134c1038a9f2761) (ReplayFast.packedGroup 6 0x127c69781e31589162e6ca8d4d0a12148c31894610b150d76ac188d924e60d746ca96dd1a990d76ac188d910be127c6a0943d158909ce139835c8b971cac3354273827e09cc20fc04d05de1a349b284db025660cc5288ef887ef1294822427384e612846f34273827e136c095868d04e62e5c00d801f25ee144493c8a9b0af509ce09f964901621864b2490130b8a136c095868d056e128420f86b505de2cb426d86c716b609cc59f83f70b951ad693c8fe08b970f84a9d45c589ee59248e14567935235b22a6d04b0bfe4102108c211169514d691185f32f2d115602581b52421107e15282a9204d087e300971282ab087c0aa418588561e3a09fc185038204fc84942b98fde185209fc18508aa04fc15c8c5718b238c43e497cf06130b947d442b9827e061405889890f923ccc15b82b90612038cbe789eb05aa329c1b94309857204fc3e484d72d9229e4184837385a6268c7d44309807602640588185027e15344c48f3305723e6c41c8887206a135c53c856b0ada156c03487c913120614058920b06560bc4a61929901d2075c1218731128a55a4aae853118e90ae6058813f13120adc0c28f3308aa407c16a82b908aa061409f854d196a32e426b8a79137e15ac184829d1e5e55bc5da9285223e0dcc29a8880861311540c2813f1312407c16a80b1056e3ccc01d868d013620e44438879061218c47a88278861301a40c28989203e1f2427b878920ea5b5419583311fae0bc40e59585030f2ae44008ab4827f04fc0c3421196c21fd45b14187830a393a09fc0b1027e0adc0c28f33030e038c10890348573038c4f5421185aa27aa0c3c2b909a602c409f82b7030a3ccc18481871b5a36a420f8d5d034600ec04e8839110e360403484f70ace1bf491783311b660bc421a94c3253260946b78243046e08446d545678076027441c88871a2636ccb6a922f156e0bc49bf8d6e883f02c40c2813f1e660adc15c84d30612061c6c08dad09ee197c178922e861301a434682d305aa5aec81b904b24320c5cab192c301d260947ba8243046e40e40d182118bea2ad20c3c185217e061c18482b909a629e42ad803b016204fc15b81851e6613dc04c8831227240d42b386fd245e45bc17894c32532609407481d703f2090c11b890b0b8a08440d193a115522ad420f86b5276508461088fa7165a2d8c35b85ca8b8b3e7c86d81a3156a1fec55d456789a61a3418b834185ca2db20c3c0b109ee04fc32f82f10572134c539830914f200ec15b81851e66026441c8187110e0d042e286fd245e159a32fc06929864e94074456780d213dc82585f51136159a0c3cae7192e03a40c345c589a629cc03484f7207233d41a086fd22e6436c17896d5274a3fba1a0c68d09ee5b242698f6914f21afc3e287bf2d321d2432d8558861306148614187a3d606a40c389d8857311540c29068840b45cc55b82f126fd04fe0c28e4f030a02c46d3818508aa00ec27b868d0dfe54fc18f82df040a0b4c09f82b920d2134c5d942b98572134cb5d91c285733acc835906d00aa26048ad413f8dfe13dcbd9830f027e197c32d929928ca227c21586ff016259e43608ba32c1a1c743f494032eda083c1c182b8840b061422a803b09ee1a3437f953f063e0b7c102906909a628f485f8f9b0346157ca04883722ca34341a0420588aa06148618205055200ec04c8831227a41a42e2830921962d6476943098dfe0c7c16f83090076026441b91650d1a5a940d183410c6244cc0078de91da10d0626983408b8b1bfc18f82df061206147cd43418d7e0d0423b430989a613dc346953f1ed24ec435f847b08ee006c3a9848d0cb65a62102c4f70d1a1bfc0c28069061e490c94c946503ae1f345da85450bc217148358999061208122e2c731276108168358fd7040a41b22dec069248510962128bb488ab02c4ba742058aba17dc2e24185816207043618d9d08aa00ec0c284f70d861a7c11480b1227e081415b89e50b7a038cba787c914a623d41698a2891eb482c271854d0d3e08a404c883311b223d437e85030bf235ac69d93d91aa523d627b913f09ae1a3447a86be94a735f46ca82d5054e27ae17289ea93cb02c40c286c3137e36da102c20503091b0e36196c291eb191432192852f9d1b0e361835c8e2b1f247d446c3830a08142de86c30a9a12842528ee31f5a2e245ac883f10664f74813920b1e4d1b0e0c284a51d7516f60c284d7176a29e403484258e624b0a102c9bf0409061605881851b6a5da40c2c4550162061421285bd0d86038c15b8d311b060a9c62789f10dfa36fa361c42508aa00ec16284f70d3e08a4058868d0dfe54fc38a88f50be65bdc269864f05a61b0ca5c8f690f425e141a348f58dfe36dc47a84e70d1a00ecb7b84d3147a25fe6af88fb83465a1a47ac5ff2e0636fa39bd4db1a7d1c562128185016234c22dec425016236e2212c4a5084a17cc22a818500760b142de8ee317ae41122dec4f70d1a1bfca9f84a100761a7c1148ee300aa26042de84d31f5a3da49d886bf08ee11ec2bb875312fd16f601d80551302500c7c5442588aa0614058842501c616f42ff86010be200ec38a8ee309ce015482282a527ba0b5441c8831106a221c89e882f06624bec5e180748e2b40647e7900d0c661cda2dec1850162109407184550b7a0adc77190ef208a0a9462789ed0c22))) (q (ReplayFast.packedGroup 6 0x136c65782ef3066071c1b38c0d173a2f0412a842117ea60ec1938b72879f11c41e787d10bf2136c3f7808b05de0d9c50243cf88e20f3c04592df2c8e41fa1e7c47101160f3c0458ee6879f1c5c27185f90a06236445c927308ba0244657983301b212846a88dc52902142413883cf0c62267a38bd0872b06235c89e8caf01b249e453c4471a2b211c22e0cc0d2e322f92238c5d501162a8423885c109ca1c5c7558de11dd622762ff919e8e2f1c5c72f80430fde43945eb4717893e41522e0d0571cee441c6278ef688e317e427185d5154211c42e0919f1bbd170602185f91bae3aa4271968703462a9c74244719542010c24f85d515461f4427185f915520bdc5eb814f0a06236446e88d724e622e444388ff227a234461e92e72892454c9ea87610c4612dc0f381e500b2170432c890d121e23b42388aa71c0511c60a7892f0a960f3c23887170f4218c444e86c105a60e82554caa1008617543f78aa30fa217e40458e2709c65a1c74a819705a62aa2551c4e30bf2022c5518eaf233e378a551c08b1cca010c2fc8bd720912a862ea808b134655f428188d910662a8481293dd1c6d2a864d1808b0baa1fbc550957d0fa20b9455181c315531bbc5024aa3afaa2a9c3038aa32d0e46dc6ec4aa785ca1a4cbc94aa38c0e5a1c6fd4aa1a05638f475e8c4f210d282e8688a0b1db63e94c2c8f4e953f157447745d581162a6c2ea4a9d8116431a54dc7ef0f925ab40e582eb089a5b34c2091b917d12a166cb84a521192a0e5ac95d129f929ce3f785f90fa2281630a8c0c8bab1fbc04585d5239611345398a048b6f2d342db8b7294f3422c75e8d9716b23e32539c5d50f8a1dda529cb8f14a32f3c313c26d16bd17562ea82ef2cce5b2c53d45d581161754b8c877f0c4e1bf251ec0e30e5f0adc79989f08bab022c2ea8a370d6a1b248728a3c8d6b134c04586b517d2038c3f598410fca0e341bf86bf0e5e1e649bd82b527621404c00911f2eb928f630a86f0946f134c326c2eb2cb11756045864d0baa1ad4b8c86fc8c9b022c2ea82e50d8252bc3f28be90c4f095487286c28bab28dc172808b0d821d2c32691d30c52189c1c0837f0ba928de04582eb089a1b04a5787e522ee2fa2514c14f1be9285609f8a1510061fec6124a15827e2fd43fb8bf094270a747a54a1191ee12b45414a0ba1a217d486c4a05a1ca185409f4525895a1494b5e983f2f7d268e2ff85f921050c964f88a0f064a28124a2c94513460a7479f443389f610ca460c2a51181229604a88a48b731cbc2dc47498fde1d224f5c5ff201525f62d88368900f1dac4be44e189c2201a4f2c4ef195916ce27185b28143139405045a9808216a2392c091231508ae1d1822a8a9313442a445b98e4a16e24ecc08b2fe11036030840c867f024419f4487a02a121a4e2c641306d26a653e8214934725140d1829d1e05266659d8b17169526262d1861892db39042ff8e44928b39146f581a11bf9242e8d18ec691eb092c12a85aa913f17e444dd0790f13127c877441d883a24e2058c0b10e921e24bd58fee8cbb1974bcc8e989127224c75b8fdd03b23e22449c65d1d2e076c743487396422c7c3f88b1c905b13dc031848900da44ec04446c398121b0c605481fa1f6127c84047f99b264c0471b40b1816258ec7fa478f9416288cb138803146d1e262fe85f51fd91d2630290130bf2400a395c72b0bea17fc81c472ba09a17e481b46ff983a17ecb8346fd945e28cc3f88a308de3303460587f517c91b0e3f88c0c8d6f283c51787f914651ad65188a2f0ffe283a346d1ff25ed01ae036806a8c3f4a3401745db8be209622e5cae9156e0c9456745c5942a25b45098a108b1710ac485456797d6224c60787f517cd12263b596b2825f29a45bd8b9b170e1d040974399a1f617fc873435da23e4bda162ce51103e394a139c7db0c22205a0e0c7532d8904fe6068c090ff22f92035d67b00d64bda058d1091389022e058813f0116176c0458273038242540588d9b027e426415482ef0e563b0416285cb0cd50b1613980b10382022c6cd8055027e592484f98331e760bbc66684db175e3f9c0d3860302924fdc13b9097105a29cc24492731f225ce482d408b827e162c05882730116369a095c63b0619022e09f82c50162022c335804d04e60e62045c13f2c9260cc13980b1058a3ccc15b8069170a04ac04585670c32059c87296c114bd04ae1ae8069027e0bbc26d812b0d1a21cc961801f238a17745da435da4f204fa162c13f063e0b7c26d82ed26e62e8c3a886ff025613dc34685c506ba2b22139c2730589176e177861f0b970134aad4273827e09cc2c5c68d09ee0bbc30f8aaf0036007c61986e10919107e0d3830c84e7107c09f82ef016209ccaad804d0b9509ce20f813f0d3e08a4177827301621224aad441f8d3e08a4139841f0acf04fc26d868d09f6133c2b88aab05de60cc058804d26ca122433596c92866617a244c4db0d1a13ec26785710dfe4dcca9f83a8883f02c4b7b435d8cb61bc42ed848884e704fc05881c104e60d746cf8da11b4660cc6a1849f1b16560c02688d9172e207442f89b3287a356a1aec0b1027e09cc1ae8dc3093e107c6c8435d816204fc139841f2c92136c095855b1b8e0bbcc19868d2ce6138cac188d911ae49cc45c88d106ba159c5cb8b8500364bdc2a296570b16) (q (ReplayFast.packedGroup 6 0xd4472c943705890d462ae87d10bfa00f40d48af306a23b6c06a8db1293a60fc47b88371e9e1fd443881b70462076c7d243518aba2e44c1f8fa5036e3d3a082c7ef0b82303421691cb2bf6304c0828350868f00f49b441ed82963fac03fc14b0fde022c1b1834702961fbc068807f03da10d41a384db063e17e40a587ef011618644e089c317ca60cc177828508d2560446c927324f243d458d81db1f725b74787446989c617e48438f390aba58f40d3846887a361043f28799099d07b60f687d102960d1c2fc87ef0116186c1e845b991ba235c47f88d113c90f4626d87ef07a107b60a5834700fe17e43f7808b1fc616e4068808b0c32288406681ec8b73138c2fc87ef01a2022c7508091063e1fbc30c900914421574073804509b660cc17793e113723c821a3d159068d124e27191d6868f01fc27185f902961fbc0458619068e1f44249919f093e39e2249d19f1c7910863f780d18c3603421b1c7d10c360d1e2fc83278fde108203fd15900fd034626b836280ff01fc2fc814b0fde022c30c834701a2124c19386591c59124e2fc87ef064e1752068c5f90fde0344710902b09b61f441e8cc0d05de0d9a068c5f90fde0c9c0688e3c868f17e43f78347064e17e41e890531c5a3abc7e9982703c201542498d8887a316e42fc8679286e0bb427184a107a119e627185f90a06235c89e89c3138239bc6f1851304e20784aa882eb1c121a04b2145b99c3a50dc0f643478bf201ec3f783470fa230343b387eb26fa1f94afd842b0e3a1cb458d88932e8e00a42dc465989b60bbcc2484a11b1117562fc8e6501a303445104493b06618fc79594f31efd0f466958dc51a72136cc1980911aa2069c54f434789c617e475e8e3d210e3f8c81581e1286e365c97d884310e2450cc198f38854313e403487d109c617e446b82a12b0e234417886532532544c248407fa2b217e40a587ef0116186403f83278fa2108203fc07f011641fc82480d5058b022cb2341ed894235ea03fc14b0fde186404a85f9011601fc0f681f981ca28820f6c03d09c617e404582eb092607e4b4381a903da42ba0fcc1ed136501fe2718fe31d7a421cac181e1035201fa0f6c4a1007a43ac4078fff03520d1c8ce87a12ccd05fe0238088829745640bf8505029605fc0f6906d21963e7cb5290cb01161fbc5c28e53007a068c1e890390d260b9418987eb03f20b5404e8ac1173a20dc0e187f322ca455c7a441f985ca2e1472981a307a240e416a8ac12a0e070c7a441ed829605fc5c28e5f02fe2e140a587ef011607b40fc82c509ca467c16a84a11b8e0b9406989fc858b1fbc04591071f7e17fc2af81a3307e3d940e1861515e507e6abe908b1346420c7c483652b12068c46c8f351066070c3fc80d313c107b60bf814b03da13941e8904d204a1cac7bd803d11f5052e8ac81f902960c9c0bf8b850fde0b143e885d483f30c9c0fc817f0fa21fbc045869305ca0c4c3f582d517391756045869305ca0c4c3f58a0488635a942b18f9c84730bc432f41f9829605fc1e89034829705fc3f7808b0472052c3f595fb018607e494c951a854313e403485f909de1f4446e88d72b0e23fc468865325ce124425b8678847308e419385f909de05fc3f7808b02961facafd81f92532053c5c2919f1c5d052e15083270bf21f446068217146609541218251049a2c945498afd025a1f243e887ef184e2fa48dc814b17a50a863f7808b0c4629cc1934239a2b219640bf87ef01160a8411c87eb2bf6030c0fc9299029e35fa11cc2a10baa196419387d102fe10c42fc87d11b0a30345c28d1f154e355c0d18afd0472124c6bf4659894217563f7817f064e1f442fc82a122b2022c50287eb2bf607e494c814f2039030e06980c28863034c51940c38fd657ec0fc80c288431704606842d23960f3e3648c12864f2a740f6817f01162e1427185f9233e3992150c3d102fd07b60bf808b07a241220bfc3cf03da022c86c85d520723b54836817f1ca632bcc19915901b23d248658dab266620fc45c890e82ff0f3c0f687ef011643642ea90391daa0bdc679906d19ee0b54b189577054620e44189159154e0b94443913d2272432c7cf8b79065a454cb5281a32bf610c40068897173a05fc451841283db0f3c2ea81ed054219648ac87d1064e0bc45cf43278fde022c65782ef3066071c19380d90dde17d45e08da908420a94c1d8b728cb30a840f683cf0baa45643958ea5195e03646c08a832e450a860f683cf011641cc8ac808b306649e450541eda2b21c5c0f687d1079e1fbc04582a11bba0b541728b9d0c471facafd9338854324340f68717079e1fbc15082c50c462a9c6ff462383c653f4480884728910a8617b84ef0fa2565c91782d527ba58c43ea883910620a8c150888711fe44f41968c3d0db2512421887610c4619640f2837a921b1c5c0f683cf1c623acc17b93dd106244f49ea8aa71f0507b68ac85d5079e38947529037203e2a9c0f68f748e2f0f3c2ea808b207e3b6c72c915901164f7441890d1154e11c6bd18fa4879f45641e78ee10e2e022c23883cf21e6243427282ef3066563c497963d133f12846e0492f91b2235c45c913d266637046a5890f95be1422486c4e5210658f446b913d26664e746c947178baa410c1e7d159079d0c9e26d8caf05de0c9c1b38c0d173a09541918bf4864f) (ReplayFast.packedGroup 6 0x43bc72f8ee1214613fc5da92310287050c1edc261079f0b6415394ac84ff237413f88d6878b511c10695ef13d10e8616b8ee11a0605a4879437b85ae19040b4437981ce0d9e30b853514410d8e93c8f8886a318c419ec2d716150c9e637961084ff09fc44388ff18550b160a790a283f3185c29a81f885070b6434182f709e6327c14c9153246a4a0ca2483a10dae0a0c310805708320dea157c14913a90a16ad6814284a713dc112c0511499086e423833e83db00f416c8153ae1654aa09fc639054e00ec16b952b226648bc418801304c20bc489c925b077e0f2c9ed8f9e820b0b8c59941038b061502080cabf2185034626995292d51024e269924918de5f42015c13f00561fbc068809302021af48c085ed049a2622080c04d30ae167430a409381a21fbc30d80d101161fbc09f91cb005611b404987d114660954126825104862fd457e8a93164a0e8c0968615042e040a049c09301a2022c3f7813f23960ae43e185a30b3a1ddc082409381a204fc015809302021674be841018fde1854068409381a2090c12a814f01161fbc09f91cb0126038c30a87c30b2e1ddc15b82530b6e4a6427c88c10e461acc82c86e90ab1034604587ef027e472c0158101009a17e417793e1171e0fcc0684101811617e451087ef027e472c049810101d21fbc3e28777142a0fb41f88bcf171e09b45af83b3055e0ad2080c08b0bf20c9c3e78a210fde04fc8e587ef0f8a1ddc6048a1507e60fb41ed8241049e2bcc5e78bdb16362a1c080839d0e820f1209fc5f900561fbc045828503da186c3f78c0b064e04fc3f88153181107b601585f909a61fbc045821b039607b411287eb26fa6104b8c837f0d7e0ffc9058f1a850b17e43f7808b0c2a086a129d0b7094a3692112cbe904aa1bf210dc7ef18160c9c09f87f10efe30220a9c1530dce1914b5441ed8056134c3f7961d22ee11da081c57d0b3a2ff408188e306f104fe3f783cf0de104164f086b704a60fb44ea8125140e04047ac4093812600ac26987ef01160bac1b385f9027e186c082413f812600ac26987ef01160bac1b386190bf228841758b8f0fde0344223833d027e1b0c1ed827c827f1b9c8e886450d8103462fc87ef0de204fc8e691b914a1024e015808b1536134c3f782eb06ce17e451b8615089a0bac3f7813f239a46e4529407f807623da015c7ef029601fc049802b01a241b47f79039086a10847f780b10c32432c5f2983305de3d240d38af303760fccb5286c10c620c32068c7ef029600ac068821b0056024c03f814b0fde022c30c9279044a181426d82ef3066270427281ed086a2f9434986c507e60f6ca9c93e083db1a7c7bd9025209a37c40f68f24844b136c845910705de0d44c24863f1dee144c7df41ed8abe23ba015d15900fe07b4729814b1fde024c81c84350116436483687ef0162186486585c117ca06a4a8087d315e620dc1f783f307d60f64438822518162f3c5ed802b046507b68ac814b01261fbc30c821b0c0a022c03f8285058a07e427283630d72288446c80e9106622e40f681b701ea4ed4a7784691c5639a48a884591e021072234d5012aee0b5482641ed83da11a473481a71be511a6a8092091eb907b630281ed15e638ac7348df322a214241f783f32fd90b16302908b1cee441c01e81a92d0e2bcc0db8524850b052c04987ef0c32086c302808b00fe11a40fc89c309ca163c1628e2b1cd2381421a915106ca06740a78a210b820a1446c8af31c8e43d455683f307de13e449c86cd0d8245e4602458f9c6e467c8124469a116127c88b42ed89e650a20f6c03d127d024e8ac8092820b0bac3e496cb09ae1fbc2d286c302a61bc2049c07f02961fbc04580b10c320414176821b012641b4865846908aa07b47a44469a86e36acb528f9f08d260cc7a44469833a26dc428803681270bb4049845508d20bb422a943703762bcc2c781a7133d163e2508d4a88d3420c79a81ed834e06ec5794093b0660bb4a1b84db01260d444e0899f03da06740d38f0a83db139422e81ed09425afa1a8c4a11b99024eabe908b21063e246fb80930abe270c0f6c58f11b21ae2082c14b0fde1864058807f03da086c082906d2196394c0d482eb044a0d447a44225835254048b389b4820b022c03f814b0fde02c430c81ed043643cc2728363020a127c739410580fe052c3f780b10c3207b410d808b21e613941b182eb020a1f3401e893f144206940d48f5d044a0cf4bb842258fde2f943788a15044a1dec54343639c6e420c9c081a91e6a0d460db8af28437052c03f8ff883db022c0a5807f03da1fbc30c80b1043641b48658e532d4a06a401e83510fde022cb8c82eb171e2bcc1f983eb0d821b0c5e796690c4d0d4604582eb020a06a45f287f511ed086e879821b058a39a470285131bc203542508d24858b00f449f81a91f69086e71b90831f1206a4289893f1d6e00c406a8d9283db1fbc0588e1720223fbc8018fdd1eda00f427288fa80ff456403f81ed02961fbc30c82c501160d4410d87d10bfa188c606421b8bfa022c868903f0aba0d8c72c81a9068e60fca8087a11e9e20dc43896ef10c24f447d281d7028e06dc07a9781043606341eb96ca86c7157404598331e9e069c56f830c86a317f43f7901f20e610d43e885c0858b052c3f7861903da17f403f808b05d604143e890d120e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47fc35b812880c304245d5814300c23ccc15b810905ae28f40a9857d03962adc0e782051c9e01a427c8f33056e085c8b791730e5e0bc420492992b0a08ec3118a61074610dc45889050c1508162688db31a421dc4aa5856f0a665d8a0e7c4d121c239543b8954b0ade14cc509415385ae430c85f8da71c9e28f403484f91e660adc8b9820505e2068c32f8f9a82871104030c12100c104be06c841c8243018c02493a90976122c91891ff0536046428580792af5046688f91a680c304245d280608203184c3e0886a810b070c09240798e426052030c04902120214abd91b500f20184aec811880c3022457b806102021994399871f301a0464af581208233548c8614101851e430a03cc1090092021492484bb236a161416b81f90202057403c8081229253fc148834c82030124a6581f9010a55ec08492490976031c28c91b505ae393c85f855d218619b48ec8291301a0ad41d683b32f223e6c8fd81c3025d02160e7871f0c4a021408c917b020104660428e4f039e189431880490212188457b81012bd645dc08c920b0c26134416b803b2a5620e4418891d22721abc3d0966112dd0466312871f0e66012408c980d024320f4090411980921884768858508f212ec8498e4f007654ac41c8831110e23fc89e94a30b810216024808509a211e4a65810902321dc486441198b2a166408c4085839e18942c28049021207e4042815d301a11e425d83f2810b01240e786290e66465c2c28109010a1464239980d1c9e050c08a83ad081a0ad20a1c62105ae07e4bc88431028615ec7cd84510386133c2808289135204be2ed9617217d021602481092996073c39985530c52161423c8153010a0eb415a828d07b9021607f82d700e2021409283f9025d054e31882d72bda021472787a10076054a0e7d1970b0a012408489850c92503425d84d10eb21d2c04281cf020256ac2e18f23082a093c12888190fd1073e0e78100810b12ec0fc829f131a02141f9c2d702ba01e404094ff069b1bd42c1408582320214727411990d64322042c03b0976031c30a8451102204640d8824d010a3b440298de90b1d04661ff82c10231031e02e80d329fe031a0e7c34d23b248ca0a1ce5b213e434c76e823d1f4d04267f5814307e6191c0e781090a660adc79986c2839f460c0b3868c8213050c5f1864707e6110402680e700d213e415b8f3316aa1b0c0e7816d156e124431293150c9250345b7875916e22d041cf81088d87059c33c8a608c8f07e41f9861712fa188e15b8f3316bd0fce0a18ca507e5107626a961124922b8c63743f3828607e41f9841d1fd5172631c956a883b033477c8519135642fc3118ed087e746240e986170d850fb61068b1a8287050c074872e8287393c1f9814309a246d4b08841d01ca0fb4637441d89a2584429591b50eae4d1cc3196c925260fc20a1c3f303f2050c30b841d144203945da83f10a1646b20a1c3f300c601240fc961108fa12ec31892310916194c0a1848b0a8a0b647f890cd035217dcae7855d289620e44188ed7123a234427786a921be12bc2e443f387e61106a9890c287e707e432383f31c9e0b6429986c91da2424c7f58f4500b61102364c2d90a663fac7a2947d034a20e4418891d227250f47cd856f0d921b6631891b48d93252ca0886812fee431a1f9c64703f20fcc72782d921263fac768805b117e0a1c7cd8d191e890fce727864703f20fcc2f882d900922e9c31884d121863fac364947d107220c448e91390d5e50f43d08ac31f350fce32381f905b201740248ba70c62430c8498feb09d20fcc364cf452c723e6c01d83cf00264a821f9d47d034a20c44a588d1096e1a0c1f9464783f2185c32380e50d871074510464783f242fc727805d212600ec047841d0aba1b0ca958647218d1b0e274855d00762f74a9546bf8aba06a42fb85288b8746c44c68fcc89df13bc46888d30b863104b8e46bd906244f441c88ff110e170235bd19b02411ace3d0966082d7184c0e584510f825d2c12f8819077a05aa346c9d50cf35c7c6d340b18162288221dc6792432248418b843a8cf31a6490c8317128600940328a552dbe496a311c62324f2003402d933d1f2119661718b8e8c4f0124ae44623962650c2310c05d01a602122fec013226517560a096fe8b83339c6758ed10506431a2dbd6fb053e16da223c08f1db6111c9ee45b79da258c486345a385e2075c34c888a8b2f075c445423d834608f22c7c4c109763b4c8ba829905e21bd48684583a17e393c84990c71e8a1574047940110624c6a2acc0770eb60222223c4ef276d10764be8fea87e70ebc86341f9a08607e41f990c083f343040fc889a878b531c340852483f3430422390c103f243c487783c5083914962738bd9245e4f741e785f105e220c4007826105960b4489e80b307c6075c1eb8258883b01241d0c14f1cbe428c03183cf0c7209841d0868d005d0f160a78c5d214507e620e90c103f2111c026852501ce0f141b34525829e428c234c069009a449c77c94752695111e26a93a90589108693c8fba83f343c40fc841d9136430220cc6412e6507e686081f907e743bc1f5c4a51b6d07e60fc90c0864f18e458541f9829e0fac85183f101ca07e4268832723690fc602496da87d7053c1f580af01ca07e485183ed8092018c9b1920b28da4bda1f5c049029e) (ReplayFast.packedGroup 6 0x6cc64886130f8211440808b6902d20d6e258847082d3011c0ae80f529de0d6ca904083a18a05a404180d903f2029c3348367041a19744f44367814e19a4158d23d056204eca6c42b184263354c1882b0810707e405380d902d2020c76e8ff506ce26ec72d436785ae4f0400783cf21c1020e2e089bb01050ac621383248107029c04181bf0561020e05380830563393c1588fea81072d5c053856f0106018c1b3923d29b200749594367808e46343c58c4881070b5c5ab80a706ce14642b783af247a1aecb3787c10796536460c8315003a008c8e0877301050ebe8c6878b2e02084a1b3c64128a2150445b8e1115a239020b4d74f2192036496f8e4f007a0b5cb9e40d980c2036483e816901b25cfa157c9412ad904ae0d3812a82d3431406cc06102d2036483b40f78932242a06cc1f90a1e05a403080f701b20d9c2f982b7055e0a9430b8b5e86cf0ebc0668366875f05bc1d7862f05ae0b8c5ca43afab06236443a88d702de15742f984e30e4a13bc1d7869909ee130c0f08617090e300a1d7cfe3211a609c16b8414855f0adc0b783ae81b305a403080f70b86036415b816f075e0a944f88b67019e18ba06cc0d9055d170e287816901ee2dfc0fc80612b06235c2ae84e30e4a44f42f982b7150a05bc34c955b09ee0ebc152805516ce2d7c4d680b50e6a0bc435086f70b1220145b84589894a423a1d7c5c91b290abe0b789c5144d05a628783af02d212846da4169875e029c28781f901ee01842c482d70c82127c0a790ad200a345477685fb2b020784a96816911ae12dc34082af2219162606c8418875f143c1d785890cd20d9a2c4c50f03f203dcac188d9117247cc16b864128a21abc2c481c705c62b021d7c50f03f201841d785f302de190430b8c0289df26cc0a782e324f208342778e8905ae076c58444ef83c213ba287c0610a1e41a210dc45d04364cca2e0c0a71da1143e28780611e660adc0b7864116cd143e030850f20d116660ae8f448b2b20fc05b450f83f2029c07b83af05c649e4106865d09df0b5c58443af96fe03de1d780f700c207e4277850f0b07053c717450f89c6053c287905e89df0ebc0fc80f7081a138c01e814f06f249421d7c3af1c9d111e10d9282875f42fc1d780f703f2111c84982d9014e3b4402d93c11fd5111e1d781f90aba0b64abb883722ca03dc22e80a7011e20c441d84470b2a1a0441a88bb09de160c16c9577014e20c489e803d1da21f5402d944f05e2075c4458de88b073b0479d94512f461bca277c3af01ee546a223c55d2c324abc46a43af80c241a2144c49f1cd503de1d782892e5a03da1d7c28901ee07e4271849f007a49442f990e68513111c07b81f909c601841448e350be61574ac188d911ae47cc43a82d7075e37643928e3d09ee1a640b78e392aca130c1538a27000e300c35781e301ca0dac12a824d0f4237ec238c3cb07fd0ebe71a958311ae23442ae85f300c6138c27c83af1c7a09242778e0e888f03dc03096f6851307e403080f70233138c8cf85f320ed03de72781f900c2160c08c80a701ee049e5ab841881ef42fc32082d72aee20e448e94110a821464418845d00c61574144804702ba4a3c04480f708e2111a07bc06d25ee0ad41c183ad024e03dc2aa428985ae19043ee411989ba38c4835855d27ba20c489e81191d6613c439297a320e63e0c34c8bbb20de0f3c917800f04c20bc4498950511150466718816f20de04641e78c77298e18e4917826120e61a0451382f12dfe0a245dd80d300fa541453e820e89df194c2a284ee8b2b06ac9ef852326a5160e0308f33056e05bc08c97ef0c8227ba08cc5c920dd01862c1811900c2163e0a790a68b0b12946dd45838242018408c85659b76129487b45538be617ec8034467ac8a48c215fd1ff0491046608c89ab057d0b0e3a38466857f0b0c08c8ca5023226ac15f82c3823201840fc82c3136617ec30b82d70cb114560a790a087e7053c1bcc5f32141000e001800904e10afe08c89ab00c20afc1bc82c39756046215fc4690231093e03484f9009a135406791e7309a4604a6191eb058607d415f8515099d04660308119081a04841274119823201840fc84e307e6093c63c81f900c2046405e955911b256047fb43a5a7ba20e448e82d9054e48bc31c83310d5e0e9433f450f8be6467a20ec2a70c72604a20ac2a70c72003c0008278823307e4030824f02420464206c14f1c850abe27b84c28233138c08c919f029e0b642f990ab21424f742688839123a46d43189411179242a208cc4e3233e17cc63c8c5d00c633f476f8d0127ba20e4418888711fe44f4141856515c601b434c92f721ce046429282a70c7201e40408b6685371494887424f80c2093c14d8d2301d20d9c709920b02ce0abc6f743f3936617ec8cf429b80c2093c0fc84e305360d348cf43dda416351a1a6c5fb1ae10a6e271803124a212943c3425380624942127c061049e36fc25290fa849f01840fc824f04a50a3e5da973b2531094eb618d22849f053c129828f09a236746dc8c77049d0a3e2718251233d094e15b84e308da0a940189251094a17c42f98205178a13440e587c12b723d5414e8ab684a317cc6da424f84a636f2102d7691b69073e031850f0a161d8c01741538c26072c22881012a96576412f414389765842030c061218904a69be83fe8213)) (q (ReplayFast.packedGroup 6 0x20c4047950f0f4220543e692351d82161c74543798072023c871909d1db63e9416c809d08be13b42af80d12d3e20c2123cf051e9e3cec73f8f4d0abe117c223423fa13a0c9476d411b9db24a0c84d40d1a63620c489e8039011e427476d8fa508be016c06841199e9e3cec73f88091e5d0346a508be0805b02049ce80810116046401680d10126031c21d82451ccd0346016840d005a393a063c15d023500b608c80490102022c34f824704520de411f904b0c261ef45b480d10a6614ac2989491271e190ca199285005a28e40638501048a024a11fc08b047e3174049824521f64404c078ee8847f053c11f90aa8987053c85444a1829e42921bcc247010204641bc84a1096310ec04144a181020464045815d0236091c1bc902f029e091a1bcc14f06f2121c21d90a2890f053c045815d0236428a1bcc14f09c6121c21d83790a0623644198499a142538c79e448789c6053c045815d02360af61bc919e848b4d1c26986130f7a4f1447a8245224a6002123c2bd090e0462063c0d30c42091c0634487847e432215ec2bd206910ee26980492c22492432281cf0a790af615e80810232134c024808b218e430c1ff8ed118ba034c8498655145a1056ad58661301a11fa1d7c03b11cd046e269961124926004031852f0c864484247811b06cf0e4c8d442bd82ba0464040808b218e430c1ff8ed118ba034c9649093057a58b208cc1191c660464b968e4f023302041b38119082a0ebc40f9079029e135c06996970c261ef4b30905d1f0a3cc48f5856303ae47821d7c08106ce135c08c808b08750d9e08c841501020854069808b08ea5a5c29d83672afa0ebc50c84f92df200ec30396870f7e195c518436786ce1e2223ad0e507a50d9e069926529860bc405e922f21cd046620a8215082a020408c808b06ce11d2238c4e72f290d9e04081cb06ce1a7c11486130f7a4f14a4a955716d2131494297f32ea9046604081192086408401e90411d4e2a9c2df8f768233105444d841508e2046223aceb520f6603c83f4471882a108e05e87288833127c87c4415a06a105421184188877034cbaa8e0f176a13e4a6191eb10aa1cc4952442381a6054c8644419a0d2105485f90c305aa18ec8ee96971e89105604090351da2022c86383ff85ee48bc86143eda1723b3cc0790bc8783016c16a82a712ad0ec6172927d0d810ebe0a7906120be3224796435b85aa2022192ccc30135094e93c83ec800706a42fd84e323ee5a1c5ea86a300050206129808100960fdc6c142538102012c12942c1829e388a157c38b091508feaa581010e9a11443e081cb0c261344b3081532bb2108a063c05d0c42031c04394ff229613fc4c7838d047e1fb2129c2150242020a10ad2b7204107e616d85fd2b1503e60e1825e81b31da42474083829e40ba040c04b20690186ada957680970184040907d0102036403081f901f20854129808324f23f64ac088d910be0abcae482e30096059c16082d714d10b060a48f30855f3564a1e95791a81094e04180d9042a03e4040806104a616246cc42538c261f04228881509b21dc40e482e300a24df4a9d42158102018471981f900c2036404080f90106085415780e904a613e403491eb05821f8c0a08bb4858307e4030808101f2020c10a82c101b1094e0a784e31366362c2fd825285830b6415780e912d6138cb4d919f08765f542fd8fe3136616cc158c6531c1d0abe07482b1055d085604180f90102036403082152e56420471987c10c26114440a8b690202552c3a6847503960b049be83ff00ee12c41d8825904be14b490280bf2abd0b060a787c1102a2da43a684ff062e1a643ec86f5056e172c14e8f3120ba14b4ba44215810603e404080d900c207e407182c1042a366471f8f8f1d7e589497c42158396184c3e0845104b65d2c40a842b04290b0607184e302a6366471f8ebf25f220c489e943b24790afe44388ff227a0a0a094c2d928f9047e75a907f193e0a6433d907a81f3036407c899701f2020c04080d900c207e4271814f023e04a47ec85fb2b02235c468919f1c5e37ecb728545176904a608f856f029e138ca6d94d92faa04a42fd92511c5e13e415f4129a9b200742b783cb247a06fc03d8fe5192a26cc09487c109f217c4adc84c10f5a02fc18a4129a33e383208fc0d312d225ac9e4972b023e38fc7c7909127ba158c4ae411f8396184c3e084510202469440a84b1025103e608f80f882d717ec7ec40f98106020406c857d00c20b5c0b5807b01ca27f415781710ade06fc977923d0796536450480fb01f2084c1c88405084e0f048dd92bd114e1ed439d894f2c1228c2157c20d112627a20b5c16b103e072c309954b08a204043a6841522f609620b5c81f0ade072c3e084510202536c1ad408380c241a4040c08301025cfa0b4c5fb055d0206041808119c5047e02295c901b1020606c89bb01022d5c03084188103020404180a72ac1020604181f9014e036404097ef02d605a40e5861308a2096cba5825f042a047cc18832482d75fbcb4d816b02d312846df408182d20d9c16b814f075e11443e087650c26205423a8101039611c425883ff05820f1c9be808123f601ac7218f9325fa3cf2040c9e904b202044af4471aa9604043a684510c26072c0ae8259082b47ec3be43af83c6478a0b4c16906cf127c87d4169acbe) (q (ReplayFast.packedGroup 6 0x15e08c814f1c860464080802d0236053c04593cd064a0fd40a785b1042e417417b84e5029e01c401e959719ae3cf416a93dd233e45d441c8831106a20dc1518887227a44e44269165065a454ca24840b00ae225c434890303d218240cf810c823704640168101279a011c0ae814f01160c941fa810f85ee4f748ba8831053e44f4044805322a50436291810c820304048238101023200b4713904b010613d465480630912085408d904918ee4112080c119005a047c08082291cc6163c87f84f500c612249e6811b1dca43f4c0790f68203046408f8101005a043c2068e67040e0ec2087c119023e040401693cd021e3ba401681190202047c087829b06f9081e03184f50912081c08d429b89ea018c24493cd18d6046c14d437d829e4f34761410f821e0f8427a92310ca6085c7ad90fb025220e444388210749043e1be810e855f13d42448d0f055e43aa1bec37d076313d4031829b80920a6a1bec06309ea122491880490236196c91596b88537056c123410f829e043c14d8129107220c444388ff227a053c66b8cd321420a0c203429b9e7e134414d8f410db2327a14dc4fb0449043e16c814f1e7a538c41c8831110e23fc89e8cd719a6058c141815b2152461c1be410d8abe03b49af93030b2204340878439073a228c42b8792823f04641cd8119103e04648e38119029e00b414d83b1023e41721d8c49f0e5203dc1d893cd1dc50ec627a82d92aee20c489e883911fe221c24f8d091a0a0a0c1d890f8880f42a427d83b18fb622d434c91f10ded0a6e08c829b07375cfc83e429b8202046414d8e670736420214dc1010232471c016811905360e6c08fc4f500c618442289751279a32f4918848b023e196c2a787af26210e6e24f8f55138a4f7a14dc14f20ba053c79e864127bd040608c802d05360404825815d0c2211440e182590762020a14dc1010533085408c410182ba046401693cd020258fc1cd814f080e42c48898e711de6600414f8299222a1a6414d4407a1fe070c456815d07c2018c27a92313002122424582910aa2105473393cd1dd20b640e1918f02ba139c20382590be2467a20ac449087a0e5a203c4e703ae09cc7d943e1829e42aa1cdc39b029e057430881c308a20964b1f83b121410e6e0ae86110386114412c839b0762163a1cdc15d0c22070c228825903ae463c9e6839b0763018c27a980109161784a64439b829e390c0a782d907610df60a784e71f2609ce0d1958b000a46ca080c119103e0464016827306fa163c0ae8063008e0404874437d873605741be8063008e04041448e3486fb053c1be439b87c20574031804707360406aa58101232602221f0c14f279a0f841fad7451d610f8616c815d0c22070c228825903ae053c27394ed11fe428429687c1102a1f3491a8325aece4192139c02d023209cc2be815d0c22070c2288259082a163a139c57d005a057430881c308a209640fe804702324f34203840d00c613d41928819102e09cc3dd85e1097a12441fa83e10ca2575c16444078afa00b40ae86110386114412c8407082b018c27a8325102e1784245440785b204640ae802d0c22070c228825903ae053c8c793cd07633e4c0d1958b000a003476184e727d90e6e3949076848f122cad6861e83e718e460d411996fe40d47278119005a59d40f98119005a0e6c86981a3048d0e6e0cb86110f7e11443e38818864b011c0ae95eb024a1d3425e41f3823200b4b3a90c9023200b49e682170c221efc2288819064a0ec40ad95eb1f36022c26980490876105485f808b03e63b6c7608e7f1dae538c32a883117de2f4460f91390736101c98141f38116431cacc81f287630c940168119217e18443df845110325d342238f2f1f06538c17288310d8244e43a59303077e0ec2223c7bf088e5a549b54325805a04643df861108a220549e6815d038609640eb85e10bc609248498ed105aa0c92287d5d52bad111e7a2852320d107ce941980f2131046608c903482b71844b1b81f302b65cd208dc611023601b40ae913b02c623ca1bcc4ed00b605740e1825903ae265400293ec8233046472742af89a2152423c411b8fb6018c308980125ee01b4a6485510889046686490c5005a4f34768802d0a1e046408d806309ea122422390c705320a7cba6829d06f231cc7a3954b020215241574379808e0574b7d411ba79a046c768423f8362096a08dc4470356068cba68f051f4a057464f8299053e60043208f8282334f3408d974d02323b4c30684d111bd046622882d90c224f3411f8197053a0de43e0860d102a13443e6811902ba57cc0eb853109e648d447f94ec8a630b64ba1907286f343441bc9094847f114416c8611013608fc1bc832521a2075c2b488f92a96072caf9966b0bcd111e16c93cd0d7a026a11fc831227a20e447f88870a61046e9e6823f023606ac0d18d611cfd08fe22886110236068cba68fa506f23e4208dc611279a5d3416c809b08a2111c11f811b03ae05746934531a13a332c66782828a5b011c3c2450f805a1f6c308850f08a209cc98894c90f421eec8bd9801218a07b686190690c6e07b2287d0c50a1e13bc849450fa79a3b4207cc15d01f113be3ed861109da1a644b9888e86f30bdc341805b250656bc41f87cd23e63dbc40a4247ae9a3e9a08dc24706f2538c418913d0236111e41c88ff123a) (ReplayFast.packedGroup 6 0x48c415a92a907760eb40428611049a0422042c89103820212061c0c31d82125476b40c38232603c0f4402d8c82040c89a402b805a1fbc080808b0186018c0a58ca9029a0124269812f18ba024cbe892490c8a0a649a392e30a560a0c140802a8507190c3228ca9194e1ce43d8828309ea0ea214cc299029b052c810814b256e40d40a5c0c302020b14b31802d0fde052c0618101058a05349a3808b0126317409787c905050b160a58299818604042699249011610ec063c15d018e600427a84668507134c3f788f50d69052e0618101005a052c27a8a5b02024e740168299018604040a5808b058a471c27293cd0506227476f42838506313c83b428389ea00f417b84e505aa2f5c14193dc858b4f347738e65189e43aa14cc101273a0a64016810102964f3472783ff1da10a6654e8100805700ac82140c38186020c81a80c38202030c14c93cd005a00ac9e682c485330a6406182c1829e3b0a14cc101011600b4061939d22b2053c14c82c1301e390a160c14f215a313c7244299829e0c5472640c382020a641608049005a1fbc971832501163b4406993cd01861f2437e42c1864a040401682990fde0d6c160939d1bb90b063f7835b09a60b021adc0d3279a11d2160c2c11dad0c960808299273a393c1ff8324868352c4941432589a6022c72c90df05830b54153922f05e21a4c1a04299820200b40a5967502024e74160814f005a04040a593cd01160c946ed8ec51d9a17fc14c43258582053c01681010116139c192835b1c8a37ac7268e2f12da58f446c88d724e644f4b9c94490a7237f21adc14f189e4282192c14f008e0574721814f021e0c5662790ae85830404016814b01164f341608ed1218e393c9ee8831227a4a0c84942c1a73a0402122c69305ca4f920f4c67320e50466837909906b6437a080c119208e04041228c7903d10a0627a848914fd07a60168119020209140f4812f1cc631747728bd90bfe43a2122c1e90232163a0f4c119218905368be82a3300104660808ba5020207a426893a9029a046404141e98232389c0a68119005a1fbc2a6810103d2317416d803b1d2a3aa43d2803b05b652d492794f083d3053408c82c1029a046401687ef0a9a0b6c01d8e95005a1fbc2a6814f1d46034c9e683d2829b40d408cc101029a31e40f4840d023105360f48119005a04040a68c5d05ae397414084e71bbd053616b81e9023200b40808049029e39146298c55122e05349108e4c83d30464016810103d213449d484d126e24f7441c891d029e0b64a08951f0d52467c3408a29148242a20f4c03b1916053c10b90a10076322c9d484bb2462194c9ee88391042221c1d290e6829b053c14084e71bb504667278119005a04040a6804909a211e48da87570c6200e407f87ef19d233b40e581e918ba034c02e93cd0c424884849966b010e430486380c32c8a1f446108483180107a66768ce90a563b44a958c9f107220c4863891d227a44e494892ad2a3e091208cc119217d053608c8101217e482c7a24119823200b416b81011c9e07b498d8519107255ec48e863126a904662cc8f4502020124016857d0f4a1fbc10b81c303d20464240814d1c9d0a8e02494ca829b11b40388f9b094e068c464814d1495046601682d70afa070c3f787a5020201240f48e4f009218843d28ed121263e6c276803b034609cc2af8afb1582075c47b85f11fd104065bf8101042a04641cd8100850720e4918888711fe194c19687fb0db5046608c82831c650a6e17b85b8853313948cf4283820204640168283168a124c44d4283820204640168217040e0a0c27a93dd107241ec4438821052348c432983a48507139c44f919e840f053c8b5411982025cb4016810105b200f49c98207093e1ca487781cb0c1e0462103c03d191507b60d587a52636042c41b84b72ebd040681a8b7f218a04048348c7b1da10406727802d05b207b43d087a5040e0a448358cb3196e3cbca3e88391062221c47f913d050641cc89e81cb015e1fbc34c81011f060a748ae860f2ad2587457c410183965d3408084f120d90a463d290bf03960b64abb8831227244f441c891d015e19041dc951f00c21a043078245820225ba103d06905b205740e181f1aaee20d445d883910f2011ca28851908dd04062b78101247907a60e1918f01ea4cd4872861526ce1f2c60541198c820182080c1d7079602dc178831480af2bec1268c0a805b2dfc08c802d279a04040458057209607a473384d3029e1a7c11483ed00c613d4924848928ae1c449d841e99cce022c1f093cd1dd213d482585b12462194c880908105ee139cacb8d1105aa4f74b18883910620a8c44388ff227a0cb436d86d72892454c205868b1221015e08c802d0202022c0f881e900ae020a0f8c057053107a626981e92491015e08c81010116015c016814f09a6012423d81e9023e390a0f4c4f5012648c4122964508760574c00411f829e4f34854810d9d86603c85240578232471c02b810101160464016810d09ea4f3491881f102360bdc08f980f20f5047e308849f1eaa296c29d90e70356148c5768bb71432092caeb885506fe1f7c38f877d102d046e20c907e821b015c016806309ea122c2a8848902021a7c1149231008e05740448291088a153c0458611279a56b489094c90e3e1f7c2f0917f2bae096440c83e72579)))) (q (q (ReplayFast.packedGroup 6 0x484b5c86110a9e12fcb4e87af11e601ac44883bb1059017e068802d00be3174849405f81a200ac084802d00be40b40778085027b07a438340ef89a24d1c3b8408581a2017c816802d09ee48c432d802b0dbe022c81e903b1d4a042409096b905b6184428e815b2d3a531c7ba903703ae12bc139405f8056042402f87070f7e00b426980d1010a59d464087710c2605cc9a38f45213a334476090971f360a741b982f727290216015805f0e0e00b406881e9213a4264c078ec080bf00ac084802d03e203bc09f81e5005604243ed851d0c22022c068802d054e017c7608ed91da63a2c9d486392d3a075c0fc405f83ca1a6427d802b02121f6c28e861101160344228802d009202a491782f113b2543402f81fd010a425403192f70cb620b42a787af02fd02160eb93dd106244e4015922f05e2022c0168ba5010a02a40f384ad095e531c84d8fa315c601ac9af925d046e53bc7a6405f8fb61844024893b2d3a17a42b893a9027a017c23541e7a7ba20c489e827301663e8c00783ce83cb13ec01581090fb6184404580d108a200b402480a9213233ec03192f7275248c42a784bf0cb623cc3d7817f105903be04580d10056042401685b10242426476081f12136531c340803b212a48bc1e782f1001e09844c082d107963e42068c02d174a393c81a802b01de1c1c01680d100ba034c02482e519f2452a068c0d12069056e268860c81a3079c01580ef0e0e0344b3a90c081a300ac08480ef0e0e1efc01684d302b603447698e8b03463b5c76d865509020a9c01d82d5075e1a4c17288390d8e21e431895ab04f22cc4130824481a300ac077870702b60424016848103ca0d0416a90d11e9e1a4c06841e58f7e134c240845100923e6c85f81a30abe0de434982e50c22081c587415b83ce00ac084802d02b6079481c41e7a06a079c0158109005a02a4077870709a61efc113954b0ee23e6c2998f45053a03b44968c690611089e015810901de1c1c3df81e708a200b41138ed321a20f0486642278b6210c426984810a02012434982e527621b1cad58207044e3b5c7458e7f1db6195415382d50b362cc41df97bc844f00ec02d898106823e92103c15d038610041e6857b1f5e143409140ef8056042401680ef03e313445e441e7a06a0796016802b021207940d8845101de1c1c3df82e5165d0796268882881df4f240158109044e07c427485b101160b5411e8431040e079476c8ed318c6319cba98e8b1cfe18e41d7859b25fa252c41c883b08221e341e18685123a03bc45186af0f4e22a20f2c5b1086200ec16a84e9011e117c02d93dd107220c441d891d110e21e489e889906be4e7ca279141054e3e747d18c851e0a079c0f282f3066203bc31c86850d0e1abc00387a7228908f676893dd106244f4a2785a3228107c6015810903e2089e09f808b218a13bc768413f8116435c86a813f219507c60f882d5217e3b4411e8f9a840f3b5c8668fa103c609ca0f8c02d038600ac0ae804901524cd407a928f29de4d9c1e4852f225a07c4133822683e333b489682932b61021e269805d01a601243108087249211e48a4864527a60a2a0f4c43b018f134c06392488287018c918975d0712050a0e0c4f5147d05fe151881282e714ccb974115820604a2061c1e301da53f43dc93fa805b00b410a802d206901862718470805b0184061805d022a00b20a6d4e52759030e01680610186018c08ac02b022a0422061c0f70185018603081728187018401692df0056030c6598cb71c623acc83982d5029a135c75982f709e6042483786130f7a0a9cb30895728f23e0c02d95472cc6416a0a6d07d02064f72061c061005a00ac084870701864b7c0a6915e8187030c0a6c063022b135c3de861303960d8417287712a96114438d95570ad6100c29f9549022a011c0174061805600b4030814d0212184c103954b08a21f0427b806325ee48c444895d9232605fc1c5414da0d20186015802d25be022c03081092a961464b9f86412e5a040616c854080c300ac01692df0116042430981cb218a022c042864100c2393a042c2d705aa395a016cb7f010a00b40698101029a38d40a7905f29860bc49179084829b040401680d3029a530c1788e33245e41ea0a6c101010a160c042802d02024f340a780bd20c10406080802d805a38cc0168eb5010a00b40a6907b301e046a0a6c02d1d6a00b40458085029a41f416c82172faa026441c88871042081c83d84f705210536016808b010a057483e83c520f500b60428729005a5cb4042414b85b2040c04c402d80560424042814f029600b4045853b08461e2424f90a509ea48c47718419093e3d549ef863105aa148c0a790a509ea0bdc17287bf2d1a143c5bb414b82960214144814b038602140ae814d011647240ae8047093e043c886414d9cda07c4874414b810a5cb4042814d02ba022c023814a82e71c1c015414d810a00b6ab084e7007a5cfc16c802c829710640879560825f4d9c0b98122805b00b4928408596fe021208cc06313ad0426386808b0e1502160429068820720e415f8830810b0214080c0d3279a029c045975529862ed470791eb06224eba042ce4f010a0b54080840f0a8218ec861410182ba011c2db80c2810b022cbaa82d5010a103cba08540810b018c93d815d008e13dc031802b01161c3403692f70112) (q (ReplayFast.packedGroup 6 0xe2c1cd855d1b9631dc6e4439b807623dc47481ab18ee353a1c5c3cb0d26216466282cf098a1cc401293f886770cec1b943858be636da1bfc1a322450dce1af83731b710df604784e50be6560c4bf88d700125e8ca8c8d6686e7139401d8c7712fe17cc6e5435f89ca134c349876f1b9e0d6e01d897e86773114264414d8f961a740a6431383b225ea186cd792702353a0b9c08f09ca4644004968682af1b44aa84141823e05cc0ab854702810c2e8f584f900d20dca0a0c11f028205ca145d1db05150506148815702824bc4bb781d706bd0b4627c80692d924b4c94c830b061905060a0829102ae4bc4272958d05a21a0c3158f6d1c2600c40d189c71062110cbb742d18522055c0a082df25e213e4b6484e502da3ff469e8e6282db134c348880b0a5e46aa0a0c29102ae4bc4272857d0a6a05040b682d12ede55b405f88d911ae20cc468828f06250b4631591eb03ae0cec7fc416d8c5615f429a956d11b220ccbb7816d1eda5a8c70941418522055c978814105a25dbc0eb8e631eae0d6c7fe42d1a5e215f426982011bca075418a92d305a10c4e72f949d29c63c720a0c37d2ede0b745da804f0282083c2aa83130a163c4a1bec16d2edd0de627c806909a60de4bb7831d863a5e1c107437985d65b240db816d231a4b4ca1a94a686e70c743f1416d836e07fc92c816d17690ceeac188dd11ae23fc468833b0a8a0a2a1afc4a51eaa39847fd835b8c020c960a491bc862b13e403486cb0a6a185c4ee80bf15960c74107838d08562bd4369831515e10c761c9814109220c5633196b11f0d0c36269982f27620c24374861d0922153c1d48ad68613134c34885e7276217ac2a793bf0fce0ea43db86c085a315f429a861715e5062e199818b22990b16269869110161a3c990416d809e05b4297855482af055c162933b161a3a6c27295bf11b249cc3008e8d28265bca162c15726762c345a3933b291e129458a42bf84ce0b2a14cc52f0a2d055eb61815709ca12940188d651ff5055e0ab82992d850af60d88b2e85331a0c14c94c71dc50a6634194c7089a085c018808f0d06139416d9455182a3a54916948310621e9c3d1857f0c6a22646828d0908c20b7414c4157ad86089c16f84a509ca43dc26982bd11b2235c419913d2d464c04a7192f3032e0bc41759787274e09f473e8029003e099413383cd1e1a323c0ab42bd86ca2b8487d429990da26c2148c14f1a9105ce0b9828885030c1414c417382e60a4415e82bf00d2587cb61830f00620b14a4e81a90532081c2528280858b0c3c94c82c505a23db47fc80310346081c25289bd20310b461018ff8858b0c3c14c94b4857f047c0b982bf2842103215fc173052226cc15e8003136600c40d48207029e428c4de90aa857b022c2b242998be6138c41888d1051d0a4e045858e8523126c97884c28517138c2f9965682e7047c113817305110966a1a968c82e705cc0f2c4a5011643da0b9c17303ca129412c4283a8063e4a12cc03100aa139c12c94b5106244f497980b305e2075c14190ef1302500c7d6425985b600c451a415782ae09620b9c1732d850a0e3808bfe84b34c8409142078bfe1e9450841e582e609640f2820705060a2625290f88507180427382830116398a141c031179509660b982592d86523c01884e71ac90a0687789bd21f509660b98ddf1d36043c7714173a67605cc11397e7291d08f677a89bd1df5089e2528ee2840f079c7ff41f18116429a0f4cecd01163b2a0f3c08b1ff90796773817f81163b920b9ccdd1821058e88d848c827f49e48f28eb4827b1574c0e412185c209f208fd59f1b1d043ea5a883311b220e448e86392a3e56fa077c2f11cf90346045907e818f136c172869315aa1b1c3df81088163269c17286931cfa0f2c167802904ca099c18e965b07220dfc21385272e8e12fc3e297b90d8d010607680410abe0674186850910ba08848d040a98c8205bc0548aa5013e279a054c16f0c822c1a043c1090c3202c2042c05d040621247be405f8d5e1aac31884b724ee11f2015c02d005602a40848451018e017c26881cb0f821dc4087808480bf031c043805f005a2e94206843b010b00ac0168ba500be021c08480850819031e0e1815d00560424228802d018e184412c80d100c613d4c00848b0546178440987bf010b021438340c7805a0344090808b018d034602f802d174a1034043c05f00560424016808701a203bc04140d1805600b408f808701a21c1c258805e823f00b401580d10e0e031c09e80878056042406887070f7e00b426984510152021c0e587710c2605cc087c2e506c23ea420183851e35021e01580d10e0e00b40f4805f01a2047c087805f00560344383802d119e021c8cf814f21523b0c1f9980f2165043e02f814f005a0344024815d027e4f34761810f215104fe016802b01a21c1c02f814f119e0af424340d1805a00ac084808b03e20214068813d8106017a042c06309ee122404240d1a792017c0a7808b05aa00ac084802d174a034428e90a1027a251404d883122723cf47c98163230e4d7a09ec15d0d32053c853814f1d86149485240d1829e2e9402484e1214e03441f9919e81a3053c1d090b280bf00ac084802d174a034402f8e4101de04f402f802d174a0344720802b02123164045808589ee48c432d86df00c64bdc22880490152) (ReplayFast.packedGroup 6 0xe0bb8003011a26746da4177811a000c6da8213050e348c057808b02ee56cc2de84d11b720f74a6781a5298e12bc3408a4106b50a1e6988db51a460a1c27b808b09a21a6452694f71b7215bc2c2837f07d5084e16f8003011a36d4109829106be34c2148cdbb05220c141be8c771b790c1668d830506be34a2182cd2b0d3e4bc4182421385be02340018db506220c54691920b09ce36ecb318d4704260d6e01c834d2d0d084e0cb8212862b348c9058d4706b636dc01c84e71b760b840a08dbf0bf23744b43431185be02340018db524160c546918dbd074213d41d684d10ad24a9434f83a50be20c421d6cc771a990e861d083a5069b0d346db43a5807232321d0cd4b1a7e17ec655431585be482c6918dbd09a21a0c18a83a11b6e357c2b181e323c2351a188d24b0a920c421d0c03b05b63a5491685f10d650dfea5a88312272351c9dc8d5e86fb374c69b862b1aed0a469788d30850f03fc1ee425184a237020f2c08b21d1023604680032dee01344cd9768837b3be426a81bd2da602eca39949926ea008c5d4408d811a5bda09dc605137a4202046c13b011a000cb61849b03ca5da4268837f094a3fec7d6968921dd07964e49768811b567c001813b2d860a44113808d2ed2129402a84e724163fec7aa82872412069487788332bee23640eb8353116a43ea046c08d03c905b6268837c811b5da41bc84a51dc652d4418913d05b613dc27392fb03ae482c8778f5527b23eb42b781b32b2602340b6975a873713441bfc56f14350df60e592ad2c810de62689280841f13e4034976f2f8e0804bc386512f6e083a1bac7bd0e06193218ec1cb089a183c229413b8276567a186d66320b9062e226830c82770a4409d800305be062c18e835f0ac90dce2728bb086bf5b2427c8a3905c21c52192c4d105d61f240e58a80863b062c16f831d06be5dbc97881d706e60dd4252920b222e3d9c2fd832486eb129480b43738c564bc4a47435f89f215a426896c92ede15249528bb5066f15a4268854f0ba65ad218ed2f11cca18ac709418b866e0c740c584a522150c761af90e88317134c27c80692ede4bc40c5831c86bf13e4034976f2f8e453432896d0866f43ac31592f11fed0ac641c88ff05624fd209dc291000604ec19b976906b7598c2b24337ad860b7cbb48315051213d434184a5241644fc7aa8ffb05b606944a586310a92242218ac56909ea183c92584d10d3e152495283118b4a5034484413b8006089cb61976902761294877413b86220154c13920b1e322e2416e8f6d066e48f4a6c830302750c4622684a52416342c7aa8b8905ba1b747d6430d85ba1b7206cc76b01b1084e3e482eb1a2e186c10942f5a6fa1bbc3df840085a317c43de8703130e4e3c5b494912581084e26985ab098a44fc7d4413b8276084a0a0c703197d000e00181411b050b163419839245a1d0c3d18ac685430a8435c423589f201a4a61929926fe07d411d8234853338b41508e2a852f1c1c04087ef010d0a06269869305ca4534c179457178d087e10f84d309f201a434982e5229a33e4c1a8663092214442aa857b07061c743d9879f06ea1b14abf83fc846b013c8ff874f0aa9087e02796da831f4534c1a857b10aa1e7c4c84173a3d6530c27c8069229a0c44c1a8731288505b68ff85550aee063a0abc6011f9105061fb80038282000c03f411fa27a055a03fc14f1b39000e0a0811f046a151c08f8141046a000c0458dbb1a4616f46b8810f1b71000e08f8141046a0b7c9788281000601fc6de833b0afa3794182835b0abe05b203fc07f25e215f417582d103ae0bd46958d690f36354203fd2f12d7e01fc0b98d2b1ad235ec6a8940f1b9905ceb5f857d1bca0c1410f816d82e636ea03fd2f109a636f46b8857d0c2e087c6f281d5062a357c79b8db680070b7c11a92f109f25b242be816d1a5635a46bd8d550abe1804001807f1baa043c6e9407f853215f416282eb07525a343d0807e800735ec11a857d05be0de46e680031ba905b697884f92d920a5c19d816d061a0c121adcf6d0c56359a184c69123550a5e978857d06f20c142be8d552d7e087c0b98dcb052e359a182cd290c56347217ac33b061a348a14bc2f51af10a0608f8141046a52cc11a8dbd25e2139410f830505ba0804ad28281032e18ac8918d1c8503372c6948d7900760a04a4d4235852e08d41848d231b7a34c46dd835b137a00ec16d8c151b7d0d6e6dd8db728ba560a184c08b1b7908d611a8297a6762c346b88d310a26357a0abc1e102ae04f211ac2df1a4608d414b830906760c32184c33b0aea1394184433b8c0235c2184c03b1aca562439b4297846a0a5c6dd8c771b710a5eba686cb09ea134c1758297061a17c42ff8d471abe31146df855f23c21dbc38181d7099a5754184430d89ca0d6a14bc4d305320a5c2ff8c451b7e1dbc9128645277d0a5e27a84e502da0dfc618423586e60cec10f80e109ca1b2c14b8235061a35d49c08d4a861b1394ac4830d000634fa11ac3cb05ba087c27286cb0afa134c3498e7d0ede0b3cafd86190ca225945128a1f0d9a562411a8d4a852f0f2c16e804f036e03d4bb894db2c1e0a5c18184c5099a1aec109967b223a0b3a0a6c1b1089a0b741e582bd07f61d540a6433b870a0cec2728db70aba0e6c1af958906fa34b21cdc385089a1b2c16e82bd0f42))) (q (ReplayFast.packedGroup 6 0x449c77c86250eae28fc39c4003adee02f40a78d9d00a2138c05e8db70006134402884df0ce20282001c05109ce028405e800304a2089cb9482588007014427180bd1b6e000c02884e7017a34c4b9480a0800701440508ce3000607d404a80bd063e03a404392c50629021e0fa809519c6000c18f80e900a2139c05080bd010e4b14699408783ea02546718003063e03a402884e7017a021c05d81291a6220c4034977f23d644e45818d5e8177014427380bd1a6207d404a8ce300060c7c0748051095e12b404382d9017a01a4c12977f05e23554ace809b0a5220e428c891d0d52545c33d888280a3053c05e8d9d0142338c001831f010e1a7c27b833b02e6014426880bb0512089404040bb817601460b9833b03ea02f41288051076236d2028c0bd1b6a338c001808703ea0b6404d88312272028427b913f00da014419d8259017a09440b985f1012a0c7c07186cb0bfe310c6df87db0a3a357c13981d70bd25a742a8844504b609740c78d470e7a4c0c40986f907f227fa0c7c04f022e11e20b9c33b014213dc11c89a5044d02ee1bc80a080a3053c05e8d9d014207d404a8051067602ec0508069017a48fc12840bb8be20284b64806909fe07d404a8ce300060c7c074807b0472089ca6191eb0ad24ab4a7b84d1031e1a5419b85e4814302f405080bb09ca05ca05dc14f017a36740fa8ce300060c7c050834d010e1a7c10f83a305621344050834d0be2338c00181f5010e0b6405e84f50ad202ec9258197013660e4188863108ee30b42a443a3810e02f4128825909ea52d4188cce300060bdc0438831106644f439294490ab60c4205dc56909a21a0c16c80bb0b4e1e84299950f245a24540008039227a454c69640a1829e02f46ce834d043e338c001831f010e1a7c05082b18512081638380808143338c00181f509f20e8c04a831f010e07ecc1282f105620814094829d106615d4050420583ea0ec40cb96c909f217c405e8205242a15a4b1f94cd0a9e30bc34d43b1817a068c0d5951c874717c40a780bd0472367427e807b03ea02546718003063e03a405e96c9298647ac5da835f05e217742a782b1032e3554268943f29990ac66718003010e0b64158809a869b02f4b87833b99c6000c8cf81f583ea053c05e8d9c851302f42fc8db6849f2eac58241f583ea02f41278d2284b302f4698424f9756096211cc0bd069907d605e81f51a45089e05e833a843f02f46de41f5810e1a7c23440bd894a338c83d84a50942129405e410589ca399205ec08719c6000c11c92f9106a20bc418913d1072221c16c8105063e02f40718227043e3b8a05ec069017a093c5da84f9044e04146718003063e0a948ba82f1253260949bf958503ea13442aa8731125502f66718003054a093c8ba82f1020a338c001831f304a02f4bb4424f820a5b0a11cc1051cc1089e0828ce300060c7c07480870d3e0adc15282390e0e13dc34c92c5044e1344a668a410ade0a22113c10519c6000c18f80e9010e1a7c11c8707258a0b5c1139769291e041427391f71cc104162528105094108961128108820b12941278bab19c6000c18f8b05094a0414127cce320f504160438ce300060b5c34f82a5063e0adc12784d500d2041427b86cb0d320c5c52692c3305a0b8c166873102ce17b45998b2707be0f641f3849114ae1c3436f8b2916562cd41d187ef166e10243a394c112aa256c44688b306de052421b43af85ae44c2185ce0f048e45e459c4105810e1a7c6718003054a0c7c15b870705ae041212ccce300060c7c582421f854a5714216803509ce015497d8c651d29021e0a7821f010e367210fc14f010e3522063c6e9099d021e04380c71b75021e04380c7043e338c001831f0762569a10fc0c7010e022c67180031a62348c6dc980f1b7905ce2738d38810f031c6dd808704525bdc045804d19c6000c18f83af2db5021e06382291b76569c27c96c9229a0c2c04595a709f24534b648ce300060c7c1dc82e5043e03a404381730f7e09621dcc08b2b4e13e4b648ce300060c7c140418f8dda1baa05ec4a52d8602f4877416b82d641e2063c565031e031c6718003063e5bdc1d8c04d0cd5031e063818e875f13e4b64808b0501031e67180c7000508e618f82a5056e27c2028cce300060c7c028418f8aca063c671800304725b0a144c20d2bde278a11cc08b27ba20c489e93330511063e11496f7031e377c34996c909f24ec418584f92d92338c001808b09a61a4c18f8238831f089c34996c909f24ec40c7830b8ada15aca19836084730b94140821f01d2021c18587bf1ed21b1a10fc08b0a0a087a0c7c3af0d2613e49d8808b19c6000c18f95ad1c1e2ed42888c9b0472063a1d7cce300060c7c3199824875b0b8c55e43a589b22932063c31f05de022c0638cf926f6383a19dc33b1b690e86172836119f24dea1c2d39704590dfe3008ffe86fb022c854435f840647aa1adc1cb05d61f24b66924500ee33021acc2eb05ea1efc381835924490c56273831484a30e14128431589c634d2188c1d701410c1608f97e4852313942719056850f1904357407f811601fa107c08b1cc9000e001820f1b05084e150808080a313440348699062e486450d92c301d201440848712841f000c1fb408d83965902001c003011a363a03fd2f12cc6083a001c08d000601fa0bbd6751089) (q (ReplayFast.packedGroup 6 0x24c0c7810500a201240728061202260f446d4061800602ec0ab8093031e04140728049307a02ec0ab800309a649243228643031e01ec03180d900925f440498105039e1ce402885350a32236c07280610006140c46c88dd24e6221c2c698330f66157c05e4157831e041402880870006403c70d8fd12036154cc1587072ada012c14d8e9e817701440018049017604a6b6d80032fa21464049818f020a0144072812900c2000c30080490a06236493996f3307a236c40e8fbe8253000c26992490c8a190c0c7807b00c6036402497d10126041407281cf0e72014403085190c02140c46c88dd24e6221cb7993e105ce065c46d85930f4202f422a8faa817b0b9c2ac881d1f763a3c7bd82a705ee0f34ade832e8177063c0438003017639ecc158efd0a2649e47e140bb80a204140c78087000602ecc158707042639d205dc051031e021c1b98601020a140c46c9273052e000c05d80e505e23be4383851901025bcc2dc92791f7902ee028818f010e0dcc300810500060a5c28180e511b23be438392730a320204b7987ef0c322ef405d84c5017a065c0d385ed025225c41068e93163504a674182f71e5102f646d8af303763ef205dcef9224e018c918848b2c8a02f2028c18f010e04a48748129031e021c7fe8129031e021c87e80bb00a204a6001806309ea122c2a7818f00f603640fa4051831e000c03d8051010e398a082c00302ae063c03d81210006055c082412189a64924322864301265f4403180d90e22012417081cf02521ce4bae919b24660ce41a581210f2a19320abc18f0006018c27a848b0a9e01ec06c81f5031e021c87e81570006018c27a848b0a9e063c043807b01b207d4874415782ae000c03184f50916153c0c7808700f603640fa8ffc82af02ec0ab41f589a60c2421d4157831e021c001806309ea122c2a7815700f603640fa83a91cc504ce1c0813283eb000c0ab924909a6398a0c7c00300c60364024802b06ae037c987927b26160e3c1c6814326f64484c06957a82af036c8938c6f1df1021e043869f020a000a094c65106024dea082c06300924ea425d9231050a122a043c08721d6021c7ff810505b60414050d5cf106623643008503095a12bc0504105810e000c03d80511cc9021e04381050d06531c8734105810e000c03d80511cb9021e04381050d06531c7fd4105810e02ee2728c70810f021c16984e50d06000c27a92310ca601ec02881732ada237447f86d705e2041403184f5091648c4312811d0176584208ec4730382201a082c6530d061394ab688dd11fe1b5c1788003249202ee26086510595021e2728683000613d4918865300f601440b9956d11ba23fc36a86d7082e0bc446c91f3017616c40438917161624f431895f92492256c26088b3020a387c1bb844f05ba13ac4d88aad1ed904162728683000613d4918865300f601440b9956d11ba23fc36b88d923e62c2c318957b0a3249cc05d96f3000649242608683020a045e17884ea820b44c470340bb8006018c27a848b0aa201ec02880bb010e1a7c06c804901ca055c9b1930b2f16481cab681610e0e483c924957b11ae25ac25f81172e1a1e2c4f088a51bf102ee043869f00060354c1580bb05221c1c37f850301020a6400180d50dfe324a05dc00301aa021cb8b800301aa60ac04380bb020a3f2c71497152ca1041634180031c1e194c06a982b00c6055cab688d911ba20cc47f86d705e258cc59c81d7296a382c4918df88177000c06a982b010e38b48298fd305b6000c06a982b23ee38b2043c69f063e021c05d811d063e0414043869f224e1c1c31880810e920cf2082c0bb010e0c7c34f8105023b039414b4105810e02ec030831f0d3e449c77c86310a321c1c04087ef0e9218640828ef1220e40240f08252820b47bc3d2963d05a623642f69273302102ee043831f0d3e000c03184f930561c1c04080bb09ca138cbdf96bd20220b6423240bb810e1a7c18f870701021d248cf80870d3e0c7c3838081000660ac05d8e6f1c2a0a8473440bb85ae0c7c34f80bb122e081205ed19b246502ee18f800330565f0c28188d711a21a7c70e8e77051e0bc44fb8204810f0b5c0018049063e01ec028869f017a039404384e500c6041415784e506fe02ea082c00300f6014418f869f017a03940828086817b000c02484f500f6018c2458551246203649b1930b2f16481c0b082a30e0e55ec51380ff225628bc089811d080a1cfc1338a0726420e7c3c083cd06de208c504408785ae000c27a807b00a2018c05e8173010e3fdc001806309ea012403d8051017a05cc04392310ca616c41578129034a579c0428f5282531a0c302809b307220e448e88ff127a1b5436b8743082e1e0caa795f8810f000c8fb8087031e02142ba820316723c6417887ab0251063e3418c9d1932023c7b695e72662157c4189519260a4c1c004846308c20b120b9c6e31cb902f68cf800300f6014472e800309ea140c46e88ff11b2217c8f992310ca616c403180bd1c3a1a0c48b893d0daa1b5c3d184170fae0bc44aa9633167222840eb8f6d08262ab42af8015030102f600184f50a06237447f88d924e6018c91886531cca1a0c58586d70c620bc4abd8b390a325bcc70040bb89ca12bc2568fff0143000c02495cf0352606a043d1f71ffd014603184f50916153c91880d909aa) (ReplayFast.packedGroup 6 0x53c02495c9214104ce0a7800b205d04a6004814f0d3253dc850410d815e000c005802b13660416004800309ee48c432d800b0056022c0248ae3130a1354072407781be1134c0581c302ba07f408293908017000c06a80770012022c772800b09ce04a46388009021a01dc0f3410d80060d5c0048049021a018c06c8087261d04a6004808b0006043463c807703ca0022086c14f001201dc0f840bd8e02054a03bc00b012a000c1ab80d50012022c02482dd2806574c0439843004a0efc03b80bd25ee31e406c8545261e00ec4948097106223440868e911dda3a747b882070479043604a89290076025c4189139227a0b6c27b84e7021a3054094923b28963f044de8fba82533db480c9267026504367db900503b205e205ec0770006035405e814f1d9102f603b80092ba6099ca01800b09ce053c05e89b31f2e043416d81d904e50436004808b0006012409c90ac817b053c03b8009010e000c1ab804919c24c3a03bc0092ba60094043800b00060d5c06a8049017a01dc0a280d9261e043c74d4077817a0024ae98025010e002c0018357009201dc06c930f00760b6c0878c1502523a5203bc00b017a01dc08789b280ef002c0a784e70afa002416e9843060e000c1ab80df089a01dc1a783550e02150c8d790e50c2a562407c878f1e8502f6004800301aa022c05e810d028102f600495d3004a021c005800306ae022c024814518f20364987803b05b63a547fb80bd248d051600580092ba6098416e862d0c720b6c8998675070e19f45c9870122ee2e620a0c0092ba6099c001808b0092145409cc4d1130904ce4de900c825302f4800410d98f23b7a05ec0030012022c63c89bd0a6902860a7800905b61a64a7b80bd0c9d01461de98008017002c00494030006509405080d500a1028600180df06ae0024050806300da4d8c06c80872275041601181ea8143000ca12840c80ef0c1c34c84fb2a1a01da005c003284a002c72e408785ba0f1cc21407789f6113406f869905ba0c1cae99843069e00a4012862d04ca0f1c90186fb227607dc0a285d104b901467098ddf0a263802005c0090116000c63c84d10006053c03b40098012002c02884c280130024001805118f2130a028c14f0012482c04380510016002400180492fd200ac4d984e504d6390c78a80a114de00ecb4380bd8bf6428a050c10d205d021e0288087001214cc005869f045213443e482eb03a216b466c8fa8810f0144004800b09ca0d8404389b30c8a1a7c11482e102821ddc34f822905c200240a0800301be035400587c92cea072c0bb844d0dde17146724087810e000ca1b826b042e390c78a9122810f1a7c11482d12f41002e34f822900060024268804900c6482c9a396112492024c04380d9292214ac32195430f6202ec01580e50142002cc0096452eba0d9c0a140bba492190c049961101be002cc00834b06861b12005c049001602ecb0581390702198c0a140bbaeba04cc9bd405180120144313800280a30144004800309a2492431890a71992390a050c4d109ea1e4412384cf0f3a06f2043c4f906165b6a03bd4231c8501460018c790011002ead6946f0ec500260a780512142053c004800a80c30b640504009829e139402880030012035401589b318e20024001804900c22dac0288e4280c30144001800901aa00ac5d68b111c46392c72482d7064d002602885150012021a005c051215100260a78003001600ac004869f0452134c028804900ee018441988d906ca1a4cbc3876f19ca4c3a030c0030056113406f84d300a21a4c3b7849900c203e2040c3590c2901de001802b2712390a030d80b0c2a173c2eb914c8017002402882c11366139403089b3029e144c001863f1f25002602884c300a2163c02880811366000c01580df266e053c0288ec30102002402889b3000600ac0a780df063e11b422682dd00160b6c721400b8bfe17cc341814f1366000c038896313ea0ddc45788c70952002c31c81588017531c6fe974d1c8d002602880811366000c01580df2ada236446b913d020a002416991f310661a0c0a7807701750026ab688d7227a2364419814f0abe5c34005800912d625949cf94090e0a18447234077800600ac22680bd029a06c41e595150f4256941fd86a705e218c4aa88b5d03ae01dc9974105aada23644d991f3127a1e84419868309ca053c00180df05ba02f44b18aad017502f622682dd057902eea5a8dfc81030204028814f017640cc76690bb09ce144c7cc92792c5e393205dc14f00a2429c0a780810c02014405d80bd1d4613540018351249102f626a92790c0255b427297db11b2053c001804908b631fc05e8b4304fd02f616b845a817713940a7808100a202ec751962f1bb502ee04080510c0255b446c8833296a053c7118c5105ae245c13f40818102021e02884c281030204a12800281030144272806198e21032028c00300920144b6d80610006063c049810501ca60cc21d406180c2063c0828051010e4444882900701021c1c1094081831e01440828061010e44448289007220a3bbcc238707227a020446b86b880c30144082818f0006012403080950176024cb6d80e4817702ec030818f020a0144043900f06e63f442a9919e817701440018049025201840c78051010e0dcc638406180a2000c02496db000602ec0ab97d10a32))))) (q (q (q (ReplayFast.packedGroup 6 0x4202052c2db0081026e0a7902f0136010403d85811366487cbb3814f2eca2e44141409b8082026c4d9807b007a487c16d8e950c0a5d9c4de92128137053c004858120b901860048eb480b30c1c98f4041808202940bc8061000631ec004816f0c82036c24f81292b02236493991f3117251440c780591d5a3bb416b96dd0d5e209c1d64059893e018406d81292b02236445c94510c8247cc46b88d1227a17ec271814f08ba02440f0982703ba554402c81570aba047c138809b0a36171c343854b082e23ac476887f12b20bf4c0494d282af018406d849f000600ac63d8129031e413c16b9279041a055a0c7c49f000601840158c7b01b604a4ac088d91172514428c91f30c8201142be84d90a0e1abc3d096e9041a3b8c0abd58111b222e4a28864123e61abc3a2952d096e17ec58588d711a244f4271800902de078459195510b8e042420b87ef2aa504a6001802b1ff5036e03080030056011463d849f201a3bd4ae491030a261082030c49f0252000c06d8c7b001205bc320878900c2063ca0a800301b606ec0ab8e808377505478f418f831e17ec0dd855d083d06ee00180db00e22d940abc1e102ad063e00190051d3a17ccc2c89491ed905febc4800282f35cb4052415793ce252410640a5808202940058003063e00ac0ab85350c2e00240b789c505c60b5c5c54177800604ce18f813282af000c26c815703a64b720abc15700060c7c01580091fb241ec75a9581304e2364007800102b321d420e4157801241e2052c0410012002c10a80a50252185c00180db0a6a00240b789c5143905162f99078814b00248108061988e000a020c041014a029c001802b00c25cb424f87292ac23fec28992791f5904fe0158fc8814b0104030800b024e000c01580a5019a0284004813e826700ac05040a5801205bc10a89c505ae3282020c1330c82000c02580db008a01840a2872905d202944d7849f039a000c7aa89490a4601047d6414580062d4c02541398012485a099c04b00c2049c09480031292002400180711fb247944c5412996a6000a093c00920ed043618f82bb008e01da030c56900c213ec1d2804a80c30184082c9bb000502860048fd880f7053c004905c80c30184732800b014e377c7138c5b06f501b6004812680c3000c623804a80a30f1c200404bae5a002e71980098006012c08680090116002c030404b8012012c050817e8017002408684fb000648c432d806325ee154406c806d001604cc0a78129009600ac03d808b020a08241cb80510272051416a846521fe1f6c098c54f0f5e112c40988110ba604c20a2c0030012012c050808b163104e6004808b0006002c025802b1ff904ce0a780090096000c0458105026660ac731413380ba1d7c72541298096000c004808b025231e4874410d80960432082c04b01420024365810503d1026e14595828097000c0998009011604e4025806180c64bdc0ab81588097012c001800b0056026c0a2817700c2054c7fd41778136000c025800b005641140878fc8828b026c00181330012002c015807b00c64bdc2a880d900da04e4104839700a2153c27b92310cb617c430085ff20021ebc22588908137000c09980090096022c63c809b028a439c0a9d4c7095e467a0a2c003001604cc004808b18f2410204dc00302660024005802b00f6018c97b855101b201b409c8209072e01442a7804b011631e427b92310cb601242f8814505b23fdc30290ed0fb60874af3809b107220dc4438871243a0e1421687af1121014602494cb00a10516001802b2e2a3f2a098d4d52531012e0018133027260ac7308145000604cc0bb8153001213dc918865301421b2c02588d911ba47cc43a888710420b5c153863905565b54198832b0d5e001c33f842f0f4e57f449a893710f6223417f836f04c600fc20e404b828a000c005802b026604e4c15817702625f0c0a9800909ee48c432d8653011656fc25684af05ae0a9c31c83af2dc2246448d891f009621dc470887122ca2224a6a80070cfe0aac94c95fd0e82075c49b888d06de069cb7a858c828b000c005802b026604e4c15817702625f0c00481451c2d04c60bb80030012022c099813902ae054c005802b00f660ac27b92310cb6194c03180d925ee01b410485511c2639841cb82d7054e18e4b708e6702f256fc46e87af08962084b7f867f02621db444841798266000c09c982b001600ac70980091cc2054c153817705ae18e4b708e6700f6018c97b855101b201b410483970116055c27b92310cb6194c25783af1232247c3d7844b11c2222433f832b0eda0bc4b73889082ef000c004808b026604e463c982b1cb905662ea855482af012403c81cf2af5054e001800b026604e4c158e26828b138cac188d711a20c5c1474139820a04ce001813900ba0514005802b136604cc030814f001201240a990ad27ba531c1e78831096e0c5cb7f82612272075c017930d24ba0f2c7ca4153800604e402e81450266053c004804909a242941e796ff14360984905856b0ade00bc53e80fc828b000c004840d29ae04e60a78ec301430514050810d85260022050c0af020a04e4086814f014204cc03090a0829b4f74418913d1072221c16c83cf054e003c19882230165028609c80a1021904e609c8145815e041209cc10d029e103409c8513028349e47c941398006) (ReplayFast.packedGroup 6 0x41a481a804b0bd9026e00198291b1900fe001803f20d240d40268507055900fe0018d811b5e0b5c01f4083855a40d201fc0031b0235146d782f7007e255c195800f02b2221203dc56303c602e40768181077e301a025c2d30559010600190be805b000c81a400b80063faa004ce4f00070104045800321f2127c052800389ca020c004800b007a00b407b84e501060024005814f00060c7c015849f020a33fc8cf402d80060c7c01589ae8017000c0058009005a5582005c041139a012a004c00b0136020c272800900f6467a004c09b0106002c0a784e50012467c050905c8137000c099808280c30b3c9b7802e8017000c020800b139a0182041c083005a000c038849f0431020e00490210106000c01680d52ac1020e00180d500c300b4030407b8012219a016c08300f600b4020808b0006026c080804521d6144c40e8fb08137020c03d809b005a139c020808b2092467c020808b2471020e06d80b100f6026c01684e701a2467c04140db80f601040018b0102010346020808b15b102c603d80412cc6053c1be804081070104045904880f7026c01684e701a201ec041803d1aca046c820408380f6034404d802d09ce002401d811b1aca408a03dc0d1013600b410b84e70082000c03d85350a06235c89e808302d251240ec8e5f0c7e3eaa041c4e7042e14d428188d72082047c821407b8082020c26d8003008a00b4068807b093e053c27380910d260b9c9f0819721ce144cadf88d9028213d4b158a7b0ab660cc4658f06810700b404d80d10106085c27380af0082022c0b9850311ae44f4a2481d703b2380475c80b08107389c02084db01061a4cb1590410a263dda03dc0d1013600b403d80db001600240b490830a260d8a06dc4e70012408c182902480f700b4068804100121a4c03d8e3320ee136c289962b1f09034604d802d029e010406880db0236043c8218b9104d63dda08dcbd927ba0b5441c8831110e44f409d410f8082598c817410580820024b31890a81b701040018b0101b600b404d8e2702d2397a06dc1050082598c4b380d1805a053c020800901a2043c18680da821f00ec04d802d09ce010434f8009233e5a1c0cd89a081a3026c016807b021e04140048e2102d238da050c21700820024b31816a8137026c01684e701a2010c05080f79aca1ca2068c09b01420104016814f093e4294b3190ef1722341a050c09b093e010457f80028137026c01684e7001200ec6b29077005a053c10b804100120284186816a814300ec01684e7015e3a54b4382d3034a010426b83750336065c020814f042e022c00480a10c3609ac3e486ef06c208347c7889322ee21ca050c0410d261a7c11480090ad2598c6588f2d1f024fac625409b8012026c001402d814200b44d740a1814200b60048041011600b408d40a580120344020402d814a03dc0938129093e0024001802d01be053c485872921de018c2ae85f324f660fc7aa4129824e0024001802d01be139c09c81290c2a288401d8e952d0e0b4c0cb814502ba0d240bf4145832e185409c8009000600b406f814f0082022c20d844d05ea097c512917d14460e2c8334129827200ec09441398012051483b41298012000c01684570082037c273808b2d0e065c1ac41278012000c01680df029e139c0208129007a049c24f890b103e43bc03185f924f65a1c7aa819f1a0d04a627380410012049c094850311ae234483c908129fa32ea094c009000600b406f80410be20d6a093c04109ae00240018375005903de0048003005a037c052814f09ce03dc0948127093e0e6448587292b12018c93d8f54824f04a401d8009000600b4273812702725a1cac481a32e9a3c1c63e810c82530024001802d00821c0c22b86112ea204a207bc0412cc6002407b412980820024001802d05c2037c34f82292659029605289af014202960018041001200b4a1b972d0149043eb3180408203083c02040a58012000c016809b95de0102036c1d927d90106020973f0082002483e40418082000c63d806d2ac1010603d8041013601b403081770006017418f802b00120294080907b1e6241fc9ee8153021e48bc1e794c7008e20c483b816b05e2098425b913903724a6401797271f090406020806d013601840bb82d90012482441c883110662474443913911b2271483d81290d52054c08782a7024e12dc1988c3904464e847c240a58082002463b907a81370024036800300c20354810406d829a010404d80a5230a20e448e84e7007a49440578095063e000c01580e505b200240b7864100da0a1c0808cc90d521c1c084868709ee1fbc918912f0dbe1b844a38a2b1406254443e414daeaa029209dc2f72892088c19640a58082026c18f80030056139c050919f09ce00240a6907a8137026c00482148137026c02080a509ce127c2c08641199252d4418883311a223647fd83530276000c03184e7001233fc87d90ef02361c040f084f725ee060c938413b801243ec4de811a81b7085c004816a814b036c02080a5296a20cc46c812980125f5a052c04101b60294004816f007600240019079014241ec4e28cc701be31dc51390810e0241fa06dc0db014a0104004907b007631dc74a813b20fd036e05280a1001205bc020800301be41ec4e2803b296a31dc51389f910723a5483f8345123a26f450686af1002)) (q (ReplayFast.packedGroup 6 0x16605e8699015201dca7b8041000a0b6c4de81270f4a016405080e728a9016602087a505b6083c024805901cf04ec06840bd800a002ca5a8831017a00b406883cf04c248bc21482f12db2084a05ec00500161a64054807729ee01040d482db137a049c4f587a50d5a18e40684077800a0b6c34c818f09e201dc050805528aa318441882f1227a4fc45ac92750016165c1094077831e001416d803b041e02a40248077001600ac06f80d10c7202f402c883910f20c1cae982dd089a09849a0834e817b02a40c78077001600ac00282db041e07c406f80492ba6055416e844d017a099c09391af25c62df413787b480ef001434f80a9296a0784418913d289e029427b8c792c260102002c005015202bc004824f01524cec073400581521a7c0ce8077063e1a64a7b80090056010426a8ca500162924052821309da016ca44935901a220fc009800502b10676054869f00ee0c7c05780090056063c16b8ca5001613c40f080a5289e210c47e819d0082185c1b4855d104a171c2a287cd24f20b8c10685b4833b189c0544077805a5094004405981be00ec02081f1263602740a981a302ba01dc10980592f35039e050800b015202bc58680e7047905be02a8091033a05bca41419da90612bc630416f85e212d412c415585ba610a09dc6392e1504be4f083f9146104ae16c812b18c1046604581e728060f2c09d83db24b5039e26a8b4701ce244a056c19d021d02a60bc80438086011604581e28087010c0228581014501160218095037e011405780a901ca034425180a1008e0462054c0430016034431b94b5107220c448e913d2272500c109819b03b2531ca8f84b71899010e021816f063e028e015974e808705bc00480432e9d014625180d08087002c10781f10d3e06fc02280af01a218dc051821303b255e4020819d02aa049c02182d7054e02a498991ed0d5e1e8403581cd05c610fc02840a3837e011405781b504c602b40978a49014653a20b7c009005a05bcba741bfa1ba02920b7cb49008b022c022412b895e4a22022c04500e20fa204fc0910abe076425c4045814205e40f180450c8205bc04a80d102a60b6c8ee8041013e00ac016800b16ae46141e781a513be20c421481bf0425027e16d85810016531c25b94032ef6084a022c0a102f205bc0f1815300125d040228273005600b400582d70d3204ac12e80410a76000c0d38b83142e027c575412b801603440c795c900820da42ae812a84e7311c0208509116e22f489c884f22ca2d4c4a4800b0382084a138c533064909a6b0e917717c5097626c8a40835b324412e40598c2a05740d6932f01be0c7c16f92eb00b1097626894a5036e1a545d04259807203b42cd9351103506de2b784ce817702ec0728092832721349f940f581ea06dca77946707960964b07872704ce46ec213825c82ab067431e88f110c104be0318f7d0aea06d497793a2815b06d407a804700c63df40978155032602b416384c12ac504be03180f5008e15dc1ae812e84c71364524897884bf18e40fc425da5c23df212cc0f5036e0f2ca3386cf072a0e4426541f7833a06a40fb425385ba0f2ca6d81b7099a519c167801f05ba03d4a6d9777266a06dc1e584cd0aee0c0c265960f059e0e54a3d40d9834a089a04dcd730d2e1ac2037c4d3063e01bc04d40bb89a60c7c03797d100c6492429580d928661ec405d4247859e1ba4164421f955a20fca4441318ed204c20aac1b512e104b6096815483d70994180417589fa05d20e0c5230b5106463c887ca829715e40c8412189d613344c1401988ba13cc0488683003103e632285372631026e0e081208107026c041821f029607aa040c1c3089a011c06f8077010203e2088c15d01be4d8a01ac1111352095a00cc8cd28a10006000800913760064019d2790425006605080550122085c0ec82ed107e2104417824710be212c05080350452054c13b80ed033200cc9ab826909660062128c03500aa0a944154247a30650aca4f423d82a60cd410940bb89a21c4490580ba8007000c207423980061102114c0030cf1089e0018f6a844b000cc31422380065c7a10fc003187508760018c868433000c67842158006395a109c0031f35083e0018ce8840f000c70841f7800637fa0fac0031cb507c60018cec83d7000c6d741e98006435a0f3c0031fe507960018f4c83c7000c86241d1800612aa0e7c003206d07260018e50838b000c86741bd800633ba0ddc003219906e600190ca831f000c8604183800641c20c0c00320b505fe001906a82f3000c834417780063d220b9c0031e9d05ae0018f4682d3000c6f6415780063c5a0a9c0031e89053e00190c6829b000c6d84145800643420a0c003207104ee0018fc68273000c7d0413380063fd2094c0031fd9049e00190c8823f000c673411b800633aa087c0031e0904160018fa28203000c7ce40f780063e9a06dc0031ee9034600190c28173000c7f840b180064252052c003212502860018da68137000c6c04083800630fa025c0031ca900fe0018ed08003000c85f80031fd600fc00480031da2000c96f84d929163ccca4f82d3000240ecae08dac8003000c96f84d929163ccca4f82d3038a020c00184f31b020bdc1959477110a003c00097e310ea10746d7403f8006002486180031da2000c96f92e51e660724ba7803f0136) (q (ReplayFast.packedGroup 6 0x1d4020831301de084a03ac07b001600a40bc97552cc6063c5c880a28053001403d80ff012a02bc01480750142035c05280bb0875035e014807b001600140a784f30072016c9f782130d26035c418913d22a602d408b802c81af538c1358040817b069401c806c80eb01d4038800500f603fc005814f04520944016407580aa01c403d803901fe02f4420882f001608a403a80c38552034205ec005029e01ec01484f325e60bc405e807100165884020818f2cc608e205ec07b012a02bc03880e1005200e40d594e3106a20dc41788710d260b840f596770e06002c1708055029201d414f834f085a08cc30181268053078c002814f017a01ec27986830016047c08d9209246e04544188213005a44f409e818f018615d427982dd0796035c17880b72282075c05281952dd6050c014824681af0f2c107812109d646ec0eb84c70982513c05296112492047412440c380f6002c9048831227a06ac050935b25e6075c1788120817b078c002807b01fe0254057800b023e046c0a79209020600b416d80bd01c2059c11482dd13a102f60f1807b001600140a782db0082134434181a5249218c44a5407b8166034403d808398ee078a03dc07b05ee0b7c05e82f1000a020c038869305ca0b2c328869305ca0b2c133801f004a09f41e684d308f611e4403848f047102f60bc80d10946020a03dc083016613cc979883f106601ec0f19455010502ce0a78005800a011203dc08b029e02cc04184f325e620fc41994e301a2010404184f3093a015401681f1014a598c0c581cb031e01ec10940b38116020c068814f05aa0ab2055d2fb24ea13cc87940838142020c0598179005601240f8831f05be5e1c9874083816600e405e86cb0106078c0bc80a10186049c36580d7008206ac01c80ab01a1035e22b80df09a2072c30996712a96056c3b887c104b657642b694ab1025030e06f86830d961fbc22680c305b6042c02081cb01ae1674406825b0b9a1c1450a40d783e213440e591f905b6063c9ec818b0425030e01c80d12c22134402081ab015502f60f18005029d02ce050802b016603fc2c080df03c602f4a0e967506b609ac381818f0be2084c14e80c3024d02f6068863b27be0102059c46d0086053a041c02b01060532056c03b015501be03788e481570b6c31c9761013902a60d380ac80ff0f8c96881d480ef09847be4061807e053c01b806100fe078c0548077001502a697280090b0205e406a80a105b602149728009063a063c06b820f124e60848f5821303ae4bf40a9837102be14cc440407f80c200dc492807f014901de2a3862a80c300dc2a38037029e002403b81e30c56018400540859faa029203bc03700ee249405280d501420104005949d106244e40d483332ede0efc0eb93230402084a03bc03700c30354978823880b326ac0bc4037806e002402c8061014e05e4588800b005a078c16b982d05c6059c114870714d10186053897502f1016601b800900b222ac00589cd0d260b9c537949f031e054c0b38229015649e40e993e3042602fc0cc81db1475016601b8009139a00dc0048059009a2e14005820f03e24f840cb983324f2054c114821300c213f41404061831e0da4a1e81db2539016601b8009139a0fa201bc037029e014663b80d0806f078c01b805109fa083c0f8828080a300b416a803b00a2002c0c7803703c6016402483f100c2482c0a981a5013a20c489c943d01450186068814f014a1954005818f0082185c1b486bf0a32615c17295ab171901660168051001600dc04a80a101d20a9402c920b02ce08a415b89ce80b3025402880e9005a0b5400581e30c2e0da42d74051805602840c78037005a0144905815300b25cac1094059854a0b540cf92fd2d06075c41c888701a2127419593250149014601581e3006e014402c8505042501660a9802d0056028402082a505aa134c0b8805904c2007c899863108fe0b9459e864b25b2453202cd3dd106244e498183bf0d261762028c0a1006e013c068849d2db6029201bc1e300b20144016800b02f20b549ee8839106220d441b8879227221348b28a6f0d2601040d4803700ba01dc0238085042603442af914f04c20b94030407794de0104005817902a6070410985750406149a01bc00b14de01040d4802d27ba20dc4388835109a20c489c8839110e0b5404a820f03e202840748497054a5f34052982523d60d7c17892cb03ae084c1948861006e157c0be842d024e054c1df82e50f7e0dc41fe4051805a01640058179029e078c03b80510142034424a80a509f20e8491840a384d6084a03bd3dd106e4594438808f031e11744188561107221e444382d5007a047c08d804106d25b742ae81a90d7e4c741a381530a42146c34488a90e32253442d8077046208ccae281db03be02840a8821300ba3df41d3839d04e901de21a87a880b3028c0bc4005800a025434c80a9015e00ec16d80770b6253dc02080bd00b200b401580e32a56028441c8831106a0154152891d110e44e441780750166049c308851d0fb6034415b82130c721aa44f989ed0abe068c078833102de1a1c11540b3800a00ec02c802d2a5620d441780bd0056028402a82a500ea20c489e8839110e247434c80a900ee53dc02082db023e046c04887a5251204ac198925f096a12dc17882f3016604b4ba682590425) (ReplayFast.packedGroup 6 0x5e429980332b1a099c01796ff03ae03ac28c80d5062e003cac5870f0272041425b94c6801f073c00781ba806702840008035011631ec0bc8533012a1464019405b813a573c01c816a809f00d406a802c8093542441a82210325010e034800509ba109450d4001806a00140458c7b000205e201dc01918f50056a6b8034800f06ac1134001800200d400a800100c2001c0044017806a0354015800a800f00d4b7f81d7062e022c00b80d50056001c09f80b903ce0a9c12f81191ed9001e045804908fa01e400b80352dfe075c02180d5000e0da4016804501a2080c153825f0425001e01a805d0076526c41b916510e220e443c81a9009211f431896ff03ae0c5c027822f028e022414f805b2d565bcc03682d504f2001c130836b005e496c95f818907c6049407e406d806a03540a0820301b5016e01a805d035200eca4d883710e25bfc0eb822f028e022414f80d5005a00d402e81a90076526c41b88712dfe075c1178147106244e441c8879062e0b5413c8007002609841b581072a1600bc92d92bf03120f8c092810e802f010c020400f81160714a5a883910f2221c48e883105aa023c31c83cf298e0a9c15586af001e005c13084b70d0e001cb6a82c324b6096402ac3cb0201014606c8852809f000401a80d507060e4c15a8061072a0e3c1c197ad0092548409a96fe80871344b084037806a035401b403f806a0354b7f8036806b000401f403380020184045804103c600240c782db0d7d007e022800480231a648b28871063e0b7c2fb936d045e14640a382dd2f52055404381eb003e2f341ef80108053009498640198002022c0304015819a017490c8060801b02a4080819902d50016000806080070b4c18f80a7038a05fc16c8f11039100060018041000a053c0018029015e0002001c0290012000c01a8baf0019000e0f18015006a003406e9415006611b4059857d031e000c2ae80188067003401a866f003a0374a0a801508da02cc2be81af0006084c2af8018802b00d400680dd266e05e2006c00b002a49e400680b309e602a402180330abe03b40ec817b10c6210c97d80a0808749e400a8035016613cca1b942503c61a0c021809f0425010e22e8178802b054c006d833001649e405981e3001a084a008c123024a03ccb98400d801a00442798015001900d693c80433066078c021982d042600b4059855f09e61a0c17b8035001600ac027400d8abe1a0c279821f067e0034432978c80870144005804303c600ac0e39279005a00142be80af05de2e5c2f6801f048a054c050853b04260a9400181a115650146059802d02a649e410980ed03b25e3489b9448808700b405984f30d0601440a9800b008600ca028c0b318da00ac050404f8142086c0bc4035806a004400ac01526b1010e04f80112df900f695182bf0e7100d60ec8aad0b2900a60598035009e00a40a980a1006200f40169333107e20cc0219409293a084c8c7800a808700d40508043009e0104b318084807b01441098035014201540148153008602cc279804f00b60104b3a800b007a018e905817880b701441098035014200c402180b309e61b2c0279409106244f497982f1274e08e427a95ac80a300d40148153009e02bc8c78252807b066c01e404383c6014405940358166010c0148153006a05e40318111014a034432a805b02ba037c02381f109e61b2c18f82bb012201b403781e30d0602b431c81972822113412b89151186234ca0084850daa16ec98781fd031d01be02186cb0052054c01a817900c601b406f8111014a034432a82e10d2607ac33389fa80db07c418f82bb05b6078c138808080c700d40bc802902a61b2c02180af001601b403180a5241601044b0806e80c707c403180a280db01b402881e280df094c109406d801600d40bc802902a613cc05780f924160104ae78831227a44e491d80f50425018e18f82bb00dd00f601e806c806b01d4068808322aa029403181f10052054c27986cb008602bc01a800b17222ee40c788312cc644f489c923b008100d6170869303d6011c0b8846d063e0aec06f815d021a1134bcd808103865e1c04d8ad30b3e19dc01a4075a2aa02942368043005202bc031815303e2084c129831f0576037cbff92eb258d010e03a846d0086053c016980f01a101d6059802d005600a404a80af02a6046c08f80e502f2002c03a81e3193e0b6408186312b9e4bfc02040758d96024c1a080a4809f028405986cb2e9e01d405a804f2416015483c9253106244f4055939f03ae498c7c2404f816a013c059807503c6063c2798c6105e201540188f5f00f65ddc01640b5809e028e16d81e2809f5d3c0bc80b300ea134c027803100aa13cc0c7820f03e2482ca35847b008201ec29794350f2e46ac00583d52f3d01ee01880410b7e084a03ac1530053001403d80390016047c08d814f034a13cc9048839106223fc89e807503c6045401680a305e200a405e93ed0426075c0904029800a053c03d800b005205e4904883911fe20c489e807503c6028c17c82fb09e6077443c81a5001e015402d95c70236047c01c81d1118a225416d864106da09ea051c005029e1a0c27980b5228251c402980a5031e13d40b1407580f6002c03a80410626084c0148179241220dc8b296dd031e15d4418913d000a053c27980a3159a02da051c07b0016)))) (q (q (ReplayFast.packedGroup 6 0xc10b80010142185c1b48a5e81df02ac076c003040d01c60388164815701c405540a180e2059a048c0710121023e038808e80fb01f4050408d811a028203ac0750141017602e80a08077131401d40eba2de00b2071d17300590076648801c800f15f400340d9842e036205cc0b900590036000800c81c3000410540dd8002088a064c0810295031604b92ba818300dc51f40a580020792049c00102e5020e000816a80c700040b4404f8002055a022c00102a500fe00d80831ed900ce03083d701c100ae3ba8812803b134404e80c1036615bc0d68033036e007407d847f0b5a1a5402240138142017405f4001809e0294009809300d200140008071015602fa000c019014e004c0bc80630142000c0004013805608e402780930026006401f8005012e006c07180c4807f029c01f818080c7024c0044017817e0012009d20b002e000c09b8093002e085c00180710156018c26b801280c7029c03140b985aa081a00bc01724160fa2049d82d0125013e027800b1faa000a049c005011601de053817880cb029c0c1404f8056451a000c0b9000214cc00281290116079c02e8065054e18e406e81d703f20f3c03b8f6c808703241da8092802b00541084035809e00d201cc039006900ee01d8034807f010c01a4011802200fa014c029006903a666f80348093012401a40e78022081203fc07f0069039600891ce81c708d401a40e1a61a00d206fc31b00690376b7f803481b7264c01a40d7a58600d2064c0c900690356bfc803481a700d40088a54819f4e9401a40cd986a00d2065d7cd0069031ea028034818b2ed401a40a7806a004405340c1ae4a00d205fd219006902f694c803481775b1c01a40b7a3d600d205ac319006902ce4908034815f241c01a40ada2da00d2055c01101d102a68948034813f032c01a406780ce00d204ec4ff0069026e0088108805b0044016409980221c2204bc3170069024e008845881230044159405d80ba00d2047c011056d023606980348113033c01a4087818a00d2041c203006902060f7803480f702fc01a4079818200d203ac0cd006901a6034803480d700441c0838d08b101960088fc880c34afc01a40318ace00c43fe87f710062fea018c0310ff62004614403197ee1fcc5fc4013806a13e45da8e0f298647ac39880c68023001401a849b001600d406a806b2e9e05e401a8061003e035405080310336025c41b91650022063c0028699137a53dc093863d0081004601a806101aa0284018806b0ac601d4009806502f2001400581f1061e076c0cd8953012e054c41b801124160102009c013014901d603c8004802700d4978803500d6018400f80d5014200c400580d103364a8404b8013107221e416d807480d701ac1094079893600d203ac03501aa0284030803122c501beadd8034808b1684022406d982601b440087fd17e101b65f98803184501aea01800480c3018400440658a3e00d2030c5470069017e01a806503fe031202dc01b03aa014601a83cb25a1009e01a8027006a014400d820325d9014601a805100d2035411c4053943600d2028c03516720c3c002404f83de08fa024d2bf07ca4c32023c75108fd01163c891608077156c26682cb059a00941df9711019500e62be801b032e07dc92c8050803700d40029685279a028491f81fb00ca01a400d85710aae013c01c401b808e0c5c0fd869925ea48fc01292bf11164f3405082d30092014c00d8933008200bc01e85f1008a002401d802c807b00f4004404f8c22521a024c08b25ea029c0bc4047a5ea26fc0538179242a48fc032806909a2477c046403f82125d6457d403d8062026441b916500825b3c109403ba4a620dc8b28835105e20e4443891d054a571413b842d028e017c0cb916880735ca497a802b2ab607c40228009005a083c16d82a525f245d441c883705e224748b290b50046006cb1b8213007205b40204039808a00bc0d1805e805f049c3d28044802b005440087fb16e900ae017802a806f13f401a402f81aa00d200acb510fe62d3a007c7530321000e0508035001e0054017808b18f605e401b839b006a00dc027808b00021464001816b03ca0b6435f93cb02ed000e020808b009e085c06c8003106e459400080370a325aac01a93cb031d00de000851903e200dc02081530426538c2af897b00720122001c03500b6538c0014037806a022c63d8179009e089400092ad02a601140c7821305b22802019cba109a21a540db402f806e028200ac00501420054004400f814200d40078005011631ec0bc8b810011003e050803500ba011c5228001001e0b4c017852f0a6e001418b92bb079a56ec01e402f805e00d2007c0a1006a003c017c03b02f1003e00780a1006a000406a8533000a01040168369008a573cac68831042644e401f81d72a16004c1e780d0801f00140508035000214640458c7b02f214cc019958d001e086410e855f0e1d003e01980a10002085c01a808b18f605e429b852f0a6613fc04a805d008e291406a9291001e4c842b987e10f5a00bc1c081610112532c03080bf0df610cc37b8bb502620422030c3830bde5cdc2f5838902621872017c035062e000401a808b18f605e402e8047148a4c843f085370a5e4a4410484ff01aa295437d817500d6476414a81130111003e050803500ba011c045800118f6) (q (ReplayFast.packedGroup 5 0x7401681c522a217d40f4801b03cd00c600e80a700ca4b540bf402f803a187400d861480430eec3bc80910e3a0e343f44015803a005c3f780150042006c0468089005a001430a90e5006600c403691af0dca266401780810159008e040801b0362008a017c01d000a01043f7802f0079008e06480228067005c010824100660012011d1af0fca1fa40c6802301bd0046008824d00d9008601a80010186008400a801f0142299453187ff14b900ce06b8025006500860108035002e0154055801900ee17b41ec80ae806b00d400b4021802e008401ac0750149008600e87ef0c3a1fbc07283b50756005401a801f002e00fc5458a75151209b43f88a67151a0084543403f802e01ec01f8a9514e21fdc5488a99004229b4190802c807f005c3f987fd151e2a5c53b802104da29aa01ac7ef01ca0ed400a801f14ca297c3fe8a62802b005c3f7807f002a09040214015803a005c03f8015011a08ec0448243046e0204070803500e6061c5584035949e290c4008a46802b007400c801700fe01e401687ef00ee00fc052861900ea135401a82a5002900fe03b801700fe1fbc01f8269015500fe00e81d7000601d4094804f007e02e4acd80ec80ff1fbc03f8099235e02be0568004814b005c05580928133006c3f78005011601dc134809701a5024e00b808d01e501fe3f7800500c7026c059405f803a022406d40598fde02645798afb0fe62bf202ac01705c602aa021c3b701c900d602c83d0802f005c002802980c2009405f401780fe005c00c918900ed005e00b807f13c21fbc04d4017803a00d403f80e1002e018c0d3820701020f2c7b080ba802f0074070803505ca005c16981ab24a6029441c87a5123a24f404983cb005100d600c801d00fe00043f780a702fe46240e48035013205144f080e101b202bc09481b901921f443f28a32806b00743f7807f014e05fc8c481c9043206f4000809d016a010c07080d9015e017c09484150c2a00d2021c01d013a005c03f8083005a1fbc02a801b025210d40a489db0086272a02ac01d014e05fc8c481c905a606e400e8083005203a402a407f85ca01fc1f18029805202fa03fc7ef00ee065c04c83ef00fe03d205dc0bb01021314043407f92ee000407d807f13c103ee00e82b880ff007400d807e81eb283c09788011441036e06d80e081ab00740e487a5042901662c591af0159007602c80f5003a02ac00f8001014200b406a82a5139d035604780f480b300640538058803f0374005401d8032029c016801b02f2035400f8005008a063c0f88009003a0b64074821281f3023400940f581e6023400bc05d002d03ce001800a81e3) (ReplayFast.packedGroup 4 0x85c00280dd0142005c02d802701c2272a00bc01d0022085c00080030142037430b836913a50046005801100320026007801b01ce002404482e30051004600e800b000a027400a80110376005c01080b1093a01740468086804302f405b82f101c6023200bc01d0106006c0dc81d701024bf40804011800a002c07c8005002a004404240158116028a008c0690016001404e9253106244e402280d101c60bc405e80cf03ae4d7c109400f800a024c007809d00221fbc0248097004a027c0c28062801f007400d80370022005c3f780ab003201dc26a804d0322003c0234011802e1fbc00a80110766008400d808d0482095412580190122019c146809f01521314b8c805f00b100863f7801100d600541d980910069004600c8031012a029400e802f0fde026c0188095002a005c00d808d004600840708010805f1fbc04d8031005a00bc21a8015002e2fa4b348033011e0232019c01d012a01dc00b80ab0252079c02780b900fa53440f64031802a1fbc04d80332cd200c406a821503e6012a019c7ef013600bc00a80170eba01b42f88033011e01d2019c01d002e1fbc06a80ef00ae008c070402f8fde026c0174031a24e01da017c7ef005e0074018802d002a0a7c3f7806d2cd2449c5f98be517da035401987a50d4a020ca9b83308067))) (q (ReplayFast.packedGroup 3 0x94132826707b20f9c2b8809f018e1ce40eb85cf0bbe08b4437885f007600ac07b400b8022000c004801b003d001e004801b01e6003c00e80950012006c00080ab002604a4099800700a2075400f800a8027002400d801f003a000406c8009003602540558013002b01440ea800a8027003c093400b802e276c00480cb003600044e5844b00e1002600c801d002600b4004801f011e0a94078800a8013003c00b801301ce002400a80eb01a1004e0018013011a002a009c00f0026039a00bc045002200b40018217002e02ac1718001029200140508097054a023c52c832314ad005e00c807712ee007400880030002) (q (ReplayFast.packedGroup 1 0x44001800b000a07240fa80ef00720052002c005003a005c007801124f20034004801900ee0b8c2f684d50182002c01b80cd012e0184062805300de) (ReplayFast.packedGroup 0 0xf003a0004004801b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36649 : (runProg 6 (evenMask 217) (s36649,get4 s36649 0) p36649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h82 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3280,(R (R Z7473 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z764,(R Z4819 u8 8),Z764,Z764⟩,⟨(R u94 Z1550 94),(R Z5834 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2450,(R (R Z6925 u44 44) u108 108),Z2450,Z2450⟩⟩,⟨⟨Z184,Z3543,(R (R Z7753 u44 44) u108 108),Z184⟩,⟨(R u27 Z941 27),Z4999,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨Z2700,(R Z7049 u116 116),Z2700,Z2700⟩⟩,⟨⟨Z471,Z3757,(R (R Z7832 u44 44) u108 108),Z471⟩,⟨(R u85 Z1175 85),(R Z5204 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2009 u104 104),(R (R Z6631 u44 44) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2894,Z7178,Z2894,Z2894⟩⟩,⟨⟨Z644,Z4135,Z644,Z644⟩,⟨(R u91 Z1380 91),Z5463,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,(R Z6821 u104 104),Z2339,Z2339⟩,⟨Z3105,Z7353,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3326,(R (R Z7645 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z784,(R (R Z4885 u8 8) u56 56),Z784,Z784⟩,⟨(R u91 Z1590 91),(R Z5865 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),Z6972,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z288,Z3591,(R (R Z7776 u44 44) u108 108),Z288⟩,⟨(R u18 Z990 18),Z5065,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u36 Z1831 36),Z6458,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2758,Z7080,Z2758,Z2758⟩⟩,⟨⟨Z506,Z3818,Z506,Z506⟩,⟨Z1202,Z5297,Z1202,Z1202⟩,⟨Z2134,(R Z6723 u104 104),Z2134,Z2134⟩,⟨(R u121 Z2933 121),Z7200,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z678,Z4228,Z678,Z678⟩,⟨(R u27 Z1399 27),Z5507,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2369,Z6851,Z2369,Z2369⟩,⟨Z3158,(R (R Z7373 u104 104) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R (R Z7667 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z811,Z4909,Z811,Z811⟩,⟨Z1640,(R Z6000 u104 104),Z1640,Z1640⟩,⟨(R u18 Z2560 18),(R Z7001 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩⟩,⟨⟨Z335,Z3641,(R (R (R Z7798 u44 44) u104 104) u108 108),Z335⟩,⟨(R u85 Z1070 85),(R Z5098 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1892 101),Z6546,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2801,(R Z7137 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z557 91),Z3864,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1237,(R Z5348 u56 56),Z1237,Z1237⟩,⟨Z2168,Z6754,Z2168,Z2168⟩,⟨(R u57 Z2950 57),Z7263,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z708,(R Z4657 u56 56),Z708,Z708⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5583 u56 56),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2403,Z6869,Z2403,Z2403⟩,⟨(R u94 Z3200 94),(R Z7394 u116 116),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,Z7736,(R u65 Z117 65)⟩,⟨Z830,(R Z4948 u56 56),Z830,Z830⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6134,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2641 u116 116),(R (R (R Z7018 u44 44) u108 108) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3706,(R (R Z7814 u104 104) u116 116),(R Z401 u104 104)⟩,⟨(R u85 Z1125 85),Z5133,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1959 37),(R Z6588 u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R (R Z7153 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z605,(R Z3988 u8 8),Z605,Z605⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5401,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),Z6773,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7281,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,(R (R Z4764 u8 8) u56 56),Z733,Z733⟩,⟨(R u94 Z1533 94),Z5705,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2427,Z6896,Z2427,Z2427⟩,⟨Z3251,Z7450,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3299,Z7477,(R u1 Z7 1)⟩,⟨Z770,(R (R Z4845 u8 8) u56 56),Z770,Z770⟩,⟨(R u27 Z1558 27),(R Z5847 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2458 u44 44),Z6930,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z191 u100 100),Z3551,(R Z7759 u116 116),(R Z191 u100 100)⟩,⟨(R u27 Z956 27),Z5039,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1812 u100 100),(R (R Z6266 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u37 Z2712 37),Z7059,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z478,Z3787,Z7836,Z478⟩,⟨Z1180,(R Z5218 u56 56),Z1180,Z1180⟩,⟨Z2086,(R (R (R Z6639 u44 44) u108 108) u116 116),Z2086,Z2086⟩,⟨(R Z2909 u104 104),Z7182,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,⟨(R u91 Z1384 91),Z5487,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z6827,Z2348,Z2348⟩,⟨(R u57 Z3117 57),Z7357,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7649,(R u65 Z31 65)⟩,⟨Z793,(R Z4891 u8 8),Z793,Z793⟩,⟨(R u91 Z1597 91),Z5872,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),Z6976,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3613,(R (R Z7780 u44 44) u108 108),(R Z296 u69 69)⟩,⟨(R u18 Z1005 18),Z5073,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R u36 Z1842 36) u44 44),(R (R Z6466 u44 44) u108 108),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7112,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,⟨(R Z1222 u8 8),Z5314,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2143 u44 44),Z6728,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2937 121),Z7235,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z686,Z4268,Z686,Z686⟩,⟨(R u27 Z1404 27),Z5514,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R Z6857 u104 104),Z2378,Z2378⟩,⟨(R Z3180 u30 30),(R (R Z7377 u44 44) u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,(R (R Z7671 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z816,Z4916,Z816,Z816⟩,⟨(R u94 Z1644 94),(R Z6014 u116 116),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7005 u116 116),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3660,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z350 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5107,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z6562,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2805,(R Z7141 u116 116),Z2805,Z2805⟩⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,⟨Z1245,Z5361,Z1245,Z1245⟩,⟨(R Z2193 u44 44),Z6758,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),(R Z7267 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z712,Z4724,Z712,Z712⟩,⟨(R u94 Z1476 94),Z5595,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2407,(R Z6874 u116 116),Z2407,Z2407⟩,⟨(R u94 Z3204 94),(R (R Z7427 u44 44) u108 108),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u65 Z127 65)⟩,⟨(R u18 Z885 18),(R Z4962 u56 56),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6140 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,Z7022,Z2646,Z2646⟩⟩,⟨⟨(R Z405 u104 104),Z3718,(R (R Z7820 u44 44) u108 108),(R Z405 u104 104)⟩,⟨(R u94 Z1135 94),(R Z5144 u56 56),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1969 37),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2845,(R (R Z7157 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4033 u8 8) u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5405,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z6777,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7297,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z747,(R (R Z4780 u8 8) u56 56),Z747,Z747⟩,⟨(R u94 Z1537 94),Z5736,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2431,Z6907,Z2431,Z2431⟩,⟨Z3260,(R (R Z7454 u44 44) u108 108),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3312,Z7481,(R u1 Z11 1)⟩,⟨Z774,(R Z4856 u8 8),Z774,Z774⟩,⟨(R u27 Z1565 27),Z5851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,(R Z6938 u104 104),Z2471,Z2471⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3569,Z7768,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z971 91),(R Z5052 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,Z6282,Z1817,Z1817⟩,⟨(R u101 Z2734 101),(R Z7064 u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z488,Z3795,Z7840,Z488⟩,⟨(R u85 Z1186 85),Z5251,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2102 121),(R (R Z6651 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2923 57),Z7190,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4168,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1389 91),Z5493,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),Z6842,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),(R Z7362 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z7654,(R u1 Z36 1)⟩,⟨(R Z801 u8 8),(R (R Z4899 u8 8) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1615,Z5968,Z1615,Z1615⟩,⟨Z2541,(R Z6993 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R Z321 u8 8),Z3618,Z7786,(R Z321 u8 8)⟩,⟨Z1032,Z5077,Z1032,Z1032⟩,⟨(R u37 Z1881 37),Z6536,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2781,Z7128,Z2781,Z2781⟩⟩,⟨⟨(R u27 Z531 27),Z3841,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5322,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2160,(R (R Z6741 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4327,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1424 91),Z5534,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R Z6861 u104 104),Z2382,Z2382⟩,⟨Z3192,(R (R Z7381 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3420,Z7675,(R Z87 u82 82)⟩,⟨Z821,Z4922,Z821,Z821⟩,⟨(R u94 Z1648 94),Z6065,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7010 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z382,Z3666,(R Z7806 u104 104),Z382⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5113,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1936 101),(R Z6572 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2821,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2821,Z2821⟩⟩,⟨⟨(R Z589 u44 44),Z3880,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1249,Z5372,Z1249,Z1249⟩,⟨Z2214,Z6762,Z2214,Z2214⟩,⟨(R u121 Z2977 121),(R Z7271 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4736 u8 8),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u85 Z1487 85),(R Z5643 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2414,(R Z6878 u116 116),Z2414,Z2414⟩,⟨Z3219,Z7431,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z141,Z3472,(R Z7745 u104 104),Z141⟩,⟨(R u18 Z899 18),Z4977,(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R Z1737 u38 38),Z6194,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2655 36),Z7026,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u1 Z417 1),Z3743,(R (R Z7824 u44 44) u108 108),(R u1 Z417 1)⟩,⟨Z1148,Z5173,Z1148,Z1148⟩,⟨(R u37 Z1973 37),(R Z6608 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,Z7161,Z2853,Z2853⟩⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,⟨(R u94 Z1345 94),(R Z5413 u56 56),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2313 101),(R (R Z6786 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3075 u44 44),Z7333,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z753,(R (R Z4795 u8 8) u56 56),Z753,Z753⟩,⟨(R u94 Z1541 94),(R Z5747 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2435,Z6911,Z2435,Z2435⟩,⟨Z3265,(R (R Z7464 u104 104) u116 116),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3316,(R Z7485 u116 116),(R u1 Z18 1)⟩,⟨Z778,(R (R Z4872 u8 8) u56 56),Z778,Z778⟩,⟨(R u27 Z1572 27),(R Z5857 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2485 u104 104),(R Z6942 u116 116),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3575,(R (R Z7772 u104 104) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z980 91),Z5056,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1824 36),(R (R Z6321 u44 44) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7074 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z499,Z3813,(R Z7845 u116 116),Z499⟩,⟨Z1193,(R Z5264 u56 56),Z1193,Z1193⟩,⟨Z2117,Z6678,Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z672,Z4196,Z672,Z672⟩,⟨Z1394,Z5500,Z1394,Z1394⟩,⟨Z2361,Z6847,Z2361,Z2361⟩,⟨(R u121 Z3143 121),Z7368,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R Z7662 u104 104),(R u1 Z40 1)⟩,⟨Z807,(R Z4903 u8 8),Z807,Z807⟩,⟨(R Z1630 u30 30),Z5996,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u18 Z2554 18),(R Z6997 u116 116),(R u18 Z2554 18),(R u18 Z2554 18)⟩⟩,⟨⟨Z326,Z3633,(R Z7793 u116 116),Z326⟩,⟨(R (R Z1039 u82 82) u116 116),Z5086,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6540 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2795,(R Z7133 u116 116),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z548 91),Z3860,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1233,Z5328,Z1233,Z1233⟩,⟨(R Z2164 u108 108),Z6746,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),Z7255,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z704,Z4504,Z704,Z704⟩,⟨(R u91 Z1428 91),Z5563,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R (R (R Z6865 u44 44) u108 108) u116 116),Z2392,Z2392⟩,⟨Z3196,Z7386,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,(R Z7683 u116 116),(R u1 Z100 1)⟩,⟨Z826,Z4938,Z826,Z826⟩,⟨Z1657,(R Z6072 u104 104),Z1657,Z1657⟩,⟨Z2618,(R Z7014 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z390,Z3690,(R Z7810 u104 104),Z390⟩,⟨Z1111,Z5124,Z1111,Z1111⟩,⟨(R u101 Z1940 101),(R (R Z6576 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2830 u56 56),(R Z7149 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z593,Z3885,Z593,Z593⟩,⟨Z1253,Z5392,Z1253,Z1253⟩,⟨(R Z2221 u108 108),Z6769,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2981 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z726,(R Z4752 u8 8),Z726,Z726⟩,⟨(R u94 Z1529 94),Z5688,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2418,Z6891,Z2418,Z2418⟩,⟨Z3239,(R (R Z7446 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z175,Z3495,(R (R Z7749 u44 44) u108 108),Z175⟩,⟨(R u18 Z906 18),Z4993,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R Z1760 u100 100),Z6210,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2662,(R Z7032 u116 116),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z443 65),Z3750,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u65 Z443 65)⟩,⟨Z1167,(R Z5187 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1997 101),(R (R Z6614 u104 104) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2857,(R Z7167 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z639,Z4112,Z639,Z639⟩,⟨(R u27 Z1365 27),(R Z5427 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2322 101),Z6790,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3100 u116 116),Z7337,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z758,(R Z4807 u8 8),Z758,Z758⟩,⟨(R u94 Z1546 94),Z5751,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2443,Z6920,Z2443,Z2443⟩,⟨Z3271,(R (R Z7469 u44 44) u108 108),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3283,Z7474,(R u1 Z4 1)⟩,⟨Z765,(R Z4820 u8 8),Z765,Z765⟩,⟨(R u94 Z1552 94),(R Z5839 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2451,Z6926,Z2451,Z2451⟩⟩,⟨⟨Z188,Z3545,Z7754,Z188⟩,⟨(R u27 Z945 27),Z5000,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1773 36),(R Z6262 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u37 Z2703 37),Z7050,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z472,Z3760,(R Z7833 u116 116),Z472⟩,⟨(R u85 Z1176 85),Z5214,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6633 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2900,Z7179,Z2900,Z2900⟩⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,⟨(R u91 Z1381 91),Z5475,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,(R (R Z6822 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u57 Z3106 57),(R Z7354 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3333,Z7646,(R u65 Z25 65)⟩,⟨Z787,(R Z4886 u8 8),Z787,Z787⟩,⟨(R u91 Z1591 91),(R Z5869 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2499 57),Z6973,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z289,Z3593,(R (R Z7777 u44 44) u108 108),Z289⟩,⟨(R u18 Z1000 18),Z5066,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u36 Z1834 36),Z6460,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2762,Z7109,Z2762,Z2762⟩⟩,⟨⟨Z507,Z3820,Z507,Z507⟩,⟨Z1203,(R Z5299 u56 56),Z1203,Z1203⟩,⟨Z2135,(R (R Z6724 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u121 Z2934 121),Z7232,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z680,(R Z4240 u56 56),Z680,Z680⟩,⟨(R u27 Z1400 27),Z5508,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R Z6852 u116 116),Z2371,Z2371⟩,⟨Z3166,(R Z7374 u104 104),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3386,(R (R Z7668 u44 44) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨Z812,Z4910,Z812,Z812⟩,⟨Z1641,(R (R Z6002 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2573,(R (R Z7002 u44 44) u108 108),Z2573,Z2573⟩⟩,⟨⟨(R Z347 u69 69),Z3642,(R (R (R (R Z7799 u44 44) u104 104) u108 108) u116 116),(R Z347 u69 69)⟩,⟨(R u85 Z1072 85),Z5099,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1894 101),Z6550,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2802,(R (R Z7138 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z558 91),Z3866,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1239,Z5355,Z1239,Z1239⟩,⟨(R Z2169 u108 108),Z6755,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2951 57),Z7264,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4659 u56 56),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5590,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2404,(R Z6870 u116 116),Z2404,Z2404⟩,⟨Z3201,Z7395,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,(R Z7737 u116 116),(R u65 Z118 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z4949,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6137 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2642 u116 116),(R (R Z7019 u44 44) u108 108),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z402 u104 104),Z3708,(R Z7815 u104 104),(R Z402 u104 104)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5135,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u37 Z1960 37),Z6590,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2840,(R (R (R Z7154 u44 44) u108 108) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z608,(R Z3991 u8 8),Z608,Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5402,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z6774,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7283 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,(R Z4768 u8 8),Z739,Z739⟩,⟨(R u94 Z1534 94),Z5727,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2428,Z6899,Z2428,Z2428⟩,⟨Z3257,Z7451,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3301,Z7478,(R u1 Z8 1)⟩,⟨Z771,(R Z4852 u8 8),Z771,Z771⟩,⟨(R u27 Z1559 27),(R Z5848 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2461 u44 44),Z6934,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R Z192 u100 100),Z3563,Z7761,(R Z192 u100 100)⟩,⟨(R u91 Z964 91),Z5040,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1813 u100 100),(R (R Z6268 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u37 Z2714 37),(R Z7060 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z480,Z3789,(R Z7837 u116 116),Z480⟩,⟨Z1182,Z5221,Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R (R (R Z6640 u44 44) u108 108) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7183,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,⟨(R u91 Z1385 91),Z5488,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),Z6839,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),(R Z7358 u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7650,(R u65 Z32 65)⟩,⟨Z796,(R Z4893 u8 8),Z796,Z796⟩,⟨(R u91 Z1598 91),Z5954,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z6977,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3614,(R (R Z7781 u44 44) u108 108),(R Z297 u69 69)⟩,⟨Z1007,Z5074,Z1007,Z1007⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6478 u116 116),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7113,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z511,Z3833,Z511,Z511⟩,⟨(R (R Z1224 u8 8) u56 56),Z5316,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2148,Z6729,Z2148,Z2148⟩,⟨(R u121 Z2938 121),Z7236,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z689,Z4288,Z689,Z689⟩,⟨(R u91 Z1421 91),Z5525,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,(R Z6858 u104 104),Z2379,Z2379⟩,⟨(R Z3181 u30 30),(R (R Z7378 u44 44) u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R (R Z7672 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z817,(R Z4917 u56 56),Z817,Z817⟩,⟨(R u94 Z1645 94),(R Z6016 u116 116),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2590 u82 82) u116 116),Z7006,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3661,(R Z7803 u104 104),(R Z352 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5108,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R Z6569 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,Z7142,Z2806,Z2806⟩⟩,⟨⟨Z586,Z3875,Z586,Z586⟩,⟨Z1246,Z5366,Z1246,Z1246⟩,⟨(R Z2194 u44 44),Z6759,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7268 u104 104) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4733 u8 8),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5596,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2409,Z6875,Z2409,Z2409⟩,⟨Z3205,Z7428,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,(R Z7742 u104 104),(R u65 Z129 65)⟩,⟨(R u18 Z887 18),Z4963,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6142 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2649,(R Z7023 u116 116),Z2649,Z2649⟩⟩,⟨⟨Z406,Z3721,(R (R Z7821 u44 44) u108 108),Z406⟩,⟨(R u94 Z1136 94),Z5159,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1970 37),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,Z7158,Z2847,Z2847⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4035 u8 8) u56 56),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1307,(R Z5408 u56 56),Z1307,Z1307⟩,⟨(R u101 Z2307 101),Z6778,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7298,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z749,(R Z4784 u8 8),Z749,Z749⟩,⟨(R u94 Z1538 94),Z5737,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2432,Z6908,Z2432,Z2432⟩,⟨Z3262,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3313,Z7482,(R u1 Z15 1)⟩,⟨Z775,(R Z4857 u8 8),Z775,Z775⟩,⟨(R u27 Z1566 27),Z5852,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,(R (R Z6939 u44 44) u108 108),Z2477,Z2477⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3570,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z973 91),(R Z5053 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1819 36),Z6310,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7065,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z489,Z3799,Z7841,Z489⟩,⟨(R u85 Z1188 85),Z5253,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2106 121),Z6654,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2924 57),Z7192,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4172,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1390 91),Z5494,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z6843,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7363 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z7658,(R u1 Z37 1)⟩,⟨(R Z803 u8 8),(R (R Z4900 u8 8) u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1623,Z5982,Z1623,Z1623⟩,⟨Z2547,(R (R Z6994 u44 44) u108 108),Z2547,Z2547⟩⟩,⟨⟨(R Z322 u8 8),Z3619,(R Z7787 u116 116),(R Z322 u8 8)⟩,⟨(R Z1036 u82 82),Z5079,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1882 37),(R Z6537 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2784,(R Z7129 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1228,(R Z5323 u56 56),Z1228,Z1228⟩,⟨Z2161,Z6742,Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z7251,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z701,Z4424,Z701,Z701⟩,⟨(R u91 Z1425 91),Z5535,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2385,(R Z6862 u104 104),Z2385,Z2385⟩,⟨(R u94 Z3193 94),(R (R Z7382 u44 44) u108 108),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z88,Z3432,Z7676,Z88⟩,⟨Z822,Z4925,Z822,Z822⟩,⟨Z1649,Z6066,Z1649,Z1649⟩,⟨Z2594,(R Z7011 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z384,Z3668,(R Z7807 u104 104),Z384⟩,⟨Z1095,Z5115,Z1095,Z1095⟩,⟨(R u101 Z1937 101),(R (R Z6573 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2824,(R Z7146 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z590 u44 44),Z3881,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1250,Z5383,Z1250,Z1250⟩,⟨(R Z2217 u108 108),Z6763,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4744 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u85 Z1488 85),(R Z5649 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2415,(R Z6879 u116 116),Z2415,Z2415⟩,⟨Z3220,Z7432,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3475,(R Z7746 u104 104),(R u36 Z161 36)⟩,⟨(R u18 Z901 18),Z4979,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1755,(R Z6202 u104 104),Z1755,Z1755⟩,⟨Z2656,(R Z7027 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z434 65),Z3745,(R (R Z7825 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1154,(R Z5174 u56 56),Z1154,Z1154⟩,⟨(R u37 Z1974 37),(R Z6609 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,Z7162,Z2854,Z2854⟩⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,⟨(R u94 Z1352 94),(R Z5414 u56 56),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u101 Z2316 101),Z6787,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3076 u44 44),Z7334,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z754,(R Z4798 u8 8),Z754,Z754⟩,⟨(R u94 Z1542 94),(R Z5748 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2437,Z6912,Z2437,Z2437⟩,⟨Z3267,(R Z7465 u104 104),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z7486,(R u65 Z19 65)⟩,⟨Z780,(R Z4876 u8 8),Z780,Z780⟩,⟨(R u91 Z1584 91),(R Z5858 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6943,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3577,(R Z7773 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z982 91),Z5059,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1825 36),(R (R Z6322 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7075 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z500,Z3814,Z7846,Z500⟩,⟨Z1194,(R Z5294 u56 56),Z1194,Z1194⟩,⟨Z2122,Z6713,Z2122,Z2122⟩,⟨(R u121 Z2930 121),Z7196,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z673,Z4204,Z673,Z673⟩,⟨(R u27 Z1395 27),(R Z5503 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,(R Z6848 u104 104),Z2362,Z2362⟩,⟨(R u121 Z3144 121),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3380,(R (R Z7663 u104 104) u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨Z808,Z4904,Z808,Z808⟩,⟨(R Z1632 u30 30),(R Z5997 u104 104),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u18 Z2557 18),Z6998,(R u18 Z2557 18),(R u18 Z2557 18)⟩⟩,⟨⟨Z331,Z3635,Z7794,Z331⟩,⟨(R Z1040 u116 116),Z5087,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1889 101),(R (R Z6541 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2796,Z7134,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1234,Z5333,Z1234,Z1234⟩,⟨(R Z2165 u108 108),Z6747,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2946,(R Z7257 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u94 Z705 94),Z4596,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1429 91),Z5564,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2394,(R (R Z6866 u44 44) u108 108),Z2394,Z2394⟩,⟨(R u94 Z3197 94),(R Z7388 u116 116),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,(R Z7733 u104 104),(R u1 Z101 1)⟩,⟨Z827,Z4940,Z827,Z827⟩,⟨Z1659,(R (R Z6073 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2632,(R Z7015 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z391,Z3692,(R Z7811 u104 104),Z391⟩,⟨(R u18 Z1114 18),Z5130,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1941 101),Z6578,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2831 u56 56),(R Z7150 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z596,Z3886,Z596,Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5397,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,Z6770,Z2276,Z2276⟩,⟨(R u121 Z2982 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z728,(R Z4757 u8 8),Z728,Z728⟩,⟨(R u94 Z1530 94),(R Z5689 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2420,Z6892,Z2420,Z2420⟩,⟨Z3245,Z7447,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z178,Z3536,(R (R (R Z7750 u44 44) u108 108) u116 116),Z178⟩,⟨(R u18 Z908 18),Z4995,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R Z1761 u100 100),Z6254,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2663 36),Z7034,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3752,(R (R (R Z7829 u44 44) u108 108) u116 116),(R u65 Z450 65)⟩,⟨Z1168,(R Z5188 u56 56),Z1168,Z1168⟩,⟨(R u101 Z1998 101),(R (R Z6616 u104 104) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R Z7169 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z640,Z4124,Z640,Z640⟩,⟨(R u27 Z1377 27),(R Z5439 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,Z6791,Z2325,Z2325⟩,⟨(R Z3101 u108 108),Z7338,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z759,(R Z4808 u8 8),Z759,Z759⟩,⟨(R u94 Z1547 94),Z5752,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2444,Z6922,Z2444,Z2444⟩,⟨Z3274,(R (R (R Z7470 u44 44) u108 108) u116 116),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,(R Z7475 u116 116),(R u1 Z5 1)⟩,⟨Z766,(R (R Z4822 u8 8) u56 56),Z766,Z766⟩,⟨Z1553,(R Z5843 u56 56),Z1553,Z1553⟩,⟨Z2455,Z6927,Z2455,Z2455⟩⟩,⟨⟨(R Z189 u100 100),Z3546,(R Z7755 u116 116),(R Z189 u100 100)⟩,⟨(R u27 Z951 27),Z5005,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1791,(R Z6263 u104 104),Z1791,Z1791⟩,⟨(R u37 Z2706 37),Z7056,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z473,Z3762,Z7834,Z473⟩,⟨(R u85 Z1177 85),Z5215,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2067 57),(R (R (R Z6637 u44 44) u108 108) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7180 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨(R u91 Z1382 91),Z5481,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,Z6823,Z2342,Z2342⟩,⟨(R u57 Z3111 57),(R (R Z7355 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,Z7647,(R u65 Z26 65)⟩,⟨Z789,(R Z4888 u8 8),Z789,Z789⟩,⟨(R u91 Z1592 91),(R Z5870 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R Z6974 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3595,(R (R (R Z7778 u44 44) u108 108) u116 116),(R Z294 u69 69)⟩,⟨(R u18 Z1001 18),Z5067,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u36 Z1837 36),(R Z6462 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2771,(R Z7110 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z508,Z3823,Z508,Z508⟩,⟨Z1206,(R Z5309 u56 56),Z1206,Z1206⟩,⟨(R Z2139 u44 44),Z6726,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2935 121),Z7233,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z682,Z4248,Z682,Z682⟩,⟨(R u27 Z1401 27),Z5509,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,Z6854,Z2376,Z2376⟩,⟨Z3172,(R Z7375 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,(R (R (R Z7669 u44 44) u108 108) u116 116),(R u65 Z62 65)⟩,⟨Z814,Z4913,Z814,Z814⟩,⟨Z1642,(R (R Z6004 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2584,Z7003,Z2584,Z2584⟩⟩,⟨⟨(R Z348 u69 69),Z3652,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z348 u69 69)⟩,⟨(R u85 Z1073 85),Z5102,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1895 101),(R Z6554 u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2803,Z7139,Z2803,Z2803⟩⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨Z1242,Z5356,Z1242,Z1242⟩,⟨Z2170,(R Z6756 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z710,Z4664,Z710,Z710⟩,⟨(R Z1470 u30 30),Z5591,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2405,Z6872,Z2405,Z2405⟩,⟨(R u94 Z3202 94),Z7424,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3449,Z7739,(R u65 Z125 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4950,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6138 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2644 u116 116),(R (R Z7020 u44 44) u108 108),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3713,(R (R Z7818 u44 44) u108 108),(R Z403 u104 104)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5136,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u37 Z1961 37),Z6600,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2841,(R (R Z7155 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z612,(R Z4023 u8 8),Z612,Z612⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5403,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2294 37),(R Z6775 u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7285,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z742,(R Z4777 u8 8),Z742,Z742⟩,⟨(R u94 Z1535 94),(R Z5734 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2429,Z6901,Z2429,Z2429⟩,⟨Z3258,Z7452,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3303,(R Z7479 u116 116),(R u1 Z9 1)⟩,⟨Z772,(R Z4853 u8 8),Z772,Z772⟩,⟨(R u27 Z1560 27),(R Z5849 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,Z6936,Z2464,Z2464⟩⟩,⟨⟨(R Z193 u100 100),Z3564,(R Z7764 u116 116),(R Z193 u100 100)⟩,⟨(R u91 Z967 91),Z5041,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1814 u100 100),Z6270,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u101 Z2729 101),(R (R Z7061 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z481,Z3791,(R Z7838 u116 116),Z481⟩,⟨Z1183,(R Z5231 u56 56),Z1183,Z1183⟩,⟨(R u121 Z2096 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7184 u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z665 u69 69),Z4160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1387 91),Z5489,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),(R Z6840 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3123 57),Z7360,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R Z7652 u104 104),(R u65 Z33 65)⟩,⟨(R Z798 u8 8),(R (R Z4894 u8 8) u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u121 Z2529 121),Z6980,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3615,(R Z7783 u116 116),(R Z298 u69 69)⟩,⟨Z1008,Z5075,Z1008,Z1008⟩,⟨(R u37 Z1879 37),Z6482,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R Z7114 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3835,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5320,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2150,Z6731,Z2150,Z2150⟩,⟨(R u121 Z2939 121),Z7248,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z698,(R Z4299 u56 56),Z698,Z698⟩,⟨(R u91 Z1422 91),Z5527,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,(R (R Z6859 u104 104) u116 116),Z2380,Z2380⟩,⟨(R Z3183 u30 30),(R (R (R Z7379 u44 44) u108 108) u116 116),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3415,Z7673,(R u65 Z68 65)⟩,⟨Z818,Z4918,Z818,Z818⟩,⟨(R u94 Z1646 94),Z6054,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2591 u82 82) u116 116),Z7007,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨Z380,Z3663,(R (R Z7804 u104 104) u116 116),Z380⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5110,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z6570 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2817,Z7143,Z2817,Z2817⟩⟩,⟨⟨(R Z587 u44 44),Z3876,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1247,(R Z5369 u56 56),Z1247,Z1247⟩,⟨(R Z2195 u44 44),(R Z6760 u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2975 121),(R Z7269 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4734 u8 8),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5603,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2411,Z6876,Z2411,Z2411⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3469,(R Z7743 u104 104),(R u65 Z130 65)⟩,⟨(R u18 Z894 18),Z4964,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1712,(R Z6154 u116 116),Z1712,Z1712⟩,⟨(R u36 Z2650 36),Z7024,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u1 Z411 1),Z3722,(R (R Z7822 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1137,(R Z5161 u56 56),Z1137,Z1137⟩,⟨(R u37 Z1971 37),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R Z7159 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z616 u108 108),Z4052,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u18 Z1321 18),Z5409,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R u101 Z2310 101),Z6783,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,(R (R Z7300 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z751,(R Z4792 u8 8),Z751,Z751⟩,⟨(R u94 Z1539 94),(R Z5739 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2433,(R Z6909 u104 104),Z2433,Z2433⟩,⟨Z3263,(R Z7462 u104 104),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3314,(R Z7483 u116 116),(R u1 Z16 1)⟩,⟨Z776,(R Z4858 u8 8),Z776,Z776⟩,⟨(R u27 Z1570 27),(R Z5853 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6940,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z247,Z3572,(R Z7770 u104 104),Z247⟩,⟨(R u91 Z977 91),Z5054,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1821 36),Z6312,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u101 Z2738 101),Z7066,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z495,Z3810,Z7842,Z495⟩,⟨(R u85 Z1189 85),Z5255,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2109 121),(R Z6657 u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2925 57),Z7193,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4180,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),(R Z5495 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,(R Z6844 u116 116),Z2356,Z2356⟩,⟨(R u121 Z3138 121),Z7364,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3375,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨Z804,(R Z4901 u8 8),Z804,Z804⟩,⟨Z1626,Z5990,Z1626,Z1626⟩,⟨(R u18 Z2548 18),Z6995,(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨(R Z323 u8 8),Z3620,Z7789,(R Z323 u8 8)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5081,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1883 37),(R Z6538 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2792,(R (R Z7130 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z544 91),Z3858,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1231,Z5325,Z1231,Z1231⟩,⟨Z2162,Z6743,Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z7252,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z702,Z4460,Z702,Z702⟩,⟨(R u91 Z1426 91),Z5537,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z6863 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u94 Z3194 94),Z7383,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R Z7678 u116 116),(R u1 Z89 1)⟩,⟨Z823,(R Z4933 u56 56),Z823,Z823⟩,⟨Z1651,Z6068,Z1651,Z1651⟩,⟨Z2600,(R (R Z7012 u104 104) u116 116),Z2600,Z2600⟩⟩,⟨⟨Z385,Z3670,(R (R Z7808 u104 104) u116 116),Z385⟩,⟨(R u18 Z1107 18),Z5120,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1938 101),(R (R Z6574 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2827 u56 56),(R Z7147 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z591 u44 44),Z3882,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1251,(R Z5386 u56 56),Z1251,Z1251⟩,⟨(R Z2219 u108 108),Z6764,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z7274 u44 44) u108 108) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z719,(R (R Z4747 u8 8) u56 56),Z719,Z719⟩,⟨(R u85 Z1493 85),Z5682,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2416,Z6881,Z2416,Z2416⟩,⟨Z3233,Z7444,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3489,(R Z7747 u104 104),(R Z162 u8 8)⟩,⟨(R u18 Z904 18),Z4984,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1758,(R Z6204 u104 104),Z1758,Z1758⟩,⟨(R u36 Z2657 36),Z7028,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3746,(R (R Z7826 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1157,Z5177,Z1157,Z1157⟩,⟨(R u101 Z1995 101),(R Z6610 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R Z7163 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z628,Z4088,Z628,Z628⟩,⟨(R Z1357 u82 82),Z5417,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u101 Z2317 101),Z6788,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3091,(R Z7335 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z755,(R Z4802 u8 8),Z755,Z755⟩,⟨(R u94 Z1544 94),(R Z5749 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2438,(R Z6913 u116 116),Z2438,Z2438⟩,⟨Z3268,(R Z7467 u104 104),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7643,(R u65 Z21 65)⟩,⟨Z781,(R Z4883 u8 8),Z781,Z781⟩,⟨(R u91 Z1585 91),(R Z5863 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6944,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3579,(R Z7774 u104 104),(R Z272 u38 38)⟩,⟨Z985,Z5060,Z985,Z985⟩,⟨(R u36 Z1828 36),(R (R Z6323 u44 44) u108 108),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7078 u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,⟨Z1199,Z5295,Z1199,Z1199⟩,⟨Z2124,Z6716,Z2124,Z2124⟩,⟨(R u121 Z2931 121),Z7197,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z675,Z4208,Z675,Z675⟩,⟨(R u27 Z1397 27),(R Z5505 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,(R (R Z6849 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u121 Z3149 121),(R Z7371 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7664 u104 104),(R u1 Z42 1)⟩,⟨Z809,Z4907,Z809,Z809⟩,⟨(R u94 Z1635 94),(R Z5998 u104 104),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2558,Z6999,Z2558,Z2558⟩⟩,⟨⟨Z332,Z3637,Z7796,Z332⟩,⟨(R (R Z1041 u82 82) u116 116),Z5096,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1890 101),(R (R Z6542 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2797,Z7135,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z554 91),Z3862,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1235,Z5340,Z1235,Z1235⟩,⟨(R Z2166 u108 108),Z6748,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7258 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,Z4612,Z706,Z706⟩,⟨(R u91 Z1430 91),(R Z5568 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,(R (R Z6867 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3198,Z7389,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3441,(R (R Z7734 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z828,Z4941,Z828,Z828⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6074 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2636,(R (R Z7016 u44 44) u108 108),Z2636,Z2636⟩⟩,⟨⟨Z393,Z3694,(R (R Z7812 u104 104) u116 116),Z393⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5131,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R Z1957 u104 104),Z6582,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2834,(R Z7151 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z602,Z3906,Z602,Z602⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5398,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6771 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7278,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z729,(R Z4761 u8 8),Z729,Z729⟩,⟨(R u94 Z1531 94),Z5690,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2421,(R Z6893 u104 104),Z2421,Z2421⟩,⟨Z3246,Z7448,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z179,Z3539,(R (R Z7751 u44 44) u108 108),Z179⟩,⟨(R u18 Z909 18),Z4996,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R Z1762 u100 100),Z6256,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2667 36),Z7037,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z455,Z3754,(R (R Z7830 u44 44) u108 108),Z455⟩,⟨(R Z1170 u21 21),(R Z5189 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),(R (R Z6629 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2887,Z7170,Z2887,Z2887⟩⟩,⟨⟨Z642,Z4128,Z642,Z642⟩,⟨(R u91 Z1378 91),Z5461,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z6819,Z2329,Z2329⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7339 u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z760,(R (R Z4809 u8 8) u56 56),Z760,Z760⟩,⟨(R u94 Z1548 94),(R Z5813 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2445,Z6923,Z2445,Z2445⟩,⟨Z3276,(R (R Z7471 u44 44) u108 108),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3294,Z7476,(R u1 Z6 1)⟩,⟨Z768,(R (R Z4834 u8 8) u56 56),Z768,Z768⟩,⟨(R u27 Z1554 27),Z5846,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2457 u44 44),(R Z6928 u116 116),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R Z190 u100 100),Z3550,Z7757,(R Z190 u100 100)⟩,⟨(R u27 Z954 27),(R Z5038 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R Z6264 u104 104),Z1811,Z1811⟩,⟨(R u37 Z2708 37),Z7058,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z475,Z3763,Z7835,Z475⟩,⟨(R u85 Z1178 85),Z5216,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2083 57),(R (R (R Z6638 u44 44) u108 108) u116 116),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7181 u44 44) u108 108),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z648,Z4144,Z648,Z648⟩,⟨(R u91 Z1383 91),(R Z5484 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z6824,Z2345,Z2345⟩,⟨(R u57 Z3112 57),Z7356,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,(R Z7648 u116 116),(R u65 Z27 65)⟩,⟨Z790,(R (R Z4890 u8 8) u56 56),Z790,Z790⟩,⟨(R u91 Z1596 91),(R Z5871 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3596,(R (R Z7779 u44 44) u108 108),(R Z295 u69 69)⟩,⟨(R u18 Z1002 18),Z5068,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z6464 u104 104),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7111 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z509,Z3824,Z509,Z509⟩,⟨Z1212,Z5313,Z1212,Z1212⟩,⟨(R Z2140 u44 44),(R Z6727 u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2936 121),(R Z7234 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z684,Z4256,Z684,Z684⟩,⟨(R u27 Z1402 27),Z5513,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2377,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2377,Z2377⟩,⟨Z3175,(R Z7376 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,(R (R Z7670 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z815,Z4914,Z815,Z815⟩,⟨(R u94 Z1643 94),Z6006,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2588 u116 116),Z7004,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3654,(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z349 u69 69)⟩,⟨(R u85 Z1079 85),Z5103,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1896 101),Z6558,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,Z7140,Z2804,Z2804⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨Z1243,Z5358,Z1243,Z1243⟩,⟨Z2181,(R (R Z6757 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u57 Z2953 57),(R Z7266 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4668,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5593,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2406,Z6873,Z2406,Z2406⟩,⟨(R u94 Z3203 94),(R Z7426 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7740,(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4959,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6139 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2645 u116 116),(R (R Z7021 u44 44) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3716,(R (R (R Z7819 u44 44) u108 108) u116 116),(R Z404 u104 104)⟩,⟨(R u85 Z1131 85),Z5141,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1962 37),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2842,(R (R Z7156 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R Z613 u108 108),(R Z4028 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5404 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),Z6776,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7288 u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z744,(R Z4778 u8 8),Z744,Z744⟩,⟨(R u94 Z1536 94),Z5735,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2430,Z6902,Z2430,Z2430⟩,⟨Z3259,(R Z7453 u104 104),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3311,Z7480,(R u1 Z10 1)⟩,⟨Z773,(R (R Z4855 u8 8) u56 56),Z773,Z773⟩,⟨(R u27 Z1564 27),Z5850,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2465,Z6937,Z2465,Z2465⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3566,(R Z7765 u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z970 91),(R Z5051 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1815 u100 100),(R Z6280 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u101 Z2732 101),Z7063,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z484,Z3792,(R Z7839 u116 116),Z484⟩,⟨Z1184,Z5235,Z1184,Z1184⟩,⟨(R u121 Z2100 121),(R (R Z6646 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2917 57),Z7186,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4164,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1388 91),(R Z5490 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R (R Z6841 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),Z7361,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R Z7653 u44 44) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z799 u8 8),(R (R Z4898 u8 8) u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1614,Z5962,Z1614,Z1614⟩,⟨Z2537,Z6992,Z2537,Z2537⟩⟩,⟨⟨Z300,Z3616,Z7785,Z300⟩,⟨Z1021,Z5076,Z1021,Z1021⟩,⟨(R u37 Z1880 37),Z6534,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7116,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3837,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5321,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2152,Z6738,Z2152,Z2152⟩,⟨(R u121 Z2940 121),(R Z7249 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z699,Z4308,Z699,Z699⟩,⟨(R u91 Z1423 91),Z5529,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,(R Z6860 u104 104),Z2381,Z2381⟩,⟨(R u94 Z3188 94),(R (R Z7380 u44 44) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R Z7674 u116 116),(R u65 Z70 65)⟩,⟨Z820,Z4919,Z820,Z820⟩,⟨(R u94 Z1647 94),Z6062,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2592 u82 82),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z381,Z3665,(R Z7805 u104 104),Z381⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5111 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6571 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2819,Z7144,Z2819,Z2819⟩⟩,⟨⟨(R Z588 u44 44),Z3879,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1248,Z5371,Z1248,Z1248⟩,⟨Z2207,Z6761,Z2207,Z2207⟩,⟨(R u121 Z2976 121),(R Z7270 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z715,(R Z4735 u8 8),Z715,Z715⟩,⟨(R u94 Z1483 94),(R Z5634 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2412,Z6877,Z2412,Z2412⟩,⟨Z3214,(R Z7430 u116 116),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z139,Z3470,(R (R Z7744 u104 104) u116 116),Z139⟩,⟨(R u18 Z898 18),Z4967,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u36 Z1726 36),Z6170,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2651,Z7025,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z415 1),Z3742,(R (R (R Z7823 u44 44) u108 108) u116 116),(R u1 Z415 1)⟩,⟨(R u94 Z1141 94),Z5167,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1972 37),(R Z6606 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2852,Z7160,Z2852,Z2852⟩⟩,⟨⟨(R Z617 u108 108),Z4056,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1330 u30 30),(R Z5412 u56 56),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2311 101),(R Z6785 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,Z7301,Z3074,Z3074⟩⟩,⟨⟨Z752,(R Z4793 u8 8),Z752,Z752⟩,⟨(R u94 Z1540 94),(R Z5743 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2434,(R (R Z6910 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3264,(R Z7463 u104 104),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3315,(R Z7484 u116 116),(R u1 Z17 1)⟩,⟨Z777,(R Z4870 u8 8),Z777,Z777⟩,⟨(R u27 Z1571 27),Z5854,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6941,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3574,(R Z7771 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z979 91),Z5055,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1822 36),(R Z6318 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u101 Z2740 101),Z7072,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z498,Z3811,(R Z7844 u116 116),Z498⟩,⟨(R u85 Z1190 85),Z5256,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,(R Z6660 u116 116),Z2112,Z2112⟩,⟨(R u57 Z2928 57),(R Z7194 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R u91 Z1393 91),(R Z5499 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,Z6846,Z2358,Z2358⟩,⟨(R u121 Z3142 121),(R Z7366 u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,(R Z7661 u104 104),(R u1 Z39 1)⟩,⟨Z805,(R Z4902 u8 8),Z805,Z805⟩,⟨(R Z1629 u30 30),Z5994,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2553,Z6996,Z2553,Z2553⟩⟩,⟨⟨(R Z324 u8 8),Z3632,(R Z7792 u116 116),(R Z324 u8 8)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z5084 u56 56),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1885 37),(R Z6539 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,Z7132,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z546 91),Z3859,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1232,Z5326,Z1232,Z1232⟩,⟨Z2163,(R Z6744 u116 116),Z2163,Z2163⟩,⟨(R u121 Z2944 121),(R Z7253 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4496,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1427 91),(R Z5555 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R (R Z6864 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3195,(R Z7384 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3434,Z7680,(R u1 Z99 1)⟩,⟨Z824,Z4937,Z824,Z824⟩,⟨Z1652,(R Z6070 u104 104),Z1652,Z1652⟩,⟨Z2616,(R Z7013 u104 104),Z2616,Z2616⟩⟩,⟨⟨Z387,Z3689,(R Z7809 u104 104),Z387⟩,⟨(R u18 Z1108 18),Z5122,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1939 101),(R (R Z6575 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2829 u56 56),(R (R Z7148 u104 104) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z592,Z3883,Z592,Z592⟩,⟨Z1252,Z5388,Z1252,Z1252⟩,⟨(R Z2220 u108 108),Z6767,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,(R Z4751 u8 8),Z724,Z724⟩,⟨(R u94 Z1528 94),Z5684,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2417,Z6889,Z2417,Z2417⟩,⟨Z3234,(R Z7445 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z172,Z3491,(R (R Z7748 u44 44) u108 108),Z172⟩,⟨(R u18 Z905 18),Z4988,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R Z1759 u100 100),(R (R Z6206 u44 44) u108 108),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u36 Z2661 36),Z7029,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,(R (R (R Z7827 u44 44) u108 108) u116 116),(R u65 Z441 65)⟩,⟨Z1158,Z5185,Z1158,Z1158⟩,⟨(R u101 Z1996 101),(R Z6611 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,Z7165,Z2856,Z2856⟩⟩,⟨⟨Z630,Z4096,Z630,Z630⟩,⟨(R u27 Z1363 27),Z5422,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2320 101),(R Z6789 u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7336 u44 44) u108 108),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z757,(R Z4806 u8 8),Z757,Z757⟩,⟨(R u94 Z1545 94),Z5750,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2439,Z6917,Z2439,Z2439⟩,⟨Z3270,(R (R Z7468 u44 44) u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7644 u104 104),(R u65 Z22 65)⟩,⟨Z783,(R Z4884 u8 8),Z783,Z783⟩,⟨(R u91 Z1586 91),(R Z5864 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,Z6945,Z2488,Z2488⟩⟩,⟨⟨Z287,Z3589,(R Z7775 u104 104),Z287⟩,⟨Z989,Z5061,Z989,Z989⟩,⟨(R u36 Z1830 36),Z6454,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2753,Z7079,Z2753,Z2753⟩⟩,⟨⟨Z505,Z3817,Z505,Z505⟩,⟨Z1201,Z5296,Z1201,Z1201⟩,⟨Z2126,Z6719,Z2126,Z2126⟩,⟨(R u121 Z2932 121),(R Z7198 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z676,Z4220,Z676,Z676⟩,⟨(R u27 Z1398 27),Z5506,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z6850,Z2368,Z2368⟩,⟨(R u121 Z3150 121),(R Z7372 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3384,(R Z7665 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨Z810,Z4908,Z810,Z810⟩,⟨(R u94 Z1636 94),(R Z5999 u104 104),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u18 Z2559 18),Z7000,(R u18 Z2559 18),(R u18 Z2559 18)⟩⟩,⟨⟨Z334,Z3639,(R (R (R Z7797 u44 44) u104 104) u108 108),Z334⟩,⟨(R u85 Z1069 85),Z5097,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1891 101),(R (R Z6543 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2800,Z7136,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z555 91),Z3863,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z5345,Z1236,Z1236⟩,⟨(R Z2167 u108 108),Z6749,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2948 57),Z7259,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4640,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1447,Z5569,Z1447,Z1447⟩,⟨Z2401,(R (R Z6868 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u94 Z3199 94),Z7390,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3443,Z7735,(R u65 Z116 65)⟩,⟨Z829,Z4945,Z829,Z829⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6086 u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,(R (R Z7017 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨Z396,Z3696,(R (R Z7813 u104 104) u116 116),Z396⟩,⟨(R u85 Z1124 85),Z5132,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1958,(R Z6586 u116 116),Z1958,Z1958⟩,⟨Z2837,(R (R Z7152 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z603,(R Z3984 u8 8),Z603,Z603⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5399 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6772 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7279 u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z731,(R Z4762 u8 8),Z731,Z731⟩,⟨(R u94 Z1532 94),Z5699,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2424,(R (R Z6894 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3247,(R Z7449 u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z181,Z3540,(R (R Z7752 u44 44) u108 108),Z181⟩,⟨Z936,Z4997,Z936,Z936⟩,⟨Z1763,Z6257,Z1763,Z1763⟩,⟨(R Z2669 u56 56),(R Z7045 u104 104),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨Z459,Z3756,(R (R Z7831 u44 44) u108 108),Z459⟩,⟨(R Z1174 u21 21),Z5196,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2000 101),(R (R Z6630 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2889,Z7173,Z2889,Z2889⟩⟩,⟨⟨Z643,Z4133,Z643,Z643⟩,⟨(R u91 Z1379 91),Z5462,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,Z6820,Z2332,Z2332⟩,⟨(R (R Z3103 u108 108) u116 116),Z7341,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z761,(R Z4812 u8 8),Z761,Z761⟩,⟨(R u94 Z1549 94),Z5829,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2449,(R Z6924 u104 104),Z2449,Z2449⟩,⟨Z3277,(R (R Z7472 u44 44) u108 108),Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36649 ok36649)

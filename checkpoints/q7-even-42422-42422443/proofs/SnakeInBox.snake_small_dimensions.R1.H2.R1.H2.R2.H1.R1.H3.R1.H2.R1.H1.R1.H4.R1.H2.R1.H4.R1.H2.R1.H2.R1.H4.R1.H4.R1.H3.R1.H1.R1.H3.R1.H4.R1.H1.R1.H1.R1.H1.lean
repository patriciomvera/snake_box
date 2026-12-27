import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s39680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 8707908146763358076998) (lf 57349)) (node (lf 15503532199) (lf 126456924340326) (lf 15503532199) (lf 15503532199)) (node (lf 9298010295745849426076) (lf 990890334245060628) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16712016101) (lf 6936642382528994508814) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268778629) (lf 3293515) (lf 10268778629) (lf 10268778629)) (node (lf 12684992653) (lf 7084324429206577840156) (lf 12684992653) (lf 12684992653)) (node (lf 1630345) (lf 846773490995847216) (lf 1630345) (lf 1630345)) (node (lf 70926084202545) (lf 8781650056275731136526) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 837761897184313384) (lf 434227) (lf 434227)) (node (lf 66526426882073) (lf 84671522357256) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122649) (lf 120957285662756) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 121506572181645) (lf 878300894926897196) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526425) (lf 1026937270790029396) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 9395798028) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 792723700276658212) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597573) (lf 3408169) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 8412471985918548705304) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819325103) (lf 11812134960) (lf 12819325103) (lf 12819325103)) (node (lf 1925347) (lf 96766553096206) (lf 1925347) (lf 1925347))) (node (node (lf 3154370575) (lf 3244383) (lf 3154370575) (lf 3154370575)) (node (lf 11142112670088899641358) (lf 6862999529118679597084) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6241755205) (lf 16576610372) (lf 6241755205) (lf 6241755205)) (node (lf 2023669) (lf 129752305074196) (lf 2023669) (lf 2023669))) (node (node (lf 84628054252196339615170568) (lf 878307490654584856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103915996881045) (lf 1134999473396514856) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070931) (lf 738665111585325064) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 12617023548) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218076303) (lf 107214061568046) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 1117019159479058534) (lf 1548349) (lf 1548349)) (node (lf 134706081112293) (lf 9445471633052583362572) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 8707908128071660404772) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 9298023787849274884120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744817) (lf 14764703795) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127639725) (lf 8707601871202370748430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 9150539909450900865052) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 127555362160728) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1044916484390289428) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897410068490) (lf 1026927927893983260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 8486529189186280128556) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853205) (lf 9445795890026731372552) (lf 14832853205) (lf 14832853205)) (node (lf 70926889492573) (lf 17180917828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 55528894275619) (lf 1035935129162006586) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311901) (lf 891787497708085256) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777123) (lf 999876089398984716) (lf 131407277777123) (lf 131407277777123)) (node (lf 17249050817) (lf 1062946276331159600) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 8412426952121298173980) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 15973376110) (lf 1728707) (lf 1728707)) (node (lf 110621361578709332567638062) (lf 1044913185855406094) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516071190675) (lf 3539313) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703085) (lf 9150449838557864919070) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269653364884) (lf 1112519965414375528) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 122056126218266) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069845) (lf 1144021518340046878) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515577) (lf 9298023806540972556346) (lf 1515577) (lf 1515577)) (node (lf 14967070879) (lf 666609716570521612) (lf 14967070879) (lf 14967070879)) (node (lf 141304224719085) (lf 129757136912476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413499013) (lf 116561319690324) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100906021037) (lf 1153057303689166860) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 8560280119092047478796) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195149) (lf 1153030364848504900) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548869) (lf 3490073) (lf 8707908158857985982556) (lf 548869)) (node (lf 15503581351) (lf 136352529055856) (lf 15503581351) (lf 15503581351)) (node (lf 4362592303) (lf 12013748250) (lf 4362592303) (lf 4362592303)) (node (lf 1117020816129425576) (lf 8117234003248553295886) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 9150359765465805717532) (lf 97318390243469) (lf 97318390243469)) (node (lf 745549) (lf 1112511165563125808) (lf 745549) (lf 745549)) (node (lf 70926084153393) (lf 6936669407425293664276) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 8412580081105698816040) (lf 1482931) (lf 1482931)) (node (lf 1549304248486510616) (lf 103363220307976) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 113643749955258445950943320) (lf 130852890460196) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 990878240020267148) (lf 1026927928967725100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16711622809) (lf 1135023662652325972) (lf 16711622809) (lf 16711622809)) (node (lf 59930430971973) (lf 122055186694156) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457138711704186634616894) (lf 8781442902787499622436) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 7822194189957278826520) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325167) (lf 12617441340) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478765) (lf 9530179598) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11678113926) (lf 3514795) (lf 11678113926) (lf 11678113926)) (node (lf 11879702695) (lf 8412553052910864777244) (lf 11879702695) (lf 11879702695)) (node (lf 6241755149) (lf 127555362160708) (lf 6241755149) (lf 6241755149)) (node (lf 2007219) (lf 738671707312914452) (lf 2007219) (lf 2007219))) (node (node (lf 828746454143238280) (lf 107212585173016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6936804533563976614036) (lf 9297969755648862617644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846119067) (lf 8560081958509419560968) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 122058407919676) (lf 16980599019) (lf 16980599019))) (node (node (lf 999886538786652302) (lf 878304193998700596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723839311931) (lf 1144052852273938544) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611234) (lf 792710506137124876) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590897) (lf 8707709976285125509168) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 15772016813) (lf 9150539907251877609496) (lf 15772016813) (lf 15772016813)) (node (lf 869299194305118384) (lf 14898937907) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 138554371817644) (lf 8117360104038119899150) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9298185919634883772444) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 130853897093208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8707754996888236507156) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073885339) (lf 1135014318951071772) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515671) (lf 1116987273641852972) (lf 1515671) (lf 1515671)) (node (lf 16980353237) (lf 6493893502061884063756) (lf 16980353237) (lf 16980353237)) (node (lf 68726792364093) (lf 127556637229126) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894341157) (lf 1144021520219095098) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570745373) (lf 1112516660436992008) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 1152998479011282956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195139) (lf 8781641067768174051376) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 6420223628153316507676) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953940561512599404548) (lf 17181335680) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140203773485231) (lf 8117459183229922230286) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190661) (lf 3539315) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583834161) (lf 6641602578033813061672) (lf 7583834161) (lf 7583834161)) (node (lf 52232775721031) (lf 6493884492663606050824) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443416757) (lf 140747824168986) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537050976269) (lf 878300894658461736) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639541) (lf 9371900858127027437632) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 9445399575458545303564) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 129757271130206) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526040113757855906) (lf 1026938375871692886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472885) (lf 16577052686) (lf 139101174472885) (lf 139101174472885)) (node (lf 66528037642281) (lf 8560289126291302236172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 129749620555844) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3293467) (lf 8707908159957497610334) (lf 286731)) (node (lf 26940786647049) (lf 1144050657881211000) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228341791) (lf 98416626008090) (lf 4228341791) (lf 4228341791)) (node (lf 8255299691) (lf 9445399576558056931342) (lf 8255299691) (lf 8255299691))) (node (node (lf 3020136461) (lf 3277145) (lf 3020136461) (lf 3020136461)) (node (lf 130304007577741) (lf 7822203199355556839452) (lf 130304007577741) (lf 130304007577741)) (node (lf 876623) (lf 891816085010481203) (lf 876623) (lf 876623)) (node (lf 13577380161132188991536) (lf 96766955749396) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 954855487496159272) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 120955406614536) (lf 6241869907) (lf 6241869907)) (node (lf 141303956283625) (lf 108863462883376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 1035945569556414550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280644) (lf 140746884644876) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099734106334) (lf 990882084149559332) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 7084360455804573614104) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806208975238779568176) (lf 974916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 68726792429613) (lf 129751902421006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3288457229) (lf 3539301) (lf 3288457229) (lf 3288457229)) (node (lf 97318524477583) (lf 7822284264148849655836) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 130853897093188) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 8781388850795878055956) (lf 2023603) (lf 2023603))) (node (node (lf 101165338640520) (lf 878294296783290396) (lf 101165338640520) (lf 101165338640520)) (node (lf 9002857884217955877012) (lf 864785693971841068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605853) (lf 1044909887320522760) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816731) (lf 140750105870396) (lf 17114816731) (lf 17114816731))) (node (node (lf 1335331) (lf 1035935128759353396) (lf 1335331) (lf 1335331)) (node (lf 33539064438813) (lf 135805524607027) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008066820260004) (lf 8707655913298387664908) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 14167680482238152966208) (lf 1044931877553078320) (lf 14167680482238152966208) (lf 14167680482238152966208)))) (node (node (node (lf 11074183301) (lf 3309885) (lf 11074183301) (lf 11074183301)) (node (lf 15772115119) (lf 9371909843336049639448) (lf 15772115119) (lf 15772115119)) (node (lf 1153027620231119024) (lf 15570722920) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856929895) (lf 8781442890692871716878) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 1116978477548830748) (lf 3288719401) (lf 3288719401)) (node (lf 48933972254741) (lf 1062970470351863900) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 8707854076080038838292) (lf 7852564565) (lf 7852564565))) (node (node (lf 837756402579759250) (lf 878300893987373086) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466519) (lf 9372062976718496792620) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 8559928838321111941132) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 14764703832) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 1035935129564659776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187765) (lf 9396215820) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870068535266164902) (lf 8560181039900245147660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 8781695110963702595632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 8486258964412544385052) (lf 59927477723149) (lf 59927477723149)) (node (lf 12027736550504854511682) (lf 98417297096740) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139654017663150) (lf 1044913185855569934) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 6862972514117985091624) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 78074452492296) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 846761396904886298) (lf 1040503) (lf 1040503))) (node (node (lf 10478164998020038557708) (lf 963877533915988008) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 3825541145) (lf 1116998268758130752) (lf 3825541145) (lf 3825541145)) (node (lf 17248805085) (lf 693631312992616460) (lf 17248805085) (lf 17248805085)) (node (lf 139104664395965) (lf 130857453863016) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113757855876) (lf 1117010368419266646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103915996946589) (lf 1044933529370951694) (lf 103915996946589) (lf 103915996946589)) (node (lf 13282196226605860044840) (lf 8781695091172493295628) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440913) (lf 1062970465587003460) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582308) (lf 6346391613663047041048) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12953575611) (lf 12013830180) (lf 12953575611) (lf 12953575611)) (node (lf 1941739) (lf 7305604285601620901902) (lf 1941739) (lf 1941739))) (node (node (lf 11543879812) (lf 3293533) (lf 11543879812) (lf 11543879812)) (node (lf 130304812884109) (lf 783712104586002460) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 1112519962461585468) (lf 1794243) (lf 1794243)) (node (lf 958515) (lf 9932832788) (lf 958515) (lf 958515))) (node (node (lf 48929945346057) (lf 878296495538143256) (lf 48929945346057) (lf 48929945346057)) (node (lf 93091568007182266614972436) (lf 9150611973642008690728) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967087323) (lf 130851011411976) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 127555160834096) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52231030431759) (lf 954870335063883822) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001394393243) (lf 9150621013826612281444) (lf 138001394393243) (lf 138001394393243)) (node (lf 107598678076773038304034852) (lf 738667310608580620) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 9408965512754617893054) (lf 990882084149723172) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 9297969744653746339864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11806492703664705568816) (lf 16577511494) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 110016824881924623630434348) (lf 738668408778031118) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 149536802701320) (lf 3178857) (lf 149536802701320) (lf 149536802701320)) (node (lf 131403519221903) (lf 9371810766343270563868) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 1044943972181000243) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 846758099712180244) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 878304192388087836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 417815) (lf 8412670155297269645356) (lf 417815) (lf 417815)) (node (lf 12839492372788973043740) (lf 990866690986934280) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 14898937924) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368227) (lf 1144021519816441908) (lf 1368227) (lf 1368227)) (node (lf 35738221977629) (lf 16577003528) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029942616103) (lf 8560136003903971360780) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304358969537) (lf 891809489148756016) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 128655344107682) (lf 1116976278525575192) (lf 128655344107682) (lf 128655344107682)) (node (lf 581699) (lf 15839158380) (lf 581699) (lf 581699)) (node (lf 69826438324327) (lf 8560136005003482988558) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980840614172431630340) (lf 3375473) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288703017) (lf 9372062967922403770396) (lf 3288703017) (lf 3288703017)) (node (lf 134705007206549) (lf 1153057309057876060) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 10335322138) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983952621714) (lf 1035935127282958366) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1368215) (lf 9297996781644673400884) (lf 1368215) (lf 1368215)) (node (lf 12913288357382577569822) (lf 81373255860236) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304224768189) (lf 15972810840) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125906229436579) (lf 1144021520621748288) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665325) (lf 135799081828364) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500755045) (lf 1044912086343942156) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260681) (lf 1044938474622844988) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92919001325703) (lf 3162443) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906250925) (lf 9371702679952213475356) (lf 15906250925) (lf 15906250925)) (node (lf 15503777927) (lf 990882084149420068) (lf 15503777927) (lf 15503777927)) (node (lf 70926084202605) (lf 8781641049076476379150) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961004) (lf 9297942731852075089960) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108003719927611542) (lf 6936642379230459625480) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089207) (lf 103365099356196) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186381) (lf 1116999921246863400) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 9372062987713613070400) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 9445426597056309575692) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345000124) (lf 140753461313646) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912598055) (lf 125357412712548) (lf 6912598055) (lf 6912598055)) (node (lf 7084401006900703232156) (lf 16577101844) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608659625) (lf 9445804899425009385484) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227925) (lf 1071986461069115460) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 1062970465587003480) (lf 90117)) (node (lf 11745419427) (lf 1117019164512288870) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808193998979228) (lf 1044933529773604884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835899561) (lf 666610814739972110) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342520453) (lf 3342667) (lf 11342520453) (lf 11342520453)) (node (lf 15906349229) (lf 7822194192156302082076) (lf 15906349229) (lf 15906349229)) (node (lf 1908873) (lf 98418102403120) (lf 1908873) (lf 1908873)) (node (lf 70926084186217) (lf 9445732842930482954254) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 9297996775047603634216) (lf 483379) (lf 483379)) (node (lf 66526426865689) (lf 6493947543058389352456) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528306077785) (lf 122056797306916) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730837) (lf 878307491996762156) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711688377) (lf 9150611997831264501844) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 108861046964236) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 8117360116132747804708) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 8486258962213521129496) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819325087) (lf 16577331248) (lf 12819325087) (lf 12819325087)) (node (lf 2056427) (lf 103363622961166) (lf 2056427) (lf 2056427))) (node (node (lf 81605370723245044522893318) (lf 3277151) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11142328850567662002214) (lf 7084360458003596869660) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315497029) (lf 120958292295748) (lf 7315497029) (lf 7315497029)) (node (lf 2056437) (lf 130851816718356) (lf 2056437) (lf 2056437))) (node (node (lf 10330573028832560988168) (lf 963877532842246168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 134702859460773) (lf 1144006672785473576) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846151899) (lf 8117306057544056471560) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 108864268189756) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 1116999921649516590) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026805) (lf 1144040757645934694) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132901) (lf 6936768482219049484300) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808625) (lf 8781713118765142343716) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 7896161310237346398232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 14765416540) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104127590573) (lf 792711604306575374) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 3195245) (lf 14161207443) (lf 14161207443)) (node (lf 16040452239) (lf 9298113862040845713436) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 135805256138840) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 1062930883168206868) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421711769747) (lf 1035935127148740636) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515699) (lf 1026915280557473836) (lf 1515699) (lf 1515699)) (node (lf 16980353243) (lf 5460875833932270125068) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492541) (lf 13288276038) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29140078370853) (lf 107214866874426) (lf 29140078370853) (lf 29140078370853)) (node (lf 33538661785629) (lf 98415418212360) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608643239) (lf 1044912086343778316) (lf 128108608643239) (lf 128108608643239)) (node (lf 17249018049) (lf 8191345257408394657840) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 711654510547943452) (lf 59926672416805) (lf 59926672416805)) (node (lf 1859779) (lf 15972884590) (lf 1859779) (lf 1859779)) (node (lf 110621361578709332299202606) (lf 1062927584633323534) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108257235091) (lf 3359091) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477609) (lf 1026907583976079390) (lf 4362477609) (lf 4362477609)) (node (lf 134155184283796) (lf 1153057310131617900) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549813) (lf 127553684439066) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 774711499381112872) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 1035930176393625658) (lf 4362543157) (lf 4362543157)) (node (lf 17114587351) (lf 8117234002149041668108) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719069) (lf 130856648556636) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229502117) (lf 1117009268907638868) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021021) (lf 9529876494) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642341) (lf 8707854071681992327180) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 120952453791812) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3162395) (lf 8781695135152958406748) (lf 90119)) (node (lf 15503515783) (lf 138551552344176) (lf 15503515783) (lf 15503515783)) (node (lf 4362592287) (lf 16577151002) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 8191020979543525720078) (lf 1925227) (lf 1925227))) (node (node (lf 122891) (lf 3178841) (lf 122891) (lf 122891)) (node (lf 130304007577765) (lf 9297933718055750565916) (lf 130304007577765) (lf 130304007577765)) (node (lf 876621) (lf 1112519961656279088) (lf 876621) (lf 876621)) (node (lf 13577380161132323242088) (lf 693635711039127572) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 9150449844055423057960) (lf 1532083) (lf 1532083)) (node (lf 1549304248486494232) (lf 9127362568) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 113643749955258445950943288) (lf 140748495257636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282651873428) (lf 1035935128222482476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1531963) (lf 1144030862041284692) (lf 1531963) (lf 1531963)) (node (lf 59930430971941) (lf 127552744914956) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358985967) (lf 846766894463025188) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597587) (lf 3440943) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 7895981166252251250712) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325151) (lf 16577429564) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930661) (lf 120955809267726) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11678236815) (lf 3375461) (lf 11678236815) (lf 11678236815)) (node (lf 12819243183) (lf 837755300114546716) (lf 12819243183) (lf 12819243183)) (node (lf 7315496973) (lf 135805256138820) (lf 7315496973) (lf 7315496973)) (node (lf 2056439) (lf 738671708655091732) (lf 2056439) (lf 2056439))) (node (node (lf 84122707067016) (lf 1116999920173121560) (lf 84122707067016) (lf 84122707067016)) (node (lf 9002857885867424759972) (lf 9371756731943835041836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 8707655911099364409352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 127555966140476) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459926) (lf 878307492533633076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064504365) (lf 9372081032898448162936) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 8117360102938608271372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889590849) (lf 891809487940780080) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 15772115117) (lf 9298113859841822457880) (lf 15772115117) (lf 15772115117)) (node (lf 9445602264933595545776) (lf 14899634270) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135037413930598572) (lf 8191147080333092323342) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365801) (lf 9371972895929856196636) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 135805658841176) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 990873288056700948) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 1144021518205829148) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023609) (lf 1135001672419770412) (lf 2023609) (lf 2023609)) (node (lf 14832803997) (lf 639588118806249484) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672658419772) (lf 129755660517446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414894044227608610) (lf 954870336271843392) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 95509714830349899919687708) (lf 1153057303420731400) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9076870068535266394310) (lf 891789697939456012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227907) (lf 8560289146082511536176) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 7084306414808068325404) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940565910645915652) (lf 17181892736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773452463) (lf 8191246159524894654478) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (node (lf 91882494649641645491191848) (lf 7084324435803647606824) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 52232641372183) (lf 630578720528236552) (lf 52232641372183) (lf 52232641372183)) (node (lf 9298276040562678857908) (lf 6493992588950267789338) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237020685) (lf 878304193193394216) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543145) (lf 963875880890449984) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 84671790792716) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224522429) (lf 130856782774366) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412490009117514285188) (lf 1035945575126450262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557073053) (lf 135799216046094) (lf 106115557073053) (lf 106115557073053)) (node (lf 13282196226605860044900) (lf 8707863078881247084556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162383) (lf 130849266401348) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 8781713156148537688168) (lf 286739)) (node (lf 57727649128485) (lf 1144052856904466556) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523341883) (lf 135800021352474) (lf 8523341883) (lf 8523341883)) (node (lf 16040960235) (lf 84671925010446) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136196747268) (lf 3178845) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 7895990175650529263644) (lf 103915460010125) (lf 103915460010125)) (node (lf 876611) (lf 990895278289027123) (lf 876611) (lf 876611)) (node (lf 1007733) (lf 103364025614356) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 3309953) (lf 14429642887) (lf 14429642887)) (node (lf 33538661720085) (lf 9371909852132142661672) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255152219) (lf 122054918258696) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315284712) (lf 11811881008) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52228882915351) (lf 1144021519279570988) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819341499) (lf 1117010363386036310) (lf 12819341499) (lf 12819341499)) (node (lf 107598678076773038304280612) (lf 6493992581253686394892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106302) (lf 1062939679261229092) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 7822230218754297856024) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241712) (lf 2023492) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110016824881924623630630988) (lf 130851414065166) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3288457225) (lf 3359079) (lf 3288457225) (lf 3288457225)) (node (lf 131403519221927) (lf 864776897878818844) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862223) (lf 135805658841156) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 792714904183635988) (lf 2056419) (lf 2056419))) (node (node (lf 101165338624136) (lf 878296495806578716) (lf 101165338624136) (lf 101165338624136)) (node (lf 466995) (lf 9150449846254446313516) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 1152996279988027400) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 13288128580) (lf 17114816699) (lf 17114816699))) (node (node (lf 11208532131) (lf 107214464221236) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 806225706286743560) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008067021611172) (lf 8781442889593360089100) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 17249067261) (lf 1062946276330995760) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 102266259734690) (lf 8486529178191163850776) (lf 102266259734690) (lf 102266259734690)) (node (lf 1153027620096901296) (lf 15570231400) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69826572574823) (lf 846754799835119630) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 3260783) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 1134992876326748188) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995510293) (lf 1112518865097424988) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 90170288537626) (lf 7852564533) (lf 7852564533))) (node (node (lf 981871590655615122) (lf 878307491057238046) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564839) (lf 9372080991117006307372) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 8707502790911056789516) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792886373586534460) (lf 14898937944) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414894044227608580) (lf 107215269527616) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557187757) (lf 16577036300) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870067985174806694) (lf 9445624755439914237964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 8781713125362212110384) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 11879686309) (lf 756690506821730332) (lf 11879686309) (lf 11879686309)) (node (lf 12027664488512300269574) (lf 135800692441124) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139654017630382) (lf 8191345238716696985614) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 7822203205952626606120) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 8781289765007005958152) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 8117414153830718210074) (lf 974951) (lf 974951))) (node (node (lf 86322065875085) (lf 1026927928699289640) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639529) (lf 1135012667536048192) (lf 8120639529) (lf 8120639529)) (node (lf 2105567) (lf 7305604284502109274124) (lf 2105567) (lf 2105567)) (node (lf 139104127525053) (lf 140753058660456) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 139100905971885) (lf 1112516660839645198) (lf 139100905971885) (lf 139100905971885)) (node (lf 13282196226605860028456) (lf 9445777877827245113356) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457297) (lf 1062977062656868420) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 89464347790445215167578120) (lf 8412426949922274918424) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12953575599) (lf 16577232932) (lf 12953575599) (lf 12953575599)) (node (lf 16040943843) (lf 693632413846421518) (lf 16040943843) (lf 16040943843))) (node (node (lf 11544002701) (lf 3342685) (lf 11544002701) (lf 11544002701)) (node (lf 8707709976289488437388) (lf 9150368772665060474908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925315) (lf 108863664209988) (lf 1925315) (lf 1925315)) (node (lf 1007667) (lf 120956211920916) (lf 1007667) (lf 1007667))) (node (node (lf 48929945329673) (lf 878297595049787416) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916265447589) (lf 1035920280788975656) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 140746616209416) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315186360) (lf 129754184122416) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87421577519247) (lf 963877534318641198) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 1117018059967430756) (lf 12819325083) (lf 12819325083)) (node (lf 130307766132963) (lf 8117306059743079727116) (lf 130307766132963) (lf 130307766132963)) (node (lf 2105473) (lf 1062939679261392932) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034123428) (lf 9297996766251510611992) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11806492703664571351088) (lf 720947) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 110016824868412175078228012) (lf 8117306060842591354894) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1812111379) (lf 3211625) (lf 1812111379) (lf 1812111379)) (node (lf 11745419407) (lf 7896161312436369653788) (lf 11745419407) (lf 11745419407)) (node (lf 6107619411) (lf 1112518863621029958) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 8117414150532183326740) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 878307490923020316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516135) (lf 954857686519414828) (lf 516135) (lf 516135)) (node (lf 12839492372788972978204) (lf 8560280116893024223240) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2072701) (lf 15570108484) (lf 2072701) (lf 2072701))) (node (node (lf 15235080355) (lf 878307492936286266) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311925) (lf 846775145363636232) (lf 68723839311925) (lf 68723839311925)) (node (lf 61029808365639) (lf 891789696731480076) (lf 61029808365639) (lf 61029808365639)) (node (lf 17249067201) (lf 8117459201921619902512) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 4764917767) (lf 4764917767)) (node (lf 128655344124066) (lf 1143997876692451352) (lf 128655344124066) (lf 128655344124066)) (node (lf 680003) (lf 15838666860) (lf 680003) (lf 680003)) (node (lf 69826438291503) (lf 891790796243107854) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695672361) (lf 9372080982320913285148) (lf 62125695672361) (lf 62125695672361)) (node (lf 134155184283858) (lf 1044957171353976926) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712114389) (lf 108861986488346) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 107212987826206) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 7822284277342989189172) (lf 2023591) (lf 2023591)) (node (lf 12913288357382309134366) (lf 6493920523659648335884) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 139105067180253) (lf 17180917848) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517413531813) (lf 963886881576763476) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665309) (lf 1062947927746248716) (lf 103916399665309) (lf 103916399665309)) (node (lf 57731273498665) (lf 1062926485121859596) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293449) (lf 1071960072789721148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10268778631) (lf 3195211) (lf 10268778631) (lf 10268778631)) (node (lf 12684992677) (lf 6420241642551826022428) (lf 12684992677) (lf 12684992677)) (node (lf 127008023044231) (lf 990890335318802468) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946225) (lf 9445723835731228196878) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961000) (lf 9371729708147047514152) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108007568553853078) (lf 8117233999950018412552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023655) (lf 11006410788) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 9372081002112122585152) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 90169349013516) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513899808129212) (lf 6936768495413189017636) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766243) (lf 1117018065000661092) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808194401697964) (lf 98416223354900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16712016103) (lf 81373390077966) (lf 16712016103) (lf 16712016103)) (node (lf 3277077) (lf 1153051255569743940) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 1062977062656868440) (lf 155653)) (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 1564735) (lf 1112518860265586708) (lf 1564735) (lf 1564735)) (node (lf 15638241449) (lf 7305577264003856629774) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342651529) (lf 3162451) (lf 11342651529) (lf 11342651529)) (node (lf 15906218125) (lf 8412490002516081475612) (lf 15906218125) (lf 15906218125)) (node (lf 15570878600) (lf 135801497747504) (lf 15570878600) (lf 15570878600)) (node (lf 62129722695729) (lf 8707908115977032499214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 7822284270745919422504) (lf 417827) (lf 417827)) (node (lf 1549304248486510676) (lf 90169080578056) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 70926621024345) (lf 127554355527716) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121508719730829) (lf 954870334929666092) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416524441) (lf 1035944470044786772) (lf 12416524441) (lf 12416524441)) (node (lf 8634112179769926238370) (lf 9395961868) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023726655) (lf 8191147092427720228900) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 756688307798474776) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325179) (lf 12616958003) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 9530015758) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988614) (lf 3293535) (lf 95668115988614) (lf 95668115988614)) (node (lf 11142328850567662002190) (lf 7822230220953321111580) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5167947789) (lf 135804450734148) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 140747421515796) (lf 2007267) (lf 2007267))) (node (node (lf 84122774184073) (lf 1026927927625547800) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702859460757) (lf 6862999537914772619308) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070875) (lf 792708305771692040) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 12617187388) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 1135014320159031342) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026797) (lf 1135043453861691504) (lf 35738222026797) (lf 35738222026797)) (node (lf 134705812644005) (lf 792710504794947596) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023808577) (lf 9445795905419894161444) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 11745468579) (lf 8412670144302153367576) (lf 11745468579) (lf 11745468579)) (node (lf 141300197728433) (lf 14764925020) (lf 141300197728433) (lf 141300197728433)) (node (lf 138554371817700) (lf 7305703364793423233038) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (node (lf 131403384938639) (lf 9371900838335818137628) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 129754385449048) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 1071938082557165588) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008792731) (lf 107212853608476) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 9150611975841031946284) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 78074720927756) (lf 14832853149) (lf 14832853149)) (node (lf 70926889361469) (lf 120959567364166) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528357437477) (lf 1116999922454822970) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810925) (lf 990866690986631176) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777095) (lf 1062926485121695756) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124410560) (lf 8560280138883256778800) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350157) (lf 9150296715071022415900) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940565911115702338) (lf 16577839214) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 110621361574202983892762670) (lf 1152999578522910734) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446953) (lf 1116979577060458526) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 1153057310265835630) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 129752707727386) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237069837) (lf 878296496611885096) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 954868681635692608) (lf 3825639465) (lf 3825639465)) (node (lf 14967038111) (lf 8559955859918876213260) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719037) (lf 140752253354076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229436549) (lf 1135023667417153620) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557138605) (lf 12013649934) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129454227497) (lf 8781641047976964751372) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260685) (lf 122052099637316) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 8781713149551467921500) (lf 155655)) (node (lf 8486285992611741450374) (lf 139651063988336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523358271) (lf 738675004706947098) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 8559955861018387841038) (lf 7449976939) (lf 7449976939))) (node (node (lf 221195) (lf 3211609) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 9371720694350722990108) (lf 103915728511117) (lf 103915728511117)) (node (lf 647235) (lf 103366106054716) (lf 647235) (lf 647235)) (node (lf 111225898279995991999184944) (lf 8117261028144852451348) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 9298023796645367906344) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 108860778528776) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 103365904662576) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282651873420) (lf 107213927350316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11585104751533025091634) (lf 9372081013107238862932) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 57731139018789) (lf 129751768203276) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358887647) (lf 8707709969688055742500) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3457327) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 9371720692151699734552) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581121) (lf 557107) (lf 1581121) (lf 1581121)) (node (lf 62129722662957) (lf 122055320911886) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 95668115988614) (lf 3391845) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702671) (lf 9150422815860589019164) (lf 11879702671) (lf 11879702671)) (node (lf 6375989319) (lf 129754385449028) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 8117306064141126238228) (lf 2023651) (lf 2023651))) (node (node (lf 101165338640532) (lf 1135014318682636312) (lf 101165338640532) (lf 101165338640532)) (node (lf 9002857885867424759956) (lf 7084387488397454164012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 74772696825864) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 129754989428796) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552459918) (lf 963877534721294388) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064504349) (lf 2023475) (lf 33539064504349) (lf 33539064504349)) (node (lf 1062977070778040484) (lf 8191147079233580695564) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889525313) (lf 96762929381424) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 12550791331) (lf 9371900836136794882072) (lf 12550791331) (lf 12550791331)) (node (lf 1153027620231151800) (lf 16577708126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 138554371768492) (lf 8560081961807954444302) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 1035913683719208988) (lf 3288719405) (lf 3288719405)) (node (lf 51133264076869) (lf 140754065293400) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 1044916484390453268) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407194820755) (lf 878294296917508126) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564851) (lf 1144008871808729132) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 8117206980551277395980) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 130855172161606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274378863047984037892) (lf 963877535526600768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95509714830349899919622172) (lf 9395658764) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870068535266394278) (lf 8117459182130410602508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 8707863098672456384560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 7822176177757792567324) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681115943859833552900) (lf 846766893926080548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139654017663206) (lf 8560181040999756775438) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136316053) (lf 3375481) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 8486276985408123666472) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151126) (lf 8707493781512778776584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 792718202718519322) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 878307491728326696) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543129) (lf 9298185939426093072448) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088606) (lf 6493947545257412608012) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104664527069) (lf 140752387571806) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526037914533249156) (lf 117655261069323) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472877) (lf 1112510063769780238) (lf 139101174472877) (lf 139101174472877)) (node (lf 13282160193960349040680) (lf 8781650055176219508748) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326223) (lf 140746079010884) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 7084252369413516525592) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523341871) (lf 1062947928685772826) (lf 8523341871) (lf 8523341871)) (node (lf 15906726115) (lf 6493947546356924235790) (lf 15906726115) (lf 15906726115))) (node (node (lf 94568470126724) (lf 3244381) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304812884133) (lf 8412499009715336232988) (lf 130304812884133) (lf 130304812884133)) (node (lf 876635) (lf 1044938474622779443) (lf 876635) (lf 876635)) (node (lf 958563) (lf 9932668948) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 878287699444989976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 8486529186987256873000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 127552476479496) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812360888) (lf 120958090969136) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915343) (lf 878300895061114926) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 1144031961552912470) (lf 12685107355) (lf 12685107355)) (node (lf 107598382910851810972958756) (lf 6936714439023520940044) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9445881521099733975230) (lf 1071946878650187812) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222793) (lf 7896017195049270280216) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806492703664705601592) (lf 13288128563) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016824881924623630630956) (lf 140747018862606) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3288440841) (lf 3408231) (lf 3288440841) (lf 3288440841)) (node (lf 105015240155279) (lf 9150449837458353291292) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989263) (lf 140754065293380) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 8117360107336654782484) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 878297595318222876) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 9298023798844391161900) (lf 516153) (lf 516153)) (node (lf 12839492372788973043788) (lf 8117459179931387346952) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16846250171) (lf 720964) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351843) (lf 1116999922052169780) (lf 1351843) (lf 1351843)) (node (lf 68723570860061) (lf 9127223304) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 846753700323491852) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 1071953475719954480) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 128654538801314) (lf 1026904285441196056) (lf 128654538801314) (lf 128654538801314)) (node (lf 1597507) (lf 16577790056) (lf 1597507) (lf 1597507)) (node (lf 62129856897071) (lf 7305757407988951777294) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 1144000075715706908) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 1071977669606621276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 96767358402586) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952629915) (lf 954870333990141982) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564823) (lf 8412679163596036030510) (lf 1564823) (lf 1564823)) (node (lf 12913288357382577635406) (lf 9445372553860781031436) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 141304224768237) (lf 15570108504) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99517145063587) (lf 1116999922857476160) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187741) (lf 1112492471449255948) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 990868890010189836) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 891816085010546748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2751668233) (lf 3293511) (lf 2751668233) (lf 2751668233)) (node (lf 12685025453) (lf 9150341751067296202780) (lf 12685025453) (lf 12685025453)) (node (lf 12027736546106338197510) (lf 891802890870874148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1144045712696983726) (lf 8560280120191559106574) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 8412499016312405999656) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951430) (lf 81372987424776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974935) (lf 84668301475866) (lf 974935) (lf 974935))) (node (node (lf 103914386186389) (lf 1035935127954047016) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639513) (lf 1144019866925006912) (lf 8120639513) (lf 8120639513)) (node (lf 2105565) (lf 693631314334793740) (lf 2105565) (lf 2105565)) (node (lf 9445872513900345131228) (lf 130857722298476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154452519) (lf 1144031966183538774) (lf 3154452519) (lf 3154452519)) (node (lf 139100905971869) (lf 9932529684) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904835916005) (lf 8781713105571002810380) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178773) (lf 1071984262045827140) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 89464347826474012186542088) (lf 7084306412609045069848) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12953575583) (lf 11811577904) (lf 12953575583) (lf 12953575583)) (node (lf 16846282987) (lf 8191048001141289992206) (lf 16846282987) (lf 16846282987))) (node (node (lf 94568470126724) (lf 3162463) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 135802974158916) (lf 1925339) (lf 1925339)) (node (lf 811091) (lf 122055723565076) (lf 811091) (lf 811091))) (node (node (lf 10330428896601853558792) (lf 878300893584719896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447573) (lf 9150620980841263448104) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846135515) (lf 6493992579054663139336) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 130853695766576) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076311) (lf 1026927929101942830) (lf 122606218076311) (lf 122606218076311)) (node (lf 16845856923) (lf 1135032458745348196) (lf 16845856923) (lf 16845856923)) (node (lf 128108474425509) (lf 8560027917512914272268) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841401) (lf 1071946878650351652) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 7822284261949826400280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691421873) (lf 1466456) (lf 106115691421873) (lf 106115691421873)) (node (lf 110016824881924623227781164) (lf 8191093037137563779086) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8412670146501176623132) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 1153057307581481030) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1728691) (lf 81369766592532) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 954870333855924252) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516119) (lf 9371900847131911159852) (lf 516119) (lf 516119)) (node (lf 105181121517887267174711324) (lf 8707854069482969071624) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70926889607277) (lf 15838576708) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1859747) (lf 954870335869190202) (lf 1859747) (lf 1859747)) (node (lf 35738221912093) (lf 1112492471180820488) (lf 35738221912093) (lf 35738221912093)) (node (lf 61029808136231) (lf 76971720081420) (lf 61029808136231) (lf 61029808136231)) (node (lf 17249050873) (lf 990888681219489840) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 9372062965723380514840) (lf 1417261) (lf 1417261)) (node (lf 811075) (lf 16577822828) (lf 811075) (lf 811075)) (node (lf 110621361578709332567834702) (lf 78071231709198) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 6420223629252828135454) (lf 4362477613) (lf 4362477613)) (node (lf 120960574963860) (lf 1062971569863491678) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712114357) (lf 10335485978) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 1116999920575774750) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023575) (lf 9298023803242437673012) (lf 2023575) (lf 2023575)) (node (lf 14967070935) (lf 6936642381429482881036) (lf 14967070935) (lf 14967070935)) (node (lf 139105067180221) (lf 122060555403356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125905692598437) (lf 1026937276360065108) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021045) (lf 1112519959240359948) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 1071933684510818316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 1153024867290349628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11342520455) (lf 3244363) (lf 11342520455) (lf 11342520455)) (node (lf 11611185293) (lf 6641602571436743295004) (lf 11611185293) (lf 11611185293)) (node (lf 1035945575395639430) (lf 1062947929356861476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084202601) (lf 8560289127390813863950) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 105564995944616) (lf 9297969753449839362088) (lf 105564995944616) (lf 105564995944616)) (node (lf 66526426882133) (lf 8707529810309797806088) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023639) (lf 108862657576996) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730843) (lf 1144021519011135528) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 8412679184486756958292) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 96766418878476) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 792723698934480932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 1135032463510175844) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808194401697948) (lf 135799618699284) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835915945) (lf 6051198666989325418510) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293461) (lf 8560280150977884684358) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3473689) (lf 1153051255569743960) (lf 286725)) (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 4362592315) (lf 10335182874) (lf 4362592315) (lf 4362592315)) (node (lf 16712016041) (lf 666610816082149390) (lf 16712016041) (lf 16712016041))) (node (node (lf 756688309476966532) (lf 3391829) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511141) (lf 774704905331245084) (lf 103915728511141) (lf 103915728511141)) (node (lf 647245) (lf 135801497911344) (lf 647245) (lf 647245)) (node (lf 70926084186161) (lf 84672327663636) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 7896071247040891846696) (lf 417811) (lf 417811)) (node (lf 1549287205854937112) (lf 96766150443016) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 66527500640313) (lf 129753378816036) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 846763051944411276) (lf 963877534184423468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622825) (lf 1117009263874408532) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 120955675049996) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 8707655926492527198244) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 6641602569237720039448) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 59930565189677) (lf 108861181181966) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10604372102) (lf 3318163) (lf 10604372102) (lf 10604372102)) (node (lf 91277957943850287122137102) (lf 7084387479601361141788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315628109) (lf 135804584968260) (lf 7315628109) (lf 7315628109)) (node (lf 2007251) (lf 6493992585651732906004) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 1035935126880305176) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702322458773) (lf 7084360466799689891884) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 8117360100739585015816) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 120958896275516) (lf 17114833147) (lf 17114833147))) (node (node (lf 855771350710796430) (lf 1144021519413788718) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026781) (lf 1144050653250650224) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081079461) (lf 7305703363693911605260) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023743041) (lf 846773491532791856) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 12550791341) (lf 954846691403137048) (lf 12550791341) (lf 12550791341)) (node (lf 141300197695665) (lf 16577691740) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307833233580) (lf 792711605648752654) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 9150611967044938924060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 135805524607064) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8117459186528457113620) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194837147) (lf 1116999920441557020) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515687) (lf 1035922479812231212) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 6051171644292049518604) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 122059079008326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 55528894308389) (lf 1135014320964337722) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810909) (lf 1044933528968298504) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526567) (lf 1071933684510654476) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162371) (lf 8707854091473201627184) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 59927477755949) (lf 6346436651858344083484) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953868503918561476612) (lf 17180917811) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407411994799) (lf 891790797451083790) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703081) (lf 9298275992726942973982) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721043) (lf 76974940848136) (lf 52232775721043) (lf 52232775721043)) (node (lf 16443547829) (lf 130852219371546) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569883) (lf 878297596123529256) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 9298113881832055013440) (lf 3825639449) (lf 3825639449)) (node (lf 17114587295) (lf 8707529812508821061644) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653533) (lf 127558247841886) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6641602578041397330052) (lf 1144030866671910996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557138589) (lf 9530433550) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500738601) (lf 9445723834631716569100) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293453) (lf 127550328864836) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 9445804943405474496604) (lf 286727)) (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 4228341807) (lf 846761396367941658) (lf 4228341807) (lf 4228341807)) (node (lf 7449960547) (lf 8781316789903305113614) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155085) (lf 3227993) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 6862972507520915324956) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 135802303053884) (lf 745551) (lf 745551)) (node (lf 13577380161132323209264) (lf 90169885884436) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10671546503) (lf 3473791) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 8412670153098246389800) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 9127526408) (lf 6376104027) (lf 6376104027)) (node (lf 113643491687329514818043960) (lf 11811717168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990895282651824268) (lf 1116999921515298860) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 94905178124558541550665754) (lf 1026938370301657174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162274341) (lf 130851279847436) (lf 59930162274341) (lf 59930162274341)) (node (lf 140204578824415) (lf 90165859614756) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 873787397950718084) (lf 3522863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 7822203197156533583896) (lf 128104984289445) (lf 128104984289445)) (node (lf 70922862567473) (lf 1466436) (lf 70922862567473) (lf 70922862567473)) (node (lf 68727060930605) (lf 127552879132686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739465) (lf 3457381) (lf 1006739465) (lf 1006739465)) (node (lf 16040468655) (lf 9297996768450533867548) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 135805524607044) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 8707601874500905631764) (lf 2023635) (lf 2023635))) (node (node (lf 828746454143238280) (lf 1144021517937393688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002839869819446395028) (lf 9297996777246626889772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718605909) (lf 990866690986770440) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114816747) (lf 130854501072956) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552427150) (lf 1026927929504596020) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860085) (lf 135802302988339) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099005867797004452) (lf 8560081960708442816524) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926621089857) (lf 990888681219326000) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (node (lf 15772016803) (lf 963853890657894424) (lf 15772016803) (lf 15772016803)) (node (lf 1153027620231151792) (lf 15570108467) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1957999) (lf 8707655914397899292686) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 9150620974244193681436) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 1044956066809086003) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 1062930883168370708) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073901723) (lf 878296495940796446) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466535) (lf 9298276000423524368428) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703452) (lf 8190993956846249820172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 140750776959046) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88255274414891845003001860) (lf 1026927930309902400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95509714816837451367415836) (lf 12013633548) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076843046387410583718) (lf 8191246158425383026700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 8707908134668730171440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 8412471988117571960860) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 846775147242684452) (lf 1630279) (lf 1630279)) (node (lf 131407344877742) (lf 990869989521817614) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 774711502401011752) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 9445363544462503018504) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 8191147086930162090010) (lf 991351) (lf 991351))) (node (node (lf 51131384569869) (lf 954870334661230632) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 1035933474928508992) (lf 8120705081) (lf 8120705081)) (node (lf 1827037) (lf 6936669403027247153164) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 129757942218856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113556504708) (lf 117660831318102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472861) (lf 1112511163281424398) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196222757368004648) (lf 8707908114877520871436) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375377) (lf 1044956066809086020) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548899) (lf 3178789) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 7822122132363240767512) (lf 57727649128457) (lf 57727649128457)) (node (lf 8523341855) (lf 11006271524) (lf 8523341855) (lf 8523341855)) (node (lf 16846266603) (lf 693632412504244238) (lf 16846266603) (lf 16846266603))) (node (node (lf 10470137988) (lf 3277149) (lf 10470137988) (lf 10470137988)) (node (lf 130303739076749) (lf 8486285986010308657180) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291233317385855844362) (lf 1071960077420576828) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 958547) (lf 108861583835156) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 1026913081534218280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087579) (lf 129751499767816) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 122057602613296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882882575) (lf 878307492130979886) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 1035953266137808996) (lf 16845873339) (lf 16845873339)) (node (lf 107598678058756990325784612) (lf 738667309266403340) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9445881518900173848766) (lf 8707755005684329529380) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 128105521225897) (lf 9150395792063801491480) (lf 128105521225897) (lf 128105521225897)) (node (lf 11806492703664705601584) (lf 13289021510) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 110016382146554406048989228) (lf 6493992582353198022670) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 149536802717704) (lf 3424615) (lf 149536802717704) (lf 149536802717704)) (node (lf 131404458762415) (lf 9298023790048298139676) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 990900775847247923) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 846758098370002964) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 878300893853155356) (lf 32437673631771) (lf 32437673631771)) (node (lf 466983) (lf 9371810775139363586092) (lf 466983) (lf 466983)) (node (lf 12839352759550854397980) (lf 8707754990291166740488) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16846119099) (lf 14764703812) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235063971) (lf 1135014320561684532) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977645) (lf 12013600776) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029942616135) (lf 8117414146134136815628) (lf 61029942616135) (lf 61029942616135)) (node (lf 17249067257) (lf 1153018270220582960) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 128655344124076) (lf 1035911484695953432) (lf 128655344124076) (lf 128655344124076)) (node (lf 565315) (lf 15838576691) (lf 565315) (lf 565315)) (node (lf 69826572574767) (lf 846754801177296910) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840616371656237074) (lf 3309935) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7583703087) (lf 9298275991627431346204) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785941) (lf 1112519964609069148) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980582645) (lf 103364428267546) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983818403986) (lf 1026927928028200990) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023615) (lf 7084387492795500675124) (lf 2023615) (lf 2023615)) (node (lf 12913148743045081579550) (lf 5682263784414951669772) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304224768221) (lf 15838576728) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517413499043) (lf 1135014321366990912) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472891) (lf 98415686483980) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454243941) (lf 999876089399148556) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211529) (lf 990895278289092668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686285) (lf 9297915703657241051164) (lf 11879686285) (lf 11879686285)) (node (lf 15503909063) (lf 98417297260580) (lf 15503909063) (lf 15503909063)) (node (lf 62129856946281) (lf 8707854072781503954958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318457409704) (lf 9150368779262130241576) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108007568553951382) (lf 6493920521460625080328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2040055) (lf 96768029491236) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230805) (lf 107213658914856) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 9298276011418640646208) (lf 12953526453) (lf 12953526453)) (node (lf 17181688028) (lf 8117261023746805940236) (lf 17181688028) (lf 17181688028)) (node (lf 9445872513900345131196) (lf 140753327095916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912548903) (lf 1035953271707844708) (lf 6912548903) (lf 6912548903)) (node (lf 139100905906333) (lf 12013699092) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257893) (lf 9445795892225754628108) (lf 15638257893) (lf 15638257893)) (node (lf 3195157) (lf 1153049056546455620) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 7822176175558769311768) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114341567) (lf 12013928496) (lf 17114341567) (lf 17114341567)) (node (lf 1958123) (lf 90169483231246) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3211615) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 9371729701549977747484) (lf 61026184060943) (lf 61026184060943)) (node (lf 15705260226) (lf 12013207620) (lf 15705260226) (lf 15705260226)) (node (lf 111830139851395718072385586) (lf 127553281785876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330573028832560988180) (lf 878304192119652376) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101716973625493) (lf 1116985074618597416) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853147) (lf 738665110243147784) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 140749300564016) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1035935128356700206) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 1144039658134306916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307497681061) (lf 8707601870102859120652) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841393) (lf 8707854084876131860516) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 864774698855563288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744829) (lf 2023512) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104127639781) (lf 8560027918612425900046) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 12819226767) (lf 8486457122796149047324) (lf 12819226767) (lf 12819226767)) (node (lf 14430150867) (lf 120958292295768) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 990873288056537108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 963877533110681628) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 319511) (lf 9371909854331165917228) (lf 319511) (lf 319511)) (node (lf 12839492372788570325020) (lf 8707908112678497615880) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 68727732019293) (lf 15972810820) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1351717) (lf 1026927929907249210) (lf 1351717) (lf 1351717)) (node (lf 68723839311917) (lf 135798813392904) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118798886) (lf 990868890010025996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751809) (lf 1044931877553242160) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 6420178592157042720796) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630403) (lf 15972810803) (lf 1630403) (lf 1630403)) (node (lf 110620845065368920025317422) (lf 990869989521653774) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 8412471989217083588638) (lf 62126769446957) (lf 62126769446957)) (node (lf 134154714497172) (lf 1112518865231642718) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549861) (lf 120956614574106) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 1135014319085289502) (lf 33537051025429) (lf 33537051025429)) (node (lf 9076653869361316282518) (lf 1035926877858742324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17114587355) (lf 666609715228344332) (lf 17114587355) (lf 17114587355)) (node (lf 139105067049149) (lf 127558113624156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125906229469349) (lf 1035944475614822484) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399599773) (lf 1153019920293822476) (lf 103916399599773) (lf 103916399599773)) (node (lf 62129454243881) (lf 1152998479011446796) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178765) (lf 990900775847247940) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001325701) (lf 3260747) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218149) (lf 6862963500321660567580) (lf 15906218149) (lf 15906218149)) (node (lf 1908935) (lf 1071955128611618852) (lf 1908935) (lf 1908935)) (node (lf 62129856913457) (lf 8707863079980758712334) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 8486340035802906968104) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 8781316786604770230280) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 11006574628) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 878297596391964716) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 963886876006727764) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 103363488743436) (lf 15772459235) (lf 15772459235)) (node (lf 9445872510601273245884) (lf 7305703376888051138596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11342766215) (lf 1144039662764933220) (lf 11342766215) (lf 11342766215)) (node (lf 9298023808194401632412) (lf 98416223518740) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15638257833) (lf 6493920524759159963662) (lf 15638257833) (lf 15638257833)) (node (lf 3326229) (lf 8707854103567829532742) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p39680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2431c518d857e0d7a8c5c05f0092021a8c4d1690251461e28f9154873f0c2c211839ea30b46140b781671ad546166c381631dbd460e01280a8a0f31bdc83c51818d6618742e78674a2ff02d468b517d86160e7a8bdc2c30c3e09528bcc7430e923d92479c1b504b113e637e84f8916f23cc45b51778c3e19c28bac04d02e602fc07c517382b245c601180a6a2df0c44078516d8586451289cc1a1227145ae3eb87f791fa1fda8b4c3550891459e2158794a2cb041484a47f991d61fe2405c80b11f621828b1c1b503d945862318621093d440637e9100a2bf187430d86bea2bb00ac24f515b8f1a19c28acc04f04fa02728abc4630d7d455630f849ea2a706d40f35151870211228a7c02522754536161914b80be02a28a4c27d211d213e46383cd11aa213a3f4c8530fd1451e16180a8a28b187c12d802d093d450e16191418c3e42a289fc0bf0efd44f602f80a6a277187c12d5139817e44de29281529f4716242c68fa2a26b0d3c35d85cca26700e42c68215226322f4234512f8f9a21a2896c2b90151203e46a880ea25706d414d4765836a096a3acc7590eca1afa894c58b1f1d449e0da81ea9133232444c5125861e0c340175123a06218e2419c8a7106544860fb9014a23f12ac01d8093206218da464c8a7119144761c28130a237043427b50c58df2109486247958df21e5288cc3870481445e38f86f10f3e195c3c35115861203941bd832ca22735f40b28f149107220c24b50e9883e112a38bc6f70e2d420e37b90828e371bdc38d4907a1d2241a461c8fd1185411e37b9046a18f431c18b51118712411a1c7c303026e0e3a887c303071d44361a48345034d442e4848906a213145c0ca813aa20f0d54228486391fa218a882c13b220740cc3ef50838c0e420a880c4bf09f143fe3f4885310d520e64798838a1fb033c18b48499212212287dc1651d1543e60b28d00a1ef08042e750f590ae10c2879c59b0d7d3b060678ec0a1e306b418b48e38196238c18b50ef8dee180c38a50c18dee4302869c6ef06d2434a6bbc4290cdd222637786c7205e1c3c8748888907f05b46bb47d18fa220fa18bc301062d43b637c87270f21221e4818886a1bb02bc7094121a1ba0482875c30907d20ddc371832ca1d3242447650db86e61bbc86d50e7a1b2087a412c8df104943962b381a8a1c72164478c8f311e1438636f8778a1bf02844224123824643763e788f686630c2419850db843e1c3c86cc82511be23d286bc30906ee0cb286ac3730dde0c0436481c321a71c3c18a81ad906e23ba0d4c1a906aa06b2868c1611ad53aee35987749d133a240b28ebaa19f1b8c3bc485d8fa22172402c8f31009433637b86d921920d1c38a50cb8dee1b741be871491c7432c08f47d38fa6238c34f50cb906e200a864c57d0b9d431e42b8837920620da862c7330f2921063e988410681430e42c882391e6208a459c9091165430636b871491bb237c46e50bf8d6e0d7a403c371043e048c41288df100d42f639386bea1771b9c19750b990aa10c2404c1651d351f3e3e7880886570c241f2832aa16f0c2c37c87330d7d42d6184832a865f0c2419750b38e460e36181838ca16322cc484881ea15f242444450ad8e4e1e4a855c619215306d412a50a7a1460352852c1b30419428e43387fb91aa1fea850c4bf09bd1dfe28f815286530c24194477b8efe1a8c3bd50778dee1b6483e4b0b8dee4282583c6f720ed16ce37d82050b0617322d6cb0b160e13f458244538b5a1a942d94133899a1344704412b82660d24095444f88a60d1422750a1870e1b6c38c4ba5870a04c41ac823e96e32dc45d287a1174d427e05f8152a13b1b942d4509b8f76107c3ca5099870a090284bc04d012d42561c081308883111c220835ea12741ac2c488bd90d217b43e6c7cd1179424614b908f809e0262846c8c510cb23ac432508b86a6112a844c04d0302025a843c3830e35223643188fd111921161538341105623cc42250858dee420e1c3871a89c716243418b9a89bb137435384e2a1031a8c35a84daa0ff0a2404c482d91be20b2121c2010ba108f611e8347048541f61c38718a0f703b426f507987121c6a83bc3890e31297652e8a5109fa293283ac2090afa1732839c6d90e2541c63f088fd106141be22b87df10c2119c265809302b6153a836c2af0cdd41ae22b84a30b1200e423450698946162431b506786ee1132832c7e520c7235444b506188ae128c2c7804508d1417e36f86bea0bb186424f505b8c26127a82cc5870c89415e022845708d2074482ac8691037229c40d50538a421afa828c6130c8d413e1488098a09b0a14323504b8a4a127a824c01f207d411e36b8716a08b007c821c2850131410602282130b1a073281fc277013140f615680a8a0770e0422848e592062392436c8fb10d940e633d8636a06f0d0441a8909108140b62158727205940d614586468fd723ec3f5503391f6202a818c8c9114e1f9a817c4b909d940b637c85670f661e52815c4250e660e7a814c6d10c5a4082813c3810259409637c866b163f08242e942a38caa07e41514b1d963e2e842f28b1c963f175c2ed8b1ea04708042e650218bae15e42c9501f86c60c040e483b70629407608484f6a03708dc114835ea03301b423e501786c60e8c21950158af216fa384c6ef0e1128de1b1836d146d) (ReplayFast.packedGroup 6 0x49ce25987c88563029c15880a8a4e30dec1965241a482024a44dc7ff113549be26b923ea4db06d413f81eaa31b0aec8c6526b834606941af42b1884e0ac2934c4c509f1499e0bb80bf02ad13be27784c8a4cb0764017484d909a1a7a931c345035544262579108a32f067c8cb50b183ee42c446a526188be416a92fc12506bd01be037835ea4bb183432a8636a30306d48c0525ba1d6079a92cc76d09b2153a92bc613209549560de8584a4a70dec098525184aa09640fe8421058d493e148809aa49b1fe440652238dba488a921c4e92485492e1548254a4930754017524781e21ba4079524586f242d2921c4af0b6e11c2920d0ff08d148fe30b923d8c2a1afa8d9c705236548ee07880f30dd242d291cc6e7066148de0de85aea46b1c1433e85f2a46721c444a52318f9a17ca917c4e908e548b6371864aa457465435f8617093d48a613c8646a44f0b0c12d51ef895e47ba912c529073a055a911c37d0e2d469e01481ea81f7469c19640f581f6007407a52218a3a147c8be521f8c3209e412a521d8c7e127a90dc5270d7d486616190aaa42f22d44538592a42b19147ebc76d0eb646547eb86bea42708bc17b50358c2640d2908c6190c8d483e0239042a4131284904520d89a2119a905c7670c8948262698466a40f10943998798a1e7168487952058afa1732901c4bf09ed48060238098a3ff161c32351fd855a42aa09fc515027d47ee2878536a3f311cc8fbd1f508cd47be2c691eea3eb21b443051f38b1a11a28f8c58708d147be23485b710c221b423a51ed8b46191a8f5c29d215547a6210917ca3cf155c4518872a3cb17c40e285eaa3c71b843bc47d590da1f528f0c04f051202528e5c043239504ee05d81610275477e39b839ea3bb0d7c087c10b021e00ba8edc6e509c1476625387410d0e18f2314c6e50b61189e2698043094e18a4313853d112e46728ebc6b90b61475613b8842a3a7218428a87c8a3a30c448ba51cf894e1d043438638a39b469404351cb8c6e42348ce51c98ffe232a8e3c2ab06bd212e21a884b10ad471615680aaa387143c44151c1899a119a8dfc84d122146f60b5803b012546ee0d881cca33b134c236518184e607aa898c8d70cbd44868198515224204ea895d0330a2a04fc890c0150f91447e28a80bb027d44262db8474a20b11d432f90d391ae21d2837c04b20dd41ee11682fca0df08b4043502fa0360bea80bc2ad05f502b603580aca02b187c89d912b04ad244e113823506bd242603580a6920708bc17e406580ca117c8d84901894a41ba47ec457226123ee355918091d7022488f48e980764412473c6c921a5222627e888891bf023488448d58de64482404c15d10112336374907a91531bcc80a45bf8de616fa233c45708cd11ae22b846a88db115c236446588ae1192234c45708d10e46181839089db1bd4276485f8dea40ba386c6ef0e191c2e377870a8e1f1bbc38747898de21e223c3c6f10f0d050604681408273023409c413f811a04fa09ec08d027911c622c847088eb116423a413b811a04ea18ac30106290c6618083188147022c051447388b211ca429c407202d024e0448092909b217c426482f90be20ba413c85f104d2076429881c9027214c40947ff90a61ffa3f6c8530fd921ee47e887a803323f400c481991fa206240ac8a9102922be46f88ae8fe7237c3f948ad92062402453c9031159212e481884a90532424414489d914e244a428c8a710a1224646a88908f9723ac3e5488f91d6223a438c8eb10e112f647d84bc8f9323ec3e447c791f61f1a442c8fb1199220647d889c8d3f23a434f487f91ce1a7a25ec8850979125e43f849690fb21f424b487b90f6125a43cc881092d1f2643c849680331f2400c47cb8f9600623e3c7c7003144d622b85890072446e251919ca2231bdc8885117882a445a87bc6fb21ed43be262911aa15b1be485650cd870e43ba2fac5f52199432637d90c8a1371be484d50738dee41ca843c6f7210d41f637b907ca0eb1bec83a42438df6090a23ec45f08f9406622f90188f231be43c84a3786de28da3ccc6f90f311e4e37c87928993118426447198dee1c6238ac6f70e291c4e37b87128f2f1be43cb40c7861e031a196c3090659173e37d85ce963f1bec58f45d38df6174a2e5c6fb0b95407e369901ea0471bec81145cd8df617322e8c6fb0ba116162318584a03b1bf480e44f58dfa13d227bc6fd09ed13ee37e84fa8d631ac489a50ab84fe42aa83bc60320ed46e6035903ca36f19842ac88d391a6228e46a88a2a20b02240ae80bb220a024a8dac27321511f5e43187d6a3671e0c5d351958a3a46528d8c04b235f06d401751ad89d2125c239887b11fa21ba158c2b106bd235e45388d6a3571e0c33051a9857219ba8d3c05103d54696030806306bd468e3068660a34316dc2f550b1a16208628cfc27701354676234919ba11a18da8ccc047012d1f7642987dc91cb1b7c3bb48438c3e0abc12a43418e9214ea0f8c3410d3e239442141e983e2007c0f442c580d20b14054519783360d7a8cac51b0d7d464e1c0837701ed211e1a0885f108d45c61619176a05714940d091709fbb35fc79381651dad1f8647e87e09faf118424f448f9fae1d047ee448d861640aa243c043091e123424384d30a7a119c44bc89711aa219a8b8d17102a546463988794a31f)) (q (ReplayFast.packedGroup 6 0x488c84281eca80f488c0f7540590aa442c3c344358d8610d2a01c3790dce077c19753fd8dba4ff2a00c41d0899430e1b590c304314ffe1be832ca7fb0df438c53fb86fa1b7485a53f99dba05947a853f78ed219229fac28f0c914fce3b98648a7e312ac04953ef90ca21f29bdc45f08c24dea874c3830f7243a28c4c38123114fb68419079010d4fae1f5844ea7d3012c18d823103cd4f9e0c293d8a7cb147c84d53e38ee21afa9efc51f02fa4f7a9f0c35f231a0e4c129530b82ea4c2a9efc39502a94f760bc809aa7834f0489d53d9809e4f629edc04f052602629ecc29301394f5e13e8098879b10bc1e653d586f60ca21cdc39b04a54f4e02c9108a7a3133c28353cf893600ba9e6c2b925ed4f2e1358092a75709dc9d553c9895e4e6a9e3c04b23014f160e38f92a78715f42e5516b80ee45ac06947d58faa01da9e0d0c50ce90f363a283cca77f0c840f353bd84f642a29ddc17522714ee611281b303cd4ede14a861927394ed62d3859f0d7d46de05380a903220a748db53b386d20c629d8c7490c1a448a8aec39504ad0e66294839922b94ebe13f88f2a75b184c28c9191093d4eae1568099003602a29d4c1eb03d206dc19186bea74f0a6404d53a580ae13a48f38472a747011c9d0c28101314e7e252803f08cd4e760da839504b14e6e02b8474a73306d4129539788ce4e5644b8534a72721a44648632897f12fc9c8c11109ed4e3e44a938d90ca11929c5c44304560bf29c4c3690e194e1e01480c126aa06ba037c06d00dd4e1610c9383a1b21c3a9c0c1b503dd4dce8b1829a946308649698318942b4dcc50a80cd14612d6e2f390da9463032c5ad4a15946228529bfc45f093d28c651880d114794df61c0844ca6f7042427c537986aa0d140985377914e23ba8aed15d02ad4dd60d68318a55701249558086a65712c49955373942a2a8c0678ab0a6e302ec46f536f85da02a2081c103018d398e2a486e10ee939062b3842b0f2d38fe7318e391c7e16247204e639cc616342c78e849cc7398c2c58e6081d7061404e40e381d6038c0174b25877a0f0c1d88b5694fb2c945938a7d07462a02593cb25074e0eb4593510385164bb2596d10301252c9653f8b2507722cb29b6cf8d1b614d069a08da6965f4db459a8b2907462cba9b6d36d165a0ebc593536d87520eec592536b820222229a4c0ed269118f60838103005d18d631a848b0c794da68d2802e85830af4160835ea6cf084c58b53658b5209fc2d751b1893246c29b1c2130626074a9b0d0ff01254d7e2349055a0aa074a9aec81b0fce024a9adc59b23290436086802ea6b30c340de9194a267115c89953498dd20cba7d4d3491b453dee138826f1ef53e367c68fa904d63e1a7c6c26504c23e329abc25f1b3d36766ce858f1bdd4d56213842322754d4e02c84b101453656134826304ce3652949c6c925254d4647888daa69f1784566534d909223fa9a5c6fb0df219b29a4c26d1b254d1e02880f0a68b16242c58c70a68717dc86452b580a203d4079830925694d066d684e91b514cfe02c8474a67b12740a7825aa6770e6c1ce8792a673418c29f5337808e413a99ac7830ab14cce0c29331851a026a3bfc17b0efe007404b532f91022182891c4ab2246024a996c4e9265701642395329a23e036c1d7853c8277145409d53278c320962992c4cf23f54c8e44b853ca6431f7c049531f88ce4c7644b8536a6370a0404d5319868e04ba98bc127262b0c74078531382ae4c460148258a61f015c239530d80724832985c0bf21370e540ab487f904a21fa401c60720f9200610485cc8d2f1c9c276c5632135047e07f8367023e200440190af106e13b434b8316a61300bc892820306bd430e86184388e531ca4395849ea60f0e240985305882a1e1a981c5d911514c0630f91b4a5ff1c9c3d98774a5fb1b2438752fb883245f297cc3e708994bde03580a8a5eb1c7c3c352f38dc61cb48be8345084242ac85a52f181fa140c067811ea5df05141cf44358f560dbc38690e308694bb63098648a5d71c9c3ca52e98a1e14ea28cc519093d4b0622c92c0a5cf143c2aa52e58b6e4b82971c78d0ce54b862f687cd10e94b7e3968258a5bb1cec32452db8a9a026a96cc17b01354b5e3e488c10c7141fe027907ea5ab184c32252d3904a20ea943d287213d4b3e10c92cf0b254b4624e8646a59f229c41052cd80ce1102965c70b21c610ca964c04d03020272963c6f70c1148f632686470e5248f2962c49d0c894b0e14e80aa9197046c06a481d903a232a960d1090c1a4a7a95fc0450b1a410495ed05508d1446e22b85890d0a446a95dc525035d4ae630f904aa56f184c338529b8dce4a6a913c61f244d4ad605e835e90f344c443c52b38e5a45f2958c2630c1a4a8c93e52afa0aa0732956d1f508d1068e0d180a6a557008c07b52a9804a0952953c57d0d7d4a962918623093d4a8e4648878a54301142c7846ca53f21c443e529d809a05cc04b529b83c642d294cc6e50d7d4a5e023929582f6025a949c3690e154a46023903ea33f05ec8cf528f8946119a946c88111254a2e0d091c4a5131ccc2128792a50f108c0ab520980864822942c1a122794a0e456874aa5032244439527f90e2203293ec58f207149ee2748556a4f30d7c093918aa4ef044427d50398c1a40e293ac05f20792236233888d0a0d) (q (ReplayFast.packedGroup 6 0x4fca3a8c4af261d1a6e28b87c88d33015c88443cf8456521219cc30906161002199c30f0616055a183c10b020a4d1a182cf0102ca3b4a17fc81f10520a9a00cc2ff016a006412e8305094a522c13f92bf182d0bfe00c8279183904fe0d080a682730ba4543401980322f8c09f83070606129401f948f016a30945da8265227a064417f8c0729022cb409c42ffa91e02d45da913d027e309413282ff03360684624851f090230ec27d8c3509d2261c82e42ff827e513c1818301094a00fc60e8c41184a523413280930fce21441e7861925b904fe09f87730a5a0c1c1818625094a00fca4780b5176a522c89e914b0322319c60382ff0272203430c886523e2192a17fc427016a2ed45d683a106720ccc34d869905fe0c1418084a502b602440ae8bf5257e305c1908403237a2ca43a88905100a0474513838124bd319e89e81a128c63124265857518ce30ec382846710ce224428284e928f504fe252803f291e31049ae8c07027e20344329476a6bb02d45da914b227a522c182819b29224d749db8c16a6bb129401f826126ba4102a48cbad05fe056c0b58bf5017e4c5c8c6548fa89e3072a46c16f1849522e62784831769486e294921aa3d309648f48254a6231864988538180a20c849c0544f8032513c5f154898e0a142aa43c021005a079aa42c31b03d1520e05f8158a8eb1b9c85a54738d461acc2d7546f8dfa04441af545f8ed24baa963c6fb258d073e1828301039d513e30c82ad23060952a11c61904b231d491b52bd87ae09620e7d2bd039d46ae25991aa974716dc33e87831745507636f85aea83704948c553b9820a0ac29d9c10502594ec62c3873b0c994ebe19081e8a55f011495753a584e24ec29b1c04126c5472e25391caa25702348955121811a44829c3c4ad27492c9e9c381a8964b2c9459352f186ce4bc28f7c04523dd189e24a8626a73b1284a2741ad86d206b29a4c7a928454cb6258932ca67f00e48e04f7b84d23dea98bc049262d4be61bb92f8a3e701148f952fd806e47ca979c28b23d949f6251927c897b116c25e519d80864672473c30111cd4a86141945ea4ab10749be48a98bae22a28ffc369283946f602593b8a33712c499f511f8d924eca880c27b273943be25192a0a19b0f749794ccf86d24bf265cc109260d325625491bc9927058488f48d58bb62352648c4a3233611a263cc3e9283531d630c93ae98db1ef48884c0f8c424952606c37b26912f16084910097831bf487748178db2433200cc019102e0a3c00c947318821dcca3c4baf8c32192a07dc0fb03d1006600c88178162307200cd47504f200623e5c51f26fd00665e0803f0f964c0462f947b08ae022c183830500b200644379109189d1f2e30c8bc517822ebc3e584a5060a0c046078c5f102e30341358c4f0b1a415a40bc03f08ae022c1838305060201643e38019102e21bc8848f0504d647fc0e84c0f9086414497681bd0eda16ba5e2c07317822ebca398ccf178a51cc01f84a508ae022c183830500b21f1c00c881710c221bca378469221231e42c3903518bd2f066078c6d015e11fc5e04c0d981a31d4640c51f196d31b660785d51971303e13c803f08ae022c183830500b21f1c4308619007e12948f88646975f32045d78c9528e6324c3e58c0f0a3e00fc2528c6d192232de22f905c98db115c0458307060a01643e3801910c221bc8f99109290631b25d7cc810c3251cc64987cb181e147c5d782ff04f2191c32486df0b361d6c35f846120b932060588c80978b32dc2408bc4a9074c0462f47cba90251cc01f845701160c1c1828c41290630d402c87cb101a237c2b78c48a90702bc2408bb4a903058c612547f88360b1aa3ec37708a151e630c8648a8e7115c01f808b060e0c14a3c88610f8e01545da947928e62182a3dc4811869155e2878556a8f300fc252947788ce133461d5311872a4c440a85475815e2ed2a39c481007e115c0458307060a1f1c02c8c34827f059409f4cb98906120465c5471899a4e7aa37c03f060a0c042c6826b03a151b637385a8a8d70abc8ae413f860e0c0c09f4d779aee19b2a08c04b282151a62be85f920454efe02893bea8cf0c14180803d03a144fe0bb913ea8cb056c8cc527d84c649f2a31c51f02fa153aa30c27507260aac129545f8c320e4c12b545d85320262a2dc6130cdd5166432939ea8af168c0f5545587121c5aa29c5b711f95146142809ca89f13348fd544d81c200baa25c543093d51263e988ff0e99511e24f915788c2455aa22c17b0a3e025c04d801d0042510e0ab824b093d510636d8712a0db187c836543f88b2143c25687c88c3b19bc339842b0c3a159c3ca543d8b6a4e6aa1dc7810cd950e630c8254a3bf053c8ef52afa55e11a2a1bc04d013950d60c891c4a4e7143c93954338c1a19dc31b48fb91f645f28dfc4130e4a0e348df8786835b50740d69292a86302fc0a8522f895a48ba980c2af260150be391874ca85b1b2c391862b0e95461636983169fbb46147ee542b8dd203b493848a983f2195445454298d8a179ca13c3730e155096327878690071b6c40154238d8617a4385542183ea0862a0fc6cf062d50763648314a8370ddca0cc6e32169505e3df8383208d5056072812ca82703940c353898d924e22a08c22d03d5503e36b8712a81b195c3d387252609502e38f8788a813) (ReplayFast.packedGroup 6 0x53caabec86110da55ec23f8e26aaab02bc2488dfb17ca2fa4252808908ae097413782710122387c711822f260206d49c582f705fa38cca30829d05521114306835f1c6a19e423f8e27095e5554434886111ae21b4a73866123561d4428687811c5a13942b6856f0322067471591211c25555625294f3a41a38a2248c0af007e1294aaa847f1c4e124470f822f29e6024c3ef87e310da2194abd8e2b28e238a2abdc56f1c5253b471654f380a209cc0da94a503ce0bdc17e8e23063e106c0b7957708991246057955508fe389cabd8e3320c22184436858f007e41b4157861f0b6a4e6c24884ad29e638b48ad8e350e8215bc715557b807e41842c794a12a5255e671a95778aea38aaabad30b1c25555613782711c3e5554711557383da54461849510aae30abc89d54498a3e08bc0f491a702ae0f4417e53af80ce406a8bbc2af22ed06de0288321275e4efc01481b7213a03e2390d30b093a457225dc03f094a21ac3f4809310c221b404484570c1a5284a9494e70ea253cc39084bb0d9e0f1ca24556f84e60bda1cfc39f10851e268858788aadb1ef491151f190c647c21cfc2b9227645c413a8733073d55ae185830d04b555a630685890cee32421e7c287079d4e161b99384aacf0ab417b556590c6483287fc4a5192a43fc8ce55638b1e18da87ac83721e9558643387fb01b9557e24b955da0c614f2aadc29d23555566184835eaaaf0a74a4a5555845e52929e3c22d278d474e14e93529793474c9044bc797922f1c1af4627894a1d040b5862689e701bc279847caaa7140c38755518c1a19e4319554f8c1a19dc319554d8d061d0c31a554b8df219caaa0c275055e210c17a81b12a8155263828b448c4f189c31955478c3e51aaaa2c31d06bd550e014801f01f1550610794c697ff00fc2528bfea24719e43069122a993163ca649060a2471d0c0b491228c7319e431c553f8b0e4602a50c67929414ebe14393aeaa7b183433b9134aa77183425b8530aa7313a42ab4531811221a4430886b11921f243f4863b0a62024aa9bd21b02b154d62c3846caa6716d48cd5361807e1294a38816f26c14e960b793a4aa6347d4947552f84ea0be22e2c5c520d954b62da906caa57081c9845529807e129443587e90126218404484570c1a539c29894f2a2cf117c9bf86710a3214748b355279d32133474d55259eca49cc7b6548b8642522aa91c17729314c860ae950d2641457e24e84c922bd54862c39380aa3f05dc89c50698c1a19dc834551b8b12546aa8ec4a5007e1624234551b894a00fc33b9452a9a702f4a69551982d61d04891469b895a1a6aa8bc463036e00baa8ac2090ba1544e3118254aa230ddc1af550f899a4c8ca71550d89661a6aa84d4e30a2a5422906c0432419542e08d816101a95426a738860aa0f19ec3069209211a463a335c66b0c1121e630688789133226431a5505a412225ca8254fda0c2163c13694fcaa0b145426981610a6d540e272856caa0342348ec54ff84ce1d2431a54fd8e925322a7dc5b7140153e63a481670a751ed63da90aca9ef100c12383fca9eb106c22554f3894611a4a78d08d0c7553be05e802ea9db015c91754eb8c1a49caa74c191227d539e30684af0f91539630684af10f5538e250933ea9c3099c3a492d6a9bf107c3cb54dd85021232a1ed43d0cd9536e026817f0502025299cd33910cd536626984d11ea1535e7af92091d3d53567a887491e49534e05f81aaa24f1334687484f885e213a31cc60d0c71013e027827d224d485e2bc92170b7d53460da827b063607ba33ac6f90df60b0c30f8674a99f183433d94b8a26312bc89854ab824e52aa898c5b70b1219ec30684a308d2324447e8869059644c29ebc04727ad533627489eea99714044f754c990d2232431a54c78b1e4abaa62c41d07d61122a61c2d911f9530635c85a8a97f163c2c48f04a97b0eec0d640c1818200baa5dd0d90e1552e6022858f04c63242a5bc309061a07b2194c1db06f20fc419454b58092049405e80f2a9670d4c0d554b1846208941af54af82ea055aa56c10506bd52ae18f9346a94b06d4a5254a990da4422a53c02f017a46320a5c10b0295529613d93bea94709ec8a154a18c1a3242a49c04b0462524aa4fc02903cd4e0613d9380a93b1e348b8518f84ce463a8b9c1a122e54b5e306867b25ad213e13386870e86213c31c52b188ae4ac2a4ac1b52929526e0bd94998a3e153aa4bc0450b1e49f440e81cca92b0e5413d8252a9270c7c0f35491919218eaa47c28127b952360bf80f8a91702fc0ba93468d37023434d54838a4a520aa42c39507fd520621181aaa8f7163c1318636a8ef0b0c97b544f883a11220a5c423029606aa933c51f24cd4d7602f806b0909499615a80ab083a0be2404c80924ca05ac76f526590123a1a0f2c1e524c9469e00e91a6a5bb08ac18f81e8a4bf15ac23e5229963e11fc2e64cbf831e520c0c64c67894a00fc0b28c4920ca024a0d1c0670345312628a81650a75310624e8648856301a41584c3b856a02aa61ac6fb0dfa305e035847c980f301c0b7816b1d25301e79381691d353006797816f1ec52ffe0b484d117eb024c87f8466976b4824405813a975b2eb426984cd17fd2eb660084d1197d2cb614787730c992ca667a8d11144f482487f8c94920b1864914480d9ebe05ac74f47e7851e)))) (q (q (ReplayFast.packedGroup 6 0xaa44218255041a18842e551a3855610f417a518789023bf4258805908ea44242da906d1e1111ce12e83050c4a11cc8c38483020708b402593c7036a51849f481e706120c8c2d486ad0d72118c2bf91cd234a00bc8808102a30f09bc782902389060c12313c54b09b911ce182826f08e6120c782459d89a238a2239c22d29490ade15b835e879f0abc17b432ba772029a182c32b060a129401f84730b1211a4430886d079e46e415693011a1a02a468c805322110f3e01f84a508e61624234832b060a33c41e7926526023462239c32b060a11cc68a822f09770ab4ab7449182fa4f921e7c271007e1294239858908d221a4464886510c2175419583050c4a022422b8cf11a124c0468c860d0cee553c25b873b10fa14342488cf5079e12ec22b9161213a518c2b78d012a1a344a1e7c30504e234242488cf50a1a12942c4803f08d221a4464832b2602346433b860d04ba21840448457079e12ee688862724e6346c2b98d12879f0cac1e78305092233d42528589007e11a443493011a3219dc30681b528c22edc5dc88670ff6235c43085d508ae458425d859d230e083c11190232a360d7c686901909e6044468993df2a1a34028c3c1e9234e0c4406d80bb1a0205f484d44bb82ba34042ba856f292a346caad8d1289230c1419593011a322edc5dc94a50976083ca8d8d0c88e70c1468a8473092145be22682faa2cf3434480cd0f265a344a248c32b045e0c1401f84a50922024c3f1886508d24a3c2c3918100a2167667a84d11a1d1246195822f060a12446888b2902de52946844491865609cc980822f060a00fc2528cf11a321244684816919ea01448c0858724ca11a2239c30508e6345412e9213065511ce14e827104ba0cac18284a50112115c6788d151a1208bc98081b5277e346467a860d096e0bf42228d1b0cf211fc68680590b3a3444904886910c2235c3f5886d0f9249cc8d1935308e6143468987810322540a2cec56f1a26343c8d590d32659124611781b5277e33d45db8bb902b6057468094492202147c1ca85a50b3a188c0ab80c50d7d0cae248916f060a345401f84a5060a3414137906110d61fa4049815b10d2206c2c78bb71772124415691b9015602a46868023004a009c03391671a324d5480d89010655459e01f94a12a52461a248c491060a33c4182803f094a16242348d0504de55a468c82af10d61fa4049886110da175430f866f0b6a466c68685c9275e34240b4816f02c633d46888d01227e15d48b353af84ea5504221823f05ed124624883051a2a33c4682858f20c2218443692651a32171483695331a19499601f84a508ae5284a9d91879a3615d46884491860a09bc6824305860a12448b7d1b9188b17542424491a2de02bc2488e1f17ca2fa483588670ff62184436903310d223242c4803f094a4c0413981b51c66094cab4954f0d320e2c13880910e76389c71194951c2612ec6fd8c45192638aa25dc1b528c2529411184baa2df02bc2488e1f17ca2fa483588670ff6218443688691192162401f84a50112115c980827305520aac719860d2ad219dcaa7869904e2024439d8e271c4612ec6fd8c451c56189c9398e350ae638b2622ce2909a2046c06e80d5062202ec709817d072a100225dc45f036a0144a52822b06be01bca774491815e41ac43587e9007e129413782152ad2024ca638e330362187c42182af0cde09d42da8e23226605bc3419578860b02bc1828e2f055a4bdc2424305807e12942489265060a08bc25d80ab01520bdc17d802300360094013806900ce0a1c20e8c450b0e078c234886b0fd2024c0ad916f120315bc480516f980e45940784c45a58e55ca60cc4630b02127a31cd0470e2e1b6c2a744bb855a1242182c4a50922499401f84bb23720c142c7906110d221ac40d87e90fba024c0ad82ad015602a4011801b00d218e4029832b041e08dc0e980770622045c06580f117f22fdc8cb8808865702a4033801b004602ac0ad82fb06562024603902b088a15da31cc0a900ce009c00d80230156056c2ba856f0c72015c1958901041e17fc0e980770c3a032c751490185ee0bec20e81ab0a3e510a195c32b041e44748b781d286570bdc17d916501e2491c1bb832a8c733d3415c912d0156009c033861d0bfe0bec20e918703550c1601f84a51832306c77e8f0905720b1489680ab00ce18e478093af10d61fa4049830502de067c8cb8ef920361d4622182fa8c730ae40558191225a009c2b78eff1e064e1c28691548977115c252849124ca00fc044860d237212ec31c858f20c25284430886b10da1fa43a880931012056c603902b2a4a1114156952e8c733bf47478639144e3c0225dc4912372183422b84a524ca00fc480858f20c25284434886110d6206c43687e928ce024c3a895552a524f247b28c451886311c2dd84bb055a074c054820f00d2019c22082faaaab056c0448f4524e605947a391391db51d462ba8f4f0ade1d44a79cf5b09d23db2480c03f094a115c77e86391e0224049d7d4e31dfd2406306808910c221aca7392730fd2145478180931da6056c89c4639807e129404484570aea3c2c2b78eff1e0653b4437886d1186539431c850d0e762402932c25d04de49941179566a4cb499460c8c1b055a02a49d782f6892302bc25284911bf655545138e2b08fe389cabd886f10c6) (q (ReplayFast.packedGroup 6 0x24142c384690ed6289cabe8e2a8ed700fc25289050b0e11a443390630b4637ec12e80910ed638ac30c84d328c31924480c73b0a7d1dae70f861904d61f9c71144d782d2342211ac4a5007e08d45f889010ed624142c3846910d61fa404984d71ebe05bc0b28f2b1dc60a3c8d3523b8ed215da8d3c619234d135e62a8c5102b601242b784d71e56058c77180bf24ce44fc21181af06920184092906f24754ee696f91e88ed72404912876aa55b4dfc2424901890624028e9c64d0c8e414417e82f70c2a505c58f860892032fc43b58235094a00fc9dc92ad120a161c234886110d61fac43687e90126056c23f8d0d1a2205940b78d011a1202fc14789010a4a054c302819123a60bda956c76b2772129401f92ad22cf161c234886110da11fc2b79166a77302bc3b5533f899a34423bcc6d70ef14ab64828bf08ed71dac811c4831c5d2cb62c3890489af0a3c0c18773165a1f9c8118c410c2e135c9da4fa184f219223b5ce2f0ed638a269fc16f1c451dae5f88235094a00fc23f8d3f19e2389c7159361267e388c430886b10da1fa4a7680931c5a059470985250ed534fe678856f08fe129401f8e27120a38b42c392ad29d92fce24e854e97e34ba4241807d1edd0f2e03e8e30846b129401f825d046a34fc9dc805117e208b404882fd085a4f1c2c3846910d2214463a8619036a0e2c32481e70e760c441e54bf19f4248949dc8fa11a7e08d41d0825d17e22fcc63a8619036a192448294498dbe1cb49da915723d2149c24f53b99f4208d41358f049f43120c69f8fa11a7e08d413591a327714f968fa932ca773387c7d0c051045e168c8c04d3f846a09ac1d0807d266a3a147d086ad015e34fa99ac48325d301f49dc8e30a34f0e54324876f2845408e3b98b2d0fce310430a92590b5d08d611a902309063caa811c2351a1202bc711423580fa408c8d38235045a120c024825d18a231547b78619120a1924a3986df0b5e508c8ab81bd07264694a778912a34f1204241825d18a2315417e843d088646948d35023a04638bc912c0af1a29408e9f292252046024499a825d079d468e0578d04879f129401f8619120a19242c3859b0b421cec3ae876908d2218443380af0fd621b483182f723460f3c23f8d11176e2ee4686829d215a1afc9a9932b25d206442728d130a4215b2a21cf6102ca3b929f2d225277301f48a2522580fa38c4912817503064ee2912c07d1c62408c9dc8be917ca02fc912930aa7730974252803f1c56384c30c89050c92161c39d846910ce418c62453358c0a2412912d225266a2412950c2ab25414ebe292930aa6d304948e653358a4e43ca8ddc7550d7d461e3b9864aa28b02bc68b50f98d5e136a811c6190fcd135e26b854e980343e4688476b9c560594aba4305896e145c0ca933480fb01f493a830480fb408c03e91bb0b1200fc252846910d2232443587e90126461c01f84a523761624234886b0fd2024c430886d060a01f43b58c07180205a4240856f1d2e3a649968e9c980301f401f84a523761624234886b0fd2024c3b58c072ad23a4c797815d1dae15d415791770a3e15bc86291448ed700fc25291bb0b1211a443587e901262184436956900fa1dac8cd85b526d241b46005369807e12942c4846910c221b43b5919b0b6a46ecab4906d1eb215bc9d7476b807e0c148dd8589094a11a443587e9012601f4ab4876b02de12040b1815b1db63d147a680bf0a3e427c93384230aea15bc912879522ed1dae234886110da3cbc30f82af0cde16d48cd876aa30f388c0b78e2b0aea553471a5023a3760c14811807d1e564da48c39023060a01f431286ad84e61ab29b4cf2b094a00fca5f846910d61fa4049815b02de058c0b48f5f1dc63a7c89f9267017e0124211856f035e0d24092923aa3770c1493a827104de0c14811807d094a00fc8dd5213845a012c9e381b503ce1b9c86b82fc8d5b08b40259265278e06d40f394930dce16a435684630d6615fc8f48255017e0aac9b451bb9c463cac77c85890ed64c0423480591e5e52a443051879d3e2ffc7aa4b43871204b25a0c35f056e0bec406c41f0ce11dae2408f22856f0acc15b407d860a49d403e4473850e040a03ed02300fa0a1c1828625020501f601f84a508e6408ca5f846910d61fa4049815b10c221b403e862508a60c1413a84811682461c5a1880d2ad21a0c8dd8a2702ba1dacaa0861f088a51ac774476b84ea3d8c7bc8ee7088a1daca4251bb9d463a942229540901b20347a48f55265a2d162b78f66968309d401f84a508e6408ca5f846910d61fa4049807d1c5e37ecab4815d1c66551c70944e38e0a138a03ed023060a11cc252803f297e11a4434886110d6206c43687e90126056c3128453297e012413a8989090246ec8c38b432426083c042807d039a074c89281b10622210ca30802f01ea090c05e88031682244c5a285dd18a9484e13a82fd2426111462a868318d54ebe9968f6aa30f461c78251bb8c4a114ca5f8275131238bc70f8be92ad2484c719820f2376210a98bc44505f94a3e1ae834b02594996184830d03cd11ce1829275060a097423992650c4a1754081c22d294a040a932c473007e12942c4846910c221b41378305230e387a909c0492346484c011807b00c6018498b955901e1484e0249125234f01248d18087024e049403d835f0372) (ReplayFast.packedGroup 6 0x4d82ad9d3d321a7434cad755b18cfe16dc5c255af8cee16dc30684af0cbd36f66ed8dbd1bb21624342845326ce3662ad6d09d0dca1ae426d55ab87d63e361ea82589d771b7c75d85b09ef73dec7c655a984c209a47cf55a7ab4a36fc2678d5eab4b13442668d62ab47108412c4bab97522dc45bbcba917552dce5bb8b7117522dca5bbc7a30f4e1e7c5bb4bab8f5a2eaa5d4c7af0f4a2ea25b9c7a30f3a2dca5d4c7ab175156867d68fbd09a63acaacfc2f106fe53d2acec7a30f4e2ccaacdcb3116961e845a653e3807e4f8a6ced59b1b394f8e9f18092ab3716242c68d9ea65f199c104955a8aaf13a4a38932f0aad03ae14c80ea8b57186431085aaa31f1834253867b231d566604c801f23d14a9e2908523093a1e3497686470cda1d8495354bd8ed24bb2624c4a9189152ae0bc93d88b0708142c185cea94f06d4a53532ba4ea08d28f3c4b509d2479c99552698bd24a4a084c10908ee04c493485cf00f60204102802ea35f0e0c36c90f98f861c5a7c5c7ab297936de18a92d304392c961b380cf06312a9e553826504c23e2a553cfa704d63df2551c4dd017e52ac5518aa12102012c8d28aa701da04941af94b1036607b401786e522ad2a9e26e80bf15462a84840924722ae46ba551c6a121f12a8635e86a909b529f653e8b25154e2a841d28aa2954f0edc1d58aa69adf014419081ee820f041408380a69abb36dc6ae81611add4c661ac9318ab2f02a421380a6ab2b1c941c655938abe127aac8c6db0e2d563e20f84190e7149961399264ab1b0a2c11785a303d1562e3098518a44f0c34185922680ff01fc03c802eab130a0c993c30d06164c9aac3c6430b614aee0bc92baab0b0d3c1a6830d0616094c12c861f058d560e30c830d06160a1412c5571861a0c2cab8433983060ce295dc34d06a20c2c187815125760ccaac0c30d061609e49935265845a499219cc773067155fe15c945aa2e714948b9557d8746431c429557b956e0ebc553557982fa55caabac34306a204c2ab9c51f0665559e079837b01f102b68ef80aca4571684915556180a24602901d2030a9d556e2c085cca1431b948505559a5a60c52a54c001012541a6ab49069000252a4460535b8b424d6a121c243278655562d981eaa28b451443a51d3845e168c8e95551aac2119a9f1d3e30fc509d61568275072a094a51ad2771469553643988a30aa94b862c685b7042a4b82a41c1a1290552be05f94aea583015c25792c0aa8f41acaa0d1f50d3154ee3a09550a4bb49749cd53c98b6e19dc10a858b25c34b849e453dd851a4f723eac057042a1f54884553386e60862a97c6e3066154a6000922e8bd71c142f54637903a18daa93c16b192a41949925525895e1e0ca8dc4e90ab5540e0b193cb807a4f2aa77c00f221153664c081c7131123ae2c588eaa9af042427d548584e209bc7c5452f8a5e1192468c8cf11a2218c438846900024422a35c58d2011518e156921ea88f1e0c5ca541d88c6126c324941d0c8d49960259264a8371634a2953e390ca11b282ad1f30b1a4152779c15d1de53a363ad876d0c82511a744ce8902c605bc746533589d211c293cd41b24f14c5e62c8c5d06bd42ee85d83faa5d30a3c98b5167a9b2549a8a2c8d70cb9433608281aaa17f1cb4866917d07c603c269fc56509ed23ae137860d0cee23aa3afc75f27c52fc60ac815307aa0f7c17e46ad84ea095226bc6ab217d11ce26b8cf4879f34fc71543cb8dca136c35c85ae820708d403e8103079e0f2c9748f5700fa3cb42ea8bff1d421ab403e84a5007e3c1c8f9886110d621b43f4809317e212048a28f4a879f0f3c11a85d508e64ba2390d09d0d72137a1e7c103046a175403e84a5007e114c97483cb22ce47cc430886b0fd61fa4049815b079e3d84a218a270e423a82909d2bb02ad1c8613a83950e4250c414e848103224d4c7a543cf9eae47cc430886d0b1a09d44c484811e964cb49e983cea2cf01f47834b2987e203da23ac4d1099a3b42081c10308ea4ba4594825d24252ca603e8b28a0f754b48cd44758206097411a807d20f60f2c62e8ea118b2459c7b0920909a6219c4488475009608b49c582fd087a11148e68f771eae496e08b948888eb01f42528f071d423d8423a9208a2cf01f475084a509023d2c7ab920d10c221b48a2d32d0ade3da283dd1451c612afe5368abf0bc22b02801c4d309a2400a480c05923dd040e12e82350baa01f41e58901015e345c08186ac87370aac1cd4bf19e5a05bc7b04b299e5a09ac7834901846a0f2c03e84a5228a3c1c8f9847590c221b42408f4b096201648f784752a5a3dd21e7cf751ed2187c28c4235846a0f3c8b389011d3e289c7af49019652459c5f883cf046a09740488e9f244a3d7ca6b886720c62404795826b20f63c12480c4a504ba134c4808619234e1924771873b0a2a14f2480c9010c99459e594916717e20f3c252803f120a161c234886110da15bc7b38f55265a12047a4507b8c3208b4025907b036a496c324516796520f3c9124b299c5e0f3e24183ce8ed70d641a3812c879f4cd411a876b015e518c1e78b29007e12948b35467a612081c1af43cfa8c64cd42d182350ed602bc12e809128ce34141358d090c0a0f3aa33d33528c6168c11a876b015e341413586190fce34229f2d3e52419518e48293348ed733c4252803f1bf6))) (q (ReplayFast.packedGroup 6 0x2d0658e8913173217541bd830903ae078c4fd8b150df6355c607944d08f2173c2e8861b16812c765cc80fb1639484e04883b117a9244e5cc80fb12262c7617882f303aa094a489c5871732244c0eb82ef162a1bec58c8d57289a303c03d84792a2201c420e80aa9633161c58e8b189aaf0dec09649139732355c00f80511225355ea9f8b989a630394813483f9a6220fc6ab81671ac520fe0af883e9a6305a47444c41865a1a9c0634b9986f642d43508b992a220dec2ea8c41010a08fa620c41f06f642d435293fb28ea175458a91770b992e661bd93d501c203a49fd947501f62e64b188c0f16290546909815098572b2455483b31509303e1028c0e973300b424d8b9905e2096a5cccb150412126c016825a963b179c2f18976963325e450485e513f52c5658a8b1d17362c645cc40fb883203ec9ea837b216a1a84a8881b9188230ac2244c4186f60c2422f806f289930ae20c837b01f642d435095110d4606e415492fb0d4a4f541848c2b26fa04c411391a5289a083424d915b0906172a615d511037203941bd83090262469493a944d035e126484f4c0f8416513226bc069015112ee69880af1cc103ee1bd8419089206d41398913064e303c26b80fb03be30ac25d81ae985710642b9937c81f7112413980fb278e4472607c37b222a039437393c70251135e26b837b083211240da82730552244ca898c0f25f5135e1bd841908924df4a8884d70d424bec1969115227e427c13991e12c861f046208bd3188e317461582710e922a2ab21cbd3188e05bc6154c0f86b60c9c184909f09321cdc2939643289a1afc0f1820b181d590e24c849d289a081c8545411894e12ac6df531988ee13e2489c37b065a04a4373941083ff0794a3a41fb86f60c241af8913263207fc0fd944d81d25132b18c1ff2c61590642494b6ac7f4e74919922eaa1700d4267950aac7b08542c680770fae11aa955d08528824aaa44cc4a7233248040ad825d113214fa5d3c67d0e0a2e9a320c6410ef519a624e856d0cd258ee21485730f2531263a08c48ac73134c98f55bb88be56ec48446518ca24e6ab1bc4a508d1512630c827f18ea06d432394490c9155fe11a8db8a687184c16282b92afe4d0c0558671205a1912b1ac71320e61b5c322563383b61d4ab18c1fb005d58be36285e30e1558b63978790ac5713a428255d58b1e5752b14c313000d589e01f816f248158960fe82c6ac471ba40f756219212029c03384faac3f431421581a9035e46440858156a9e753cc7a7561d870618e2941c54d07de1dea8ddc6c925264a0c47741d38c32095a0e5c1cb247e1d842d0864c8397191c32485a10b3646ea003c1d3000e072a8f4c73723d15656b0e8f832b2a348ab0ed61d1f8a084469d561d84260854693561b8b1e162c7f75619809a40fab0bd32d23ea4182b0ac5731e61584e22f8484a25344a47f35611abfe3ceab07c56524ed583635c86b30a555576aae88c6ac1752fcaff8f6ea71f1284266938f0a7d582635186b30b61581e3e18576ac0b04142b381aaac071b1c03a850321b558062ef85d716112c662ef8b18962b2c54b008b170bb22c6ab00c5e70bc22e5a9a6d34d0e152c562f485dd0bc62c529a8d3510e1557feafd8f070b1a3cf2afecee5032a3da2afdc5890b163bea2fec5fd21ed57e632995f0abef57c4afac64f163d55f61b786c92af911ee5e0802f08f6044c27d55f38cae57c63c3868f2bdf237448755ed8d1e236c45b88f10b7e1a54385543782fe50daaf5c353068a08e2af4c04d2085579eaf390891ec9579e02690431eee3d04af38d1b009a4a7404b94db1dd2056c79885150e923d6ca87c4a12a1d579e8cc9089253a536c0ad8f651dd23cc47ad84a10a2a13349078f770e9214f444a886521de452478555e585020952af1c6710cda578610485ceabbf16dc4f555dd948e287c2f48a48abb747d423555d98176057c06a55d78176010c0ae90a7273d575613793e2a86f0a64a1b55d38502062aa63c4a3298d5746862913aab9f22dc46d534da6a21a3a887c7230e964d34887475386f250623a7c74f0d261d4aae6c30906f20d7a878c41d035d10ee2fb9204886f10ec19a843696af0f141d98b5697531b24878929296eb10cc871929296b30e941df83b716b12dc65b98b7117522dd2ae5c34706b204c26d1cf2d1b2a3dec6d155c9850a5662ae3c6190c8957161089595842e3c125b9c78116e54f8e25293e2aa77129ca9d55278952549a34dc4590d3554162509504a6230a0c988538b850e4e2a914c20924514a1e05f9286964b1b5459254b7882656529a4c37326914676250919ca36f12cc8db516b806a45aa9d4d4b72751570e397849e8fb71f343ed55c1817e4a1c5514557895a155a3eac0370fa956fe3c5866ca9cf1164a73522b8b3648aaadec469112e14ea966d12d058a4b328efc2850c32026424f801f23be0962addd1df093d4a8e30692a32071491614b86469ff719b46bb9190971b42048f14b8b84ba55a25b4d1470c3e0b0c0128027093e02ac8ef913a918704440ac487b83aa4912297c5890c1a128c22b88c310c621ec297954e96cf2e2c5b38b690f5a2e325b3c79f0f4e2d9a5c5cb8916ca1e845c548f384f623ca7dbcfb71fe63fec3448fb29f6f56ec7d886831f6d56ee34386851fed56e691180f0ab6f05bc9e555b584ca) (q (ReplayFast.packedGroup 6 0xdec0c380fb06a611220ebc411071d064e1da942e81f7064c2ea93fd0326061c47f80fa8213250401740fb94e21d9453a941303260adc2ea882b030e03ec1bd8109216a1a942e685cf09924052084ca710eca29d4a098193056e17541bd8109065a1a942e78481025d042623c81930baa1d940eb882f06ae20ac0f080fb28560decb22832701d20dec18489352a2e00b42d98109122511e60c3819308f223fe2ea8085213111e6415882f14e21d9453a941303260deca0c90eb056e03a42ea841d08f206d457644778cae0b5caf84193830e074c0c943918cae4c120e9c7c1089d064e1bd81d325361d9453a941314e220bc20e8405105607840c380fb2856113c3cd87c311fe064c5488a5f153e2a6c54a8a990da22a1c534942711da442ca0592f50aa2154c3298a93152e11dca6b419386f650ac202929b11fe0e445548a6115962af45638acf032629bc0ed80852bd50e461bd942b080a4a6c47f86cb14ee2b445558a6315aa064c53f8a7283271c8c18186ef03ea0dcca1388ed1092442c420940b03260e4253bc37b2856101494d88ff0d960dec53b8ad9150e29e40fa8373284e0b4c47a8825043e2a260398130950f0dec94d8a7f83b629eeae3829a94ef18ac32b9117121e237416b868c91ff2abc56d8a9d15862b245698ad70e4a1b4432b8787121a23c4a138a77010a04c20e9c76514ea504c538882b03c2061c07d8b1d0b0e074c53d88ff089e19343cd8a7f15162b4c3168a8694ff29fc3188a87a7324db253fca8d150e195c88b862b2bde1a3247fc0fb105629c43b28a752826061c0f08b1d03a629ec1668b1d01f629c43b28a752826061c0f0882b03a629ec16b8a8683a731040e98a8b151a29fc544879d2c8223fca168a8683a7074c9cc8da2963b1d9453a941314e220ac0c380fb18562c72620d39927f52c76786837b163a2a541668a8498571d9453a941314e220ac07d837b18562c769cc9474951f18049fe4a7b951e2a741d98a7a959f1b1c3668ad694eb34c453a4aad8bd2509a3b2c82f083a03ec1bd8765093a50540aa476586f6505441580fb105e1074a18876527a929c6417841d01f60dec0ad8a71286204b253aca75105d29c61bd942b01f6061c415844f0f8229c4417815b14eb46649bc4a7182b63f745f98a7104ae1d9414d4a71a4164a6c3244a658b06173c231944c926b0c9c07080e906125134a8b849909364dec0ff482f830e0dec224482b830e0dec152c41b0891079620e81aa83af0dec0708c40836706e4a88418786f606cc85a86a11aae038407480fb0612061c220813100f60aa40dc93cf04b5061e0d98c7927f6061c58e8a7503ae079441582a526fa4de42418ff7265637ca415c41f26f90a9653887a90f3a2b52106ce65046a35520f2d25506f606cc85a86a118f24feca3a8d57030e29d416480fb128e2ab45328ad1158e2b5c0ea8411153602840f2820d03e6303c1538655159d083653a81871aae06cc9fd837b28ea2b1c63c8ad703ca495453280a101f62ab420882c903c22b6432b82a483cb251c415882f116e24444549117159e2b6460781e083ab038407482ef083607ea0d9c37b285629d40c38d57064e06cc0ec813100f607520ecc93d26f624fc27e90f9128d07560da944c836706cc0df8d5701c203a40c38a7503ae0b24a15837b03aa07640ef820d126224f40f286c72c624e140fb894283ab355c074837b2c8a4604117808503aa584ca26420dac8a00ba0f2c93512622d0449e41b39aae0c9c074837b0612079437b93fd0c02181c38b85fb088204c40d98b9900f60bbc10641e59aae061c53a81e49987182424245c9a58e330a0f2c94701c203a41bd8131010a01ec0f29180834f22dc2df4187834e03940c3907f27a9069e07d837b1aae038407294310b92069a0fdc37b2a2207eca9582f69abb058c76c4b99836607aa41fc83f17323a240b58ef2973320fc6ae4b4781c204b258ed1e1212e4f5253acb47163a056c0eb837b0262466453a4b1d82b650aca4c837b025a056c07d837b0612038484b953f2c862c74a884b4782b60deca0c91e121d6056c0eb80fb06f604c43e09255286229d62418a74968307d4a9983730d8e4e0a58ed4310562069a580cd9d1b852bfe139939894eb362c77181631e55123e53a848f1e5929d63a287431fe129c65698ad70f462b6a489d15f0ce1172693a813083af17549fe81d68993172430981e10ce10ade15b84c914e2177453944c98bd24d3a15bca7515a2177c56741a7883a069a0ffc4c90e721afa0f0c6f9083e54420ebc913163a0adc5cc81ff05ee078c1bd8b1503ae078457f820b16825134580832c968325cc2f489f896032e641938d5695ff1bec5cc85d506f6544420e8479025a2bb60709517289a117c2e7447980f611e4055807083ff0adc58e8b9901f60dec177841b2c622c54373832d222a03848f081ff040e544457685e90bc22d8c5a3921315992bb658085dd14e22bb49098afe960329cc580921315dd07fe5a081ff0bba25dc0f241ff92ea07fa5a0c5e90bc228040ff42b7963a2d04b1882b7162958c620d86fb0412544215bcb9916822c742ea837b06121b9c19680e1056e58c4b22c07b026158c6b1896450bbe25e40f2564594120792b18ca0303c90ade37d82b720e92d065cc80fb16824e620d3c151034d54fe20e94311fb9) (ReplayFast.packedGroup 6 0x3a1c76c815b1dba2b1c56584a114ba3b7a565c4d1023600dc906955110ce21ac0e187fb0fba0354564c00d00ed2b1e76c8e871a023b74095811b09a2189c5144aab9556384c559d463055a460a555ca9d015e340254ecaa91da62a747739275266e120c2408e131ad63b8c76d89131db12aa654e8ee720fe35ac5548d0124ea12042418e131db23b6c77184a5007e4f4c43791f1278d2aa655491fd1c252aa683f80af1ad52a7654e8a9f1db23b7411a8d6b0522026c976905102b61cec2a68587271e3b7a54eca9f1c264c047698aa91a024cdc2408ed91ad63b6c76e84a523e62a744308edf10da15bc9968ee09553175454f8e1326023b4c30980371db202bc6b5961905223a1c04d92ed283a056c2a6849f1dbe14342509638953f0ae497b9342953b384c86e84cd1a024e7c430848110da41ec76d4a9b807e059428a931e953308547834a978eba1afa54ad1471dcd29ce14591d294d729ac17382e3156529ae53982e914d52a4e02894a695230c04205903714e92a2e20c87c107ae1132543c3830e2929fe1c187c32b21055622694010832055253cc42723b929de21394ac94eb1b3c1dd831494e31b6ca2a4a6f8dba4ffa089c6dd06fa0cba086c113021929a6457883a94cb0f8c9594a63ac5a43b43244a618166343a52fc185274d297630c828525b61922442c31314651ac6358834f069a0d0c1a88885262d24d602c963e910f175411a46bd8a92136a358cc1f110e586441586b117660d0c1a78351069a24d45e3907f047e165c35d86a90c4a16c435e871902622f0c26f8b1509a24c64aee8b7d0a022e0a358c82b069e307c443907f068624d411f85970d761aa431285b12c321af41a8813109be1ac46018cc109a2046c52246b18d520d0c38c8b152ae21ac249ac82b176e307c443835110561aec354862520fe16c4b0c83430d7a04c426f8a5d175a24d41468a61148a291c3168a28926b30f452f893494bb0d4435e847f09f2586431286b70d520d341a193330ade30f42ba87170f2a1ddc2268a5f14ba2dcc6344a61987a297e08d8bf6926b189435b86a9175a1df45228a470c56292a47fc60d096e220a443cbcf00fa307a415c8871056193c60f92750d761aa447f84830b5e1ac424095812522314452f85971269297e0818bda926b19dc5cb85b7186d244e252890091ff499460f4887983e499460f88872b0232b2443c82b0c9e1aec35486250b62120c2cb8ca90d6219dc2408b970b6e326a442d581183d20be2ee934c9057307cab88c608d671ecc322430d8a1e479a038c6bb069e0c341a8830f0b9e01c49e7866e8d3b2dcc5d58b7a8b9300fcab445c391822214ad745ab8f3a27622cbd4bf268a32a22b4c569232113563378792887f02bc70f432d88c6126c12942578e72455a07dc525295d01e61bd812d00f21b9c07d83e507d20dec190813104ae0c96241845284af192424185aa84a719242d8422597e64fca0ffc41f0f29078620f87b908a107560a88d80836720240d98d8681db35c46df81611abd01e607680788377012c11241b3a1a235620a8cf3702d63a52052c0a51e2903860ff8f1480f723d447788af110e165c34e84d480f303ec1f283d106f601e437b86dd0e2e10fc096807b2a2203840dd4129838a3c12074cd11015e38aa052cd87016a344204acf87297e3df203dc37b01d20204094407986f604c40f080a5036601e407d83e507ce0f441bd8085010201ec04a812d090612040708253087a49d417b81512c622c541c78c5512660752129c37b08a20d4cacb8a65064907860d980a503c107ee0818f3683c301e40f080fb07ca0f9c1e8837b02625914096808501024804241848101c20c84129843d24ea0bdc12b81512c622c541c78c55128207ea129c4510836565c1298583064b2c542648dae84af49d417b9631162a3c14580823504de3fca0ddc1bb0372081c12940a5859206cc0f080fb07ca0f9c1e883e907420dec096813108a203a4190808500f6101420e841f08360254052832504ad0766ad481d8864b0b3416c8afb15e62b745348af915ea2bc457b86d10f3a18c419642578906095c6c88dbd1b1636342718d8084af11e405895ff1c52552471a41ff816238aa0d9c37b0262021403d81b283b3378c1318d9a837706e49e78258836703ec1f2837b025a03a4070843f07a21eec0ff81bb162a06cc24c849d04ae315498441b381f60fa41f2837b025a07fc0dd8b1507ce03a404a832501c201e41e88309295e0e3c0ec8c55036507669e78739005e455c0ec85c8837703ec19280e101d20f441f483090df6544410281bb279e1ce48ab8c0e83ff03ec19280e101d20f441f483090c124b1ca8885c3040a06ec9e781ff26f6303a0ddc499005d01e6929848306f62d1c07d83e707d201e42b7901d0986480a03cd25300f21bdc37d8c55010a2c5203cc0ed01f60f9c1f48079083e1eec2b791910a9d01e607d837b00f20c94096407981f60fa41f380ed24a62fcc1f283d106f60c244158079065e03a40dd841b04ad06ee23183092a2246940dd802e80f31acc23186b9009601e49d4482ba32a07fa3b2d5eb08a108961128b9880f3012c03c9248871f0e3c77140ed86f603b409644c99e3211e60588e2e871f0e3c7af42b186b60ac21c7c1651b150cb609b910e83c303ec1f283e90c99061e24d864a81f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1471587431c62061c4c188fd07920f141d98d45127626ac4dd817b259229bc24685ab13a9326e71a8e2318561d0c7188c9389363e82615ce231c4a30ac6498c0f04f238c2649c021132230dc7188c5984e2310604c8d44986f126c3244c2b9c6a388c710844f085e275a60fc75d0ede455a607c07d04ee3512605d3cb2602387a319c86720c621a4464816d0e9214f424a86329813061498d4c0383720aeca1c4bdb81761454269920910c2219c81987fb20c64ca25e3c353068a09025e1c4a10c92191c39d85872b7915ae2b59390976707d4169953296b71b145ad40e581ca4f525d7c3df175d2eae3099634974b1e6c0d64b7b8176542a539c47f14e52d1e1318f0c963b4ee43244b058f721e4a580c72303ad2bee1bf81fd04712bde0488d7c95e70fac2264899837609746c688991e5a097c8478f06913306ec6c6825d291e090c79e88991c62026404d94db0036061475080a71ec22bb60c88bb4913302cc9008d169017324c405919c83770974130826904ca226462e8f2d1e0e31640da8ad911fa2bb402581bb27d207bc191915718b231740588e31229629e489e4aed913209a48bf48fd84d2226479e858704d222641308f0704ba129401f82d905c202d40588d171c62120c8a18f6f1eea120447e85b71e952b76a5280bd29612b66311839711e52a765f48c351871226612e93270c3222641328261153a3bec63a85a71e4230cc1cb93b522ae127c26380b11c4a2b5405a8d0a95ab017c8d84aab8a42127a54ec8990b0e099413082c904ba129401f82d905c202d40588091153a341470f848322960b0c7828f090902514c77e4a9d807e12942c385a30b4e2a7401f84a5155631545f48c3511fa486461c85b718c92aae252803f08d2218481986192202090c63a8397071642a4993915715562b5456c8e27090233c256cc49f0a1a04f40c8913d12123432555c1b509922aac68a4ad598ea0e5c30c90a908424c9c47e85b50b6e2b54976866d0ed2564c3ca4ad5836a34647198aab80964fa489e810f23192a7663a86191e56388c90c95bb1e5e514c7914a978b422a5c3244a9589864ed244cc25d24210afe24e925924dd090e1218ee311323b5415f8d6b016a2b6215fca9504ba226476a9201211e02646808ed30036007c04d80b304c6384c77280a90c320afc54e82588487090c6b58aab1db1090e2ea8a9504ba226476a8c0b181202d4130826904ca02c46808ed31dca3b5c70981b50096486463a90ab27d244f47738393057651bc935848114f23b8476e8edb048613a4aef4aab91323b5454a82e105b20b742ea825d2402423c04c8d011da608f400d801f009a026c059826304be3a1c7098ee51dae451c0548af70c320614773907504b23b7c97083d509a63b6c58290a108f92a5676c8a951dca226476a8aab1a0202d46b5914915aa3b4a555cadd1c262a547728ed915563b8c8a582c31dce41a42408eda95bb3b6444c8ed5016235ac56e804515d92b7644c8ed51db22aac7718a951dca16240588d6b0d0a128c2348869119218d45798a951dca4e8c76b87430e923ba42ba8ede952b2a5470988991daa02cc0588add1a012be6acb81aa952b2a5476c8aab1dc6226476a8af71ad6129457c827f1da6084c2c691f3255e02d4430800f1a0221b48a584811db60b0c8848ee695f3186454a864695ef186414290450c96026c12c8a6507264ee254acaab152a35ac57b909128e60a1430c90450136566412c83e30c912bde54a8d6b155645242294a959db22aac77188991daa02d40588d011c26017c2408edb15ee3b948348a9495ef226476a8ed90b0e02d468080b11c2644f40c884811db63b7401f84a508d221844408aab15ee3b9c30982c5219219b43c085671dc212b4a8d4af79db2129401f858708d221ac3f4809311323b5405a8d0109023b6c0588e1300be565c76e886110da21a43e6914b011e2aac7718c0b181219fc2db9243234223f47708705041e0aec77492790ae206ca57ad4ed246647ea579c0b31a012b1e28791fb078214d2555c4831a02226476a8ac715562bb2578c4a30e92538c266933895db45247694aab95562b6256ed20f1ad52aae44c8ed515562b1e05a8d6a95572aac7728073050a026404d804d158d2b6e14e825a95572aac6b58ed915aa2b662418d0095ab226476a858f0946418443488c920723b9c30f8211255e02cc0d88e13058657945b44aab91323b5455580b51a012aae44c8ed515563b9c33d860d29723b62555c8991daa02c48a68e1295531d24a644a9d94ca19223f3c6130fcd226654e8ee511322aa46b5489995aa3b6c56c8aab10de226476e4aab95563b4c54e8ee510c6418476c4ad980b2015c70992751a012266b0c8e8715563b4c54e8ee515b23b8c2c58ad51db648bc77085730ade3ba476f86830e82133c44c848495b32b5476d8aab1da62a7477284831db2340476e858f00fa418402b8d6b10c258644368e87025648bc08d84d11dc215cc2b78ee91dbe13743a08a451d76292a56bd23110d12b5623f8aab1da62a747728ed90b1e2b547738ee308a619dc2408d0100fa08546b58b172c322e947438edd0236295256aced9153a3b9403e8d6b15a741248ea4ad1835610ac3398acf8ce216042e74aaba0fe35ac54e8ee5155301f476c4a9d95523b4c54e8d01155635acb0c82910136) (ReplayFast.packedGroup 6 0x232414480eb093200b4010802b17d22f94131927d131238cc1f583e507a60a0489d894102ae26fc6a282bd048604dc0ae89571bf6443453b80f0910f35ac13d88869ad735ac010802d01d6355469884489ad70ecc615907f1a8935561bb837f03d934c607583c9893600b46984289876638c40758e25093600b4010858f1c3e0f240f581ed05120f941bb8d54879338941d98e310b1238bc2c78e1f01d6126c016837f045e0f246aac4491a631064660c41b04b50f261d98e311c4a163c70f85891c5e08bc710888705260f246a2488781d6126c01680210ec707bc1e888f28b3b0a4c2ce43b39c4a061c6a284a5007e126c2318be917ca221c234886b0fd20ecc3238645242a097460f87628767126c231802d08c22fa45f283b30c921b7c66043b39c4a061c6a284a5007e221c234886b0fd2097432180930766388405a8d31204633c21d9c1871a8a0a3c1d98575079d34c62ea8e25094a00fc2348869113a03ac24d846308be38a469895e3085a1e043dd8e350d121c143d84d318baa117c71384631c66172c33f94fa910f161c0c38d4501d6389424d8be917ca191c32283ed0ec2113c11a828b0b1a387a3b1c3cf0125061e142859c81d700846aa80eb20863512075c8871c4235543b18e25030e387c02280eb17d22f9425281bb08d221ac3f4809302b60b8c9af83110772388c1418d30910f35540c38e25004240fc13c8d45110e50726abc49b053234026aacd571c621d8c0c38e1f01d638942318d551c42098ca648d6b1a8a27e44c685b105021b9c71183bb136535ae7188d57030e387c7128d551c42098ca64873b20c221ac3f484a30ec60114075809305aa0b8c0ad83c126be388c18894f71341355e0758d5505d238826aac021185640fc6a24d31983e100a605c02127411d8e0c38e1f1c4a163c718858d0b0e03ac24d8be917ca191c3228c1f0ec2388c71a842f1c4208d41488d44830f03ac0c38c0b03ba0a2471082e30ec50a26145828918563512605c1870b0e03ac712845f1c4e126c2308be917ca16746a2803f094a11a4430886d1aaa33c460581df016a388461582232b1a08d49da90c90d32192471987270cd9302e2c38e250b3a3514252803f08d221ac3f4886110da117c7138463005a00842308be917ca079c69886e71c421afc61582350d3238cc881875d0eb6388c1e78c0a9aab061c2ce8d451aaa161c71284a5007e11a443587e90056077c1168e2103762604049808502b624649a380cb1bf53556075859d1a8a34c417e8e209a6306ec1718964830f03ac0c38d4504fa16760108098830f16746aa849b005a00840c3828b245a07ba0c3cbe517d2061c6988e229aab16745f28be9030e388c6aa828b1a633884698842f1c693556230923c830f307c14a81869a632fa45f2876104fe061a62cc2951add16767128e31185638842ce8e2f0b121a144fc4c2b820638922cece21079216743b1c2e912ed16761718e20879308cc3b140eb88c611845f48be5079230ac62c8d4501d616746b583231aa916766ab80eb9a6237ec0758e311c4a118c70f858f139e16c4372859d139534c662c8d45185617541e483a101d638c47128463019234c40c18e2b1b36387c2c7826f139e260c2d883f107ee1b644d589d713aa1d045d4c3691751366e1e48c591a8a30ac1908d571ad700b40108d6a9a6331646a28c2b079200b40108d310642355c6b5c1ef03da0a1c11987631c41355e61583c908c611845f48be50b4a355656c86be9a6303ac7188e2508c600840158e1f0b1e273c2d886e50dce03e262cc3c901d638c47128463004200ac62c8e1f0b1e273c2d886e50dce34c4a468dfa9a6303ac7188e2518b2387c2c789cf08c616c437389ab0dca272c1e480d109a624ec0c28e2a98b330ac1e48e25005a008423093e727b20a4c715817f1bf6134c4e584e10b4a588a615c3c901d638c471284631c5e16244e7909d08a6272c6158d4527ce4f64715817f09a637ea615c0eb1c4a38c47178589139e114c1e481031c4206ec13d89828ec702d467843c981d638c471183c911fa1d8c7104c0f84fa387a3b1c0eb1c6238945f48be513a61a1c342867b1c6a38bc71984831c5233c46078e1f18b2273c31589d71856455c3708763139613347154c2b88c21a8c3ab8e2b09b630ac4e54c598936118c23085a50bee56fc35f4c0f8b1e08444e7860512d923f66078e24879303ac718802118b2260a075cbe917ca23f44c183c91c4203ac711825f2892387a075c8fd13060f2471081bb1a8a3894010846117d22f9460f943701d6061c6fd8e2b09a6476c4e54d01983e19221e4c8fd0936192447e849b08c600b42308be917ca0f2471786470b42330696f86be879323f401688430baa117c7138463079238ca47ec8fd04f2388247eccc111f90f262e583c8998312642308be917ca3a347158c2b1396326e37084da985738942668e2891fb0a0c71182c904ba389424d83b311fa351432284a50b0e589c2ba80e094df091c39c47618eaa1d848ab48fd850a30da1e4c5b713a10ece6158c9b07660f247118e35089e1d0c71888fd04fe387a47ece231c4210bc1d789bb078e24ec3a28e2b062637ec0bb848d13b216ae3cf89d287930ecc7118e3519363884217844f18561d0c71889ab04fe4fec4ea87a913a50ece7118e3519363884217844f1856)) (q (ReplayFast.packedGroup 6 0x8366059343004e175410680a9046a3d02106d34309061754605818705720832386cc0b2686061c24d85b5235219bc17693970baa120c106c2350e1a08329cbcc0b268649bc9c882351fed4e4623185dd0bbe175c4bc934512e54e362ee85df12f14e0e24d866f14060bb49a7c5e912e94d1636c91b0a68749bc2278f1f08c6117c17482e712da420c4ea8c0b016a346c24190f726863dca937d34524de3d029a2c18708be3c7c22789d31b220b8c05a80b112ee346c71a8085210644f44948a091eb6583ca65526fa4de302c98cc2790205302e0c38d90978f021c050925512b5221e22f8f4e8faf08042e9459d8dc607b2194c0210132025c82793ea830f061c1949265110e2f1c78f8f770fae1674798826704fa260a2cec59d110d2f1e24d8499005a008422793d905260f9c1ea83ef290e07bc1bf845106ae0d3420f8bc70e7216948ab476586fe1d923ebcf77110e3d0422f907f1e3e3d3c1948d1b00724c6425182e31eb648343eb8598910f0ca47a092651e3e302c798888704ce3dda443cf1f1eee346c7859319094600e42c7888686530ca49d18f30865300848218328a68717744e84329a40209f4194532993560ebc4dd432986524c62073c54b01ce137298cd5e71d490ca68cc920124ca3c7c7a0832909063dca194c5d508a63c2c06482130b1a4c641948972a63727e44b985e913f54c66189858d135d26064c08983075626aa4c0c3a507462602989c02101320fac04b4ce58936339296dc9191266032c4c052c985da19ba959c49b051e3402940c373018149be013903ca4cb008481f4ce5a6963392384c6c70e11498630694bf19212f6e0af8bdaa4b302d478f4bdb8942010c5ed52538042009c9f64d338dbe16a2491c4fd0a06248a386c0af1a650ed60588f1e823b24ec4dd83b513ad03f607e811c824303fc1ba850102421c32883c349220d49269408506a46755ec557c3a307762aba918c169279531660c18c58a45b147c93048fb855e23ea915c39505064c4a395c28b0c91031618780c52769157691586430c7e4c9c2ae876900364dfc395847d0df65122915c5a3009612128f0c4a10a1e4e5a2aed1e10aba15da87dce1321f63afa901c4a1272d2fe60b58bf88abb012c010801b0b4618fc32193272406127c242855d08f9486677090c90cd9484e269850f24231284991919c8f7f1efc54352038df6008431f849f0e5214849da51fd8a464ed28f8c5cf1dc24f0a8f0c0210c7e512a8eec4e91bb1476e72682351cc12a561a985cf1aed1cae37e872b15292ca607b8b2927f5474e9fe8b0b01ed46c62d7828b0b5144162579104857f0e1415f4477882a11da8cac3692c5d460e0679022a1eb43d46984c078d6230ba390c1b504f64fa221acc07230635640b68d86867b1b9439041238d8610d4386833d0245460e6038d7e818352ec110406180c2030243ed38d10f945fe1ea92eea2bf1b942a084c18982136a8a2c37306d22bf28a0c41d083602aa863d0c7086d44ee3639552a22b03f42058840843b0dc410e92d31649443e20d82f108a140de36781c3062a4b4c81b510d8c5a3cb286bc3e721ad2bee1788afaa1f30e0c38b4a69862a29a481050e38832454286ec7ad05ca10ca69fc1111a7d04be47c885d086d01fe1c2863d00fe04ba211c8dd0d2105160a2842314c9434e1f99632a1a34a4c8ff85d5037e08ea85ac2d5081210e2850c409086542661bb83e508912e961c0915108a20e845d2507b88360fb41778448a0930dbc21c90e32c5d40e632a88a92b9e1a3a81bc2cb284101be037847ca0470d9ca0f501590922c02779c931126e071c4a04ee79d2a384c6c04ee58196507a471c6c911c53b8e1bb83e508953b8633682090ce13b7e14692009dbb160c2e78463005d3b6e7f8961b1f211a5604684a308ae54222ccc057023601da2cac5950d2a166276cc0b11b193b5e2648d8a9dab02c47884c4184ba0952599cb3318813b4e15786ac91f7187c89d86ad091a23ea75dc51b20b53a2624c8e88857f07f453b42258ee64fcc15f822498b30c84aa18c589d1b434c9214e898a361912743c21328353996382962a9c2705741214dbd8b6e451434c4da384f645026cec6191b370a0c9f945098e0a14226b5c349068a06ba698c0d1062d2cce6988b350f3a2cca698c7a50f422d3a620cb53166e1eac5a84c2b8ee60892594cb2901e5146e28d922a981f1da414192ec91fb05fc9ec43b388de16dc9e18ba0851300ac01084630932126c71283b31c62128c144858711fa303c7108c2b1a8a00fc0dd80b508d233c443587e90126056c24184530b52427437386df0a9e03e488081b2985723f414088fd01d6126c01680211f1a0272607c8fd076600846cd48fd876638c40108c0f185623f46204c0f9c4603ac0108e21089e34c46a28c0f013134c61d98e3104ce0a242c38e250946589cabb4c0f981e388471183b31c6203ac712802d20c221a4464927d1c6635ac69884489ad7106420d913a9a630a241d98463037e16c437386e51c4a011471882670b0e128c0758021004e00ac1c0837f01ee021c6fd8cf1110f0c4c108935e85130ecc71880eb0042009c14488871c3e35ac7118d3104da262447e8e21089245441bf89730422021c6784d6b876600846b58e211b3730ac6a2828d013135ae71283b31c62221c70f906110d2) (q (ReplayFast.packedGroup 6 0x1c549a184d500e23ec46548cab030e126c231802100563f5c60f8fd9085e3f9c3408ff50cda1c9c86791e3218225b44d589cb070a3b0449050c1804200ac1bf838112d225bc48b8ec181ee3b027f3c97706fe274a38ac715030e13540388fb1195232ac60f8fd9085e118c24d8fd721824f1c4e989d50d022f7c7fa8727152a1e548f1856313963f9c27e89cca78f01c49e1c49b005a3ba6a7a934f08951c560c38715110e0f2477453b9893600b41418254a69f106412d534388c6117c87b85cf068e4d0c4bd818712ee1c549a2c7a912f14d0e2da84d500e23ec46548cab030e307c9a18fd9085e3f529a1c46308be1bec2e78c1f21170d1c8454fd588c6117c4e890f712d93506231845f13ee43dc4b94d018ac613d226ac5d5093658d403881871a021a2464185d526861354231845f1faa221c5ef8c1f268a4c6487b8b191a82273a98cca030bc627da7eac5d500e2061c68086890cfa3ed454a84d508c6117c774834706fe173c9a78a02952b126c231845f15293ba603884509a03175426a807108c6117c50090f70b9e0d1c1a987151632350422889d289ab4c649dc8fd5030e17549a19319277217842da80710936135434485dd19063ba44ea89fb1aee19bc1bf844b03fa34049c6c1dd047513560c385d526864c649dc85e10b6a01c44fc8a0913a61c141bf84d5193e4e3226ac1870936192450581dd0f3a51cc11d8a0d06a607f426a534389364d0a9c6c643283a307ca2445e1a71a178450453b98baa1c547ed838313a6177c4b653198baa126cb1a9318a753175c2ed8976a63335047eac5d90bae28226a0c42d00e2061c7ea8d409fb70e1c38a4d418baa1184504888713f61a245ef8643190632146a04fd5885a17540c384610dfe1ebc38287a5110e27e450686430df21c9ca0e8c9f27693eae37c872722ad29d61b18a749b4b033c7544aa781322a9c6da8da504be365a774c45f1f6a16dc7d54c9d88be3f542db8fda841b1b642d740718592301c0c3820d00e209e4a0e8c9d1dd2512264ec45f08c6172c64e8cab263232ca9ccc02d0042432c40b81e6a72f280c3d18a06a7231c349c1ca09140217862f08976a47b26844d187a9134901c6774820d0936117c9a5923d00e232a44829219268a3e829b7c49b0c920bbc443523d893658d24c0c46308c2521c2d7923c8e2b126c86087150db21912038d52d09364d2c774820d030e118c22f8071140243dc2e78b19069e0d1c1a98ee1272227e2038ca9f1dd2083416484630042117c9b7830906160d0c1a6834f191a20ac03885cf089a4e5c4c089c0a6df126c9a5818708c6117c9c190f70b9e2c641a383531dc24dbc4fd9391a68a1134443538389364d2c336938325da4d14828536f830e1ea42f4897312f64d1624d84631fae1c9c8704ee9841a061c24d8ee9268732ac9a1934b19654d0e22f8c9d0df64c662db867d14013ba61649318841b0b240c3820d1dd24c6660392b29dd3126c14786490dee1be47748bdf141a28243d289d29dd30f5c77452f3830e433c9fd872717bd4b7e24d84610c8e443c39390f2a4df4df41aa812c99df126c24c83832b1e1132443c887141628243d589d2991f009c17780a897d725244a287a9128d2efe5ef8a0d0f4a2822106c187177e56041064bbf8042413c013848309364bcc37b86f917b22efc6398c8f04d6443c6778643015e4b1c9b78beaa21f264c4c687a3131d3ba624d802d04f209625efcbdf0f4e1ebc5084df78f46269a106c279041933be24d864519de2834505879d0c022822677c49b0c8a33bc3d4879f0c022842677c49b0c8a284c3d18ce58c02283a605cc0b0f4e1eb45094c0b941a1e845054bdf93b21e8c4ea4887910e275c3d489d4910f1ebc3d68a0e876b3904053420d893600b42308cee830f3d046058f77076a061c6728887030e175401694630469061e4438c0b041a061c24d802d08c22f7c5f08df719df191c32492df21e52f2eafc898a910f0ed40c38bcb19de00e46f98c0b1bee2f845ef845f110e083424d846308c2191c324941d0b0e4ed47eb87271bce48642508df92a8211a26a0d41d0e4e4ed25e5c3b5179633967748f1e97973dcc6058f77110e0b243588bcb00ae00fc106849b0c8e50742c3963710c221b48848ce5221d2f2e60583b5041a2f2c6a0941d221f4acca244c0b9e82302c03e81871b223c7c1da8ee9816a346a1dac45f1e9e0ed47ad4d01893634023c7c37f221d0ed67a08c0b041a126c230845f076a15bca7984f5130e02440dd893f1e3e153493a864902050ed66058f41094a3d942bb9471099a218454d886d1dd24a1414483b505123d046348c6b041a126c230845f046a120c08193d3283a191c7bc92190f1e4ed28b7c51723cd08360c38d911e82083412e802708be3d3c8b7926f1e3e02d468d84831ee64c641418f76a63341a48a38f78a4df0a3c03e8f76a2df3d04106828901623c7c14781028adb12649bd856c9fef43cc322420d9e82009c9a18ff7181649bc231820d08be2c7c176870d207a08d27fbcc0b2686009c05493191e811c362ea8463272225d42f285e913ee4d14501420da68649bc24d846308be1c341068ff7272e19bc87b85cf068e0d4c8b7539788c60084013845f05da0acc2e7938320f246a604396129fef083460593431fee46a415c8234a3533fdc01380a90469) (ReplayFast.packedGroup 6 0x90a458c49b005a56aa25dc4bb093600b458092bd09362c0401684bb1f1a061c843849900562f1c0ab81531e7622c45058a090f3a283460fc567218922c603888b1030d2f1e0c3908717d612ec0388463004200ac5538c1f07a203c407c909d2c2602145e34c1f9602126c01682589603421c25d83a100e2061c24c8463004200ac1f283eb07a60fb40ab8beb154e032407880f9070242745808fb705e62f1e2c88f3a9603061c4d98a0b1412270c4fc879d06d246145068835083e21242288b01191e43944ad4aa7a6263b9a543c02d004207bc24d86311b8a3e4c38a826103923ecc4b482f10d5912ee79d818700e212ec458c6831e7912ee25d844f04ee2a1a25dc44f150e0bbc179846308be12ec4588a010792172a25dcdc3089e2a1c17789a1191e0bcc01080271cc22f1c25d4a87889e01c424d8463005a008422f8099131a210c12a85cb05e228044588ff31fb209c46e148b1a75217844fc86d9150d0f2624d846308be2a5433783c908991f46341898d0bf327e43188a0a8b232c6498d432388c600b401084530b520c8c0f344d588c6117c1a3837f0b9e4e0a076d0fb01d90f261a385ce80e301c426a8f3a85b7126c01682cb87ca0f4412c407185b6126c16586450b4243e424d82cb0c8a168432482db00e211841e485f90b2243cc1ab8283089516462c8844e8bf30b6c038834d08a1164624d864907a6126439c841f08a10f2624d864905b601c40c3802100560d2c1a1838106ee455c22783eb05320e6419bc0f11dce2faa165c3c9041e01c40c38021066e30dc3e882cb06960d0c60f8aa725bd0b2e16d8c790bf20f2403882e7131a26cc16581c3134231c463985908fa30cdc1e4820f186e17e417382db07061bdc63c85f9079201c44c689b30596070c4d08c710b23307ca7a433785b6505c03882db07da422c1e4820f0c864b1c26a8625030e126c231802d0042117c30483370ba64adc20d94f51dc60d0c1b083811aaa3f5c4cc859113fe27e42cac7a313f5164623081c70da616547c888b1114e1f444778319019216442d18c858dc213824ccc9b3136a1e8c4dc45a393c627843d189e68b23033c267870f12550cde1e4820f0c864b1c16d83ed0bf201c424d8463004200ac22f841f0e4e4094771844b0b220d0c1c08fd723c603dc2d182d313f226cc494833713c1168e010802b01ee26744ca891b13320cde0e38da485b70cdc14185f90b460b6c1e44c37805a0084a2b43378b460f242fc833705b7260c16d89d2866f321419b8c3727f638e64438186986f32140f1849b0c8a0cde64285f90b460f2426a8625030e118c22f8643139e274c1698681066e265c0df8595115622cc46a89d1204a30da642c2850bf2168c1e4820f030e126401680211356321432189cf03da274c0e382d30d02365c4cb8f95048e45b40588e38990b126c322818708c6221c36c877926c90cde0c3849b08c60c249fd888717be190c97986f92429088609b8ef08437088419b821a986f488c9f64715a9b2070c0e289ae8bf301c478745a389aa01c40c3842d0b4617e47d887150ef3180444347158b46126c32245f985c60f222dfc3f307ba09622d1c3c900e2168c2df9589183d16fe1718c848b470f2403885a300e230dc0c345a385c63e9a2c8c02d0042168c0f643c98ef20f2436b86f70b7e126c231802108c200ac823922322220d0c1c38917183e3f5c4b4875309b625ac4b780f70746033c75b43c98b7e1de42fc871509aa18940c3849b08c6118422f8ee90792409421486470c124bac12390d30aa216441b787af205a158c4ad89ef020222245dfc6bd13c1164623089fb140627144da857906c60e8c369859111621f448c280c9177e278c7edc6e10a9213825dfc0c9019e24ac042812a8793061c2df83c9177d3ba62df83c9030e2efc3bc86430e2a168424d8463005a118485b82588b7f1de41e48715030e126c230896d0b7e3f6c9f686f90e4e191c99390f28b7f0f244b68779030e274c2df8ee917bd16fe1e4877912da434c4d58643139e1b4c2fc84d50c4a118c22f90250852274485692eb0af2193c2c888ab116616fc19b833f26763ba44ea533b8aa211842b189cd1112272c35ec6e10d793b0650887a1141d1de63bc8715030e0f249e388868ef30f2476081868bf30f242fc896d030e126c016956b04b64ee43bc875312ee1ebc4bc4779830e25ec3d689768ea71bdc24d84630e5a3f5c3bc45f98e2a126c231802d2ad6096c9dc85f90dee180c9e392150e5a1de22fcd3b9093600b412d90ab07921c5426a818708c611849ea89d527da123486290b7267615442fc87530dc226ac4e58369205a158c4a9936b13994fb65ef89d2a7ab1c541e4818727aa2efa9f4c7a514194f569dc849b005a096c246933b0bfe19ba9e7c42b21594f1e24d86030c893ba61c390469957265c17489a0986f10bc78743c980e2126c0168cab06fe3ba41e48283186d17e624d866f0bf219121e4ccab06fe01c424d802d07924d16225934387ae0fb412c4fdb8936180c3234cab9fb625f46558187219f25dc3d1941712f13f6e7ed8cab00e21be420f844b183e0fb49934fdb995601c41a58343183e113a655c18712f6126c4bb86450f5246bc4bc4715830e1c546558fdb085a0e0c1bf90c19fce4d144bd4fdb830e221c7ed8ec192ee25b43d6897a9957)))) (q (q (ReplayFast.packedGroup 6 0x221c3158f93210625b40e381c5135633044c143db95e605541f88187110e34b491183da9a5b00b4010940895e70b7c2a684f887e30b7c27c854d02aa01c40c38463110e1b643bc85a885bf13e416f849b02aa0fc469689d687e3055403881871ad60fc422989cf1db61d047f989d30bae17947ea43f1830e01c46b58af3091e05546aa8a87139e181c4b681c7038a260c1f889aa9ad7061c39d8155110e061c038848f0e76488c0aa89d300e200b401083db1f6e0a1c9cc81ee87b7061c01680210ef2181c0f642df89f2061c03882df091e0f6c1f88d5504f6061c0388af30f5a2a1c4fc89b3038e3406841897695e73e4c3a08f909277118422f8d0087b7061c3d6807107b63554421ca87131a27e449d8631108626ca1edc1870e7605541ed8887005a008457943db830e01c4247849b005a00846aa881707b607ba6aac1870e76055444342df89360b7c27c8d2d80e21dec1fb802d07c6096216fc2df1a3f055471c4b5b88c6070c0e289b713fa239637385b085bf13e447282df12722d6c660c3f127f52d6e49c89b706c6420c4db8071150e27f4369818712f6071c7c98f9116b60e2453889e50e363e3c26783190bf620d45058a0518e722cc33c88d496b711845ad8bb38db6136a5adc92d004200ac4f28b291b492a1e2318a86927301c423189390db218042d44939805a0084911908303d90b7e4728071005a00844c8893916b627f40f781eb219608bc50582df0c5a3eca5adc02d0042205c579d22303cd24e627c807108c624ec49c8a878db216c249dc49b005a4fec1edc3db04b124e647289fd132201c44db81c91f2618b450548e589f201c424d802d0ef61b5c3ba872d07ee0962421cf930392263227cc843128e13e4911893689f3210c4a384f902aa24ec038802108c200ac1888363150e245407888e512921dec36b83a109c21dd497f893d0e5a252c36a90fd1272590441a48e582aa24ec4728186950f210c4a381551276061c636894911cb1eb44a2484382aa24ec421818681d7028407544f982aa24ec0c384f9128e210e3d7894489f3055449d84bb18da24542a4893d00560084079849908c2117c31c9223069224dc27c80cf127e13fc75e44bb830e12640108461005625242a787ab128e29c491186db066f03c426f4333941228343ce8a0a862f2fec3af415589761264010802b066e055419983a110860f941f583d307da0bcc14689b3128a055c4e18a0b12ee0d9477386cf09060324078831722ca20d480a895a9087126c016898d04aa096417883d107aa25dc9898a87136625140e180911b2d0cce24d802d066609540aa8333131a0cdc25d8021004e0bc420d8977089a4df41bb8929010e2a1c4d980750386347a199c155066e12ec24d802d08c2117c17982ef12ee096c20c8483089a4df41a48383125213e4504807513de14046964155866e01c424d802d02aa0ccc579877b10860bbc647856f2506239412d459d805a008436f859c91cb126401584190e5a45f45458d6b02a5210e03884bb0936118c016845f04aa096442182f1163e1cb4472860895e70554458c49b005a4d0a199d41702a90b2e1f4906682ab05549118155093600b4165818702aa0ddc231845f089a0d4c20d841f101a174c91e93970caa3cfa0aac337097601c40c38155066622c479e867915e630dc17982ef191e061c91e8337004212ec24182c9085a126c016846108be40fc12d8419089a4df41a490c109f207d46c08f3f0cde19c42fb90c50ade03a43a08a0f125a27cc4fe8b4380ea14045ad4af3805a008412e8a87207e210ca428dc6950f08bca43480d8936106c40644d9938a1ea44e3433386660e0c25d87170d4615bc0ff84d9093617ec33643338666055419b84bb09b20e0c24d8499004200ac38b95910d4603dc30385fb0cda35dc0ff844d262606242b38bf089b301c40c38f3d0cf23cfa199c3330706055424d802d16860d549be8af31f190cce1c1815509760ccc0c1844d09064de2199c155070622c4199443d8c562622199c49903aa0cdcb0c818c83ab05cc0ba8177089a500420c8cbe82ab07540aa84990056054c25d848322c907560aa833709761754038818708c60084230802b03aa032407c8a710666136421e87a90f3e26d4508841f216e4df420082f3050e25e42d889fb0c564f1221ec18708c611844db8a0f06d21e8c3648a13083e42dc9be840107420bcc1778287062e25ec91e85b1107627f441281c717650cce19b8aa7030e0554010802b03aa03e45388beb0976126c0168fdd210215dc21e848322ca15b4769879283ab12ec241812a82ab2a9c03881870932008401580f118e605547738949126e245453f854f127a033c75f87411d8505561c186f7154e01c424d8499005a0084013802b0666055c0aa839907a6455c36c961d03aa25244998a87021131ce19b8aa700e2061c24c846308c200ac5f58ee703aa3cf40ab81530a9e31cc61b862d0c5e27f450786e50f4642dc5094c7388320f4c647844d0ade35aa553c021012d0cde0c38499004200ac227833727d60f941e983ed02ae31cc228838307022fac0788aa698e7126c0168cc0866f126c016833708a2106c12a4337889e061c1c1838106ee31cc989833698e7126c01692bc866f126c0168021005609641ea8395066d30de4c88bc7931e1ea44c64b01826e) (q (ReplayFast.packedGroup 6 0x4b3c639881e859f0084230802b14e21b6cac8832f06fa0cda066c2cf019a05541d383db030e1eb4231845f181627844fc893b204a1b344f78a0121061bd425c93a90af225dc91189b30602071c53a883510761f4c457873d0b250f6e0c387ad085a118c230845f102e1b642fa9455181627844bb8929140224ec85b86cd06d61bcc0fb89ef138603fc18184070752210441a90fd13661de486542cf82aa061c1678c0b1c820b7c2fd861c874f118436d832f0976136a167c155030e1eb42318461181626844ad893b081227bc37a8101074e27e440b86d912ee515485b836b03ea0b3c49489c306060ea488a90b8874f061c3d6908312ee488c1b581f51366071c548432f88c2152c5d94317893600b462040cd830e10b4066888702b60084015831714e2488c07c431782b6008401595b8844310acb0240cd830e10b444380cd02b6061c3d6802d0042088426e922305be180430389f903da27844d98977038e14cc75642dfa4a6584a066c0cd244605560c3842d110d03b637484e0819b056c0c3842d019a088444340cd830e1eb426e809d93c203444d94071830e03340388c0b00e203340aa818713b201ee2d589d680e301c403d86d7013a1bdc16f815b0932118c0108461005618e404b834322ae1d7c396815701da384c6da815f1ae103b675b8e8b02c6357a038c07b0dae027416f815b00e2126c010877b0eea0e6427c409d813a01ec16f815b004200ac07640cd813a01ec16f815b004200ac06680ed81f229c407840cd82aa03b406689ab13ae01ec16f815b00e2061c23184610442123c1fe90b70db6272c29983da81db01ec16f815b00e2126436b87271f561dd41a18638819b0b7c0ad8021013a00ac03d80cd14e203e424c854f02ba0c5a066c0cd05be056c03d809d004200ac078822100e2061c3d680ed1d8626cc065892884431264230854f0db6137a076c1870e823cda066c2df02b60274010802b01e224b44db80cb1d290276911807b82aa061c443807b05be027411089c5074e03b4015815b0932055c066902d12ba04dc6088fab065e1b8c1f0422180f603b468f83f304420c243718faa80f705540c3888702aa2754076807b00e2061c4aa8fab0dbe1b8c4e78c850bce17647ea43f381da0b7c0ad8187004200ac5798c8501f21c143708c9f1f5503b601582df02b6126404e815702aa061c3b889d513b21e744eb83f3127226a468080ec935305543b88939135627540c389d90f3a275c16f815b004200ac2a480f9135124e60c381550ee20fcc4ea89d90f3a275c5798d2c87e70fcc16f4771830e05545ef93e90ee11eae89681a88ee3061c0aa8bdf14110f862308c9b12710cbe16f815b08c60084230802b182615243af89b501f2278c0688bfc819b0b7c0ad8071004200ac3bd8c130a9226d407c89e301a23ada04ec2df02b605540388187004200ac04e8bdf065e033439687771cc603e41108a08865f061c0aa93ed013b118423190b70e660b7c0ad8071004200ac0ae848d1a3e0f74731877107c203e404e80ec80f705540c3807b110d057624c802b02ae307c0a940cd9d821eac3d28a1280f7175416f815b00e2061c24c802b065e321418486e30eee055c7d58af300f61e941f980ed02ba152449789e70a06033475e43f382b62a9a03dc6e305be056c0aa8071004234b404e90d307e625b43bd833124e20dcc2968549037e078c49089cb139e140c89d86c700f534b601582df02b61264038877702ae3b9a579c0710eee0b7c015815b0932055c24d802d15e6056c84b8f211aba3602642c2df02b600840158c8501f21524680c2df02b6008401580f919831b8423084da990b0b7c0aa807108c208844d583690d9226a43bd83a1198223bc41b8d31190a272a660c369199e13744e5913b137b13f4490937b139926a60aa82df0a92272c0688e9492ab32b44e98687180d08860c384610f4a1ebc7ed822105be056c01084f900e21dec16f815b093200ac84d431782b6008427c422185be0c5c74a815b093200ac660902d02a612344aa8221135203444de4221874e08824aac95101a2255218bc49902b6118c230802b0ee20c5c66086f9205a42dc3af81531822256c09b89c29983279c06889b8862f118c2308bfd062d0cbe16f815b02aa118c010846100562754660854913c6304c4da80f9077203445fe8bfb065d304e16f815513aa01c43bb8d00865f1d7c75b415d8dc60c240ad846308c20dec938832f0ebe4f646098bfd02ba2f623bbc6e30e5a0f743bb4d01938a0e9c790849b005a2bca660c461193601c43bd818705be05540ad8499004200ac5048bdf25fe40b4371815301f224e407683e101392bce1f982589273056c010802b01f2056c24c80210056055c27cc09701d90f6e0688ebe85bf0b7c27c854d07b6347a212c46328d90f6e49c82df09f20f6c21293fb0306044a212c2df09f2153468f43db82aa061c1ed8af3110d0fc6212825a87b72bcc1f88cc1136e0f6c841897a87b70f6c1b18071030e071c7c98d011e0a17ec5058a0505ca19e48584d01830e1a0c5054cc187e20f6c0c38cc10f5a26cc0e38efa99830f6c0c387ad1a010fc61ed82df09f2055403881870a9a221c54389fd0f5a27e21edc15500e2061c23183db07e216c454386df110d0fc60aa89cf07b60b7c27c815500e2061c4e9854d13ae) (ReplayFast.packedGroup 6 0x2a9c7ee8948825325ec4fe85e70dfe0b24231845f02521e6ca1488f511ba1de40f981f7140a174c812864f14161f1434682ef0c5a26423bcc9fd12f61bfc2f381290f3650a447a882506e60b24231845f2a66087c0e2807313220bbc3e29025198504a64fe897b08c600b4010845f019a01ec4eb8a1305de4094304899103d604a21f0c35107c1087620f821c8ee30ee4557473d8c3248aa38ac46115551bc614793f68db70aec26b43bf877e2d5a1dac7a716ed00ee01d83b48da300fcb1b46ad86ea44ea31cc3812765189e25194108bfb1f0494145ab8dae1efa2b5c4c30ad5164e20f87b48a971ac464140ef8e7603ba298c4a70a6114ce2508bc889f30a0c8d344f380764c82270c0432aa1135602290548977128498f43f3807654621f0c34909e50f6e25395068793128c95843b584e2448a195c4a328f50b4e22c94e484af098ca4b41cf808a073a110c25f26c5078607780cd13ae01ec50980710592009c89681e1020624ec4f9897b083e126c4d2866f05ee07d411085fb0bee283c4fe8b43125a4df41f29313050e26dc0e38d7a844303bc06689d700e2009c89681e1020625ec5059087141e0f242f493131b15078607780cd13ae01ec509807105921ac437c849b0c92191495982ef0cde17dc1e4417188c6117c2fe4137838e27fa077c1e101de01ec0c3802707b6107c49d82d30f5227bc1f081371366095c97c89c317d60574580895b1c82159c896961e826f0b4c0c3807b03c20f6c49d87a913de0f8437c807105921ac4077841f076a113495983a106d20fcc49484b9097613f44f080e717d62a9c09b812b01920caca0f8235107a363440a874102e104de0c382d30f5201ec0f083db07e624a449d89ef00e203bc1f083b5083e113437c82c90d624acc25c84bb09fa2784073815d0442256c5f5846308be49d41448243014204dc91e89c3204a41b494444bb86d20e8466788ef106e507c064812b26564c4c6c244b9893612642ea92ad010a1644191828708a50fce1698369030e01ec0f083db12761ea44f783e10df201c416486b101de107c1da844d25660e8408b850107e620dc4778ccf0baa01c40c3849b0932008401392ad24ea4c4c081808720de376c17984530fa10fcea0f91830192032c4f0862717d50ed6169818700f607841ed893b0f5227bc1f080ef019a01c4016838106ee3f9c22183b5125226cc2808f250e860f141d78c371386323c94491d504f201d424743e1830e1ea4077807b03c20f6c20f80cd089e11441d0836107020ddc7f38929136614041da90d5199e30dc47793eb106e3b945f543b58baa1352169c0ef030e01ec0f083db083e03341da923d07c211441a3837f0702430449583f300ea0b4a1f9c46308be17542f085cf14050f861da81e11412061c03d83db01de01c424d802701520f8425c864902060fca25cc41f093600b4179897900ea24ac356937c87e700845e380990c5e36321f0c49b1f42008481f8071004e0ed4054810303c2061c91e8a0900f60f6c077849b08c6117c1f085d50d0619f46a98df5014219bc4ae85cf0ace0d6487843e180e2009c1da80a902060784504818700f60f6c077849b091e1d043a186790c5618bc4fd8c3707c219bc2fb8453050e36e21f0d4df0ade37921dac1e11412061c03d83db01de01c42318021004e117c8128a0307c20bc4177936f12f217845e380990c5e0fcc247912d07690cae01383810655123e11a8ced090637ba1f9c07300ea24ac1c08131020e08d46c643e183c203bc0c3807b07b6107c066845106fe0e04860892b00ea0784077818700f60f6c20f845106ee26d4367845f08c6409450180cd06fe43040fb8381125617841b0844f074228246db81c3186e4fac4a380cb204620ec41282e7043d0b4e0f080ef030e01ec1ed841f08a20ddc4da8381125603341bf90c106c2113c1d08a0905a607d481b821f186e20849f58837128e032c81143db94221ea450643a787a6096a0f0c0ef07061bdc03d846308be0784677844d069a0d4c20f8419101a455c91189b91392174c36086d9075e420c19b41e181de0e0c03d849b005a0e8416f90830bf6180491187170d821a8c19b841f03c23b4c582437d8e2a25cc4b481c912c90cde506897d140e27fc4dc862b06ca071c534433383ea07dc4cf40ef9c72033407789ab0d9e061c4e982df210618042ea85fb12da273c4e88365038e07dc3158579259e1a0490b432f832a090a077d2231c7103b623080ef0a9603b218cc96b00ea247a172c52d09c104661f5825880f7061c3c0807b02320cca12bc37708320f44226421d893612641ab841904ad055623088cc82331e8c3cf8a0e80f7061c016802100f60b3c0aa9223043a26dc36a8118843b061c16781550d9a01ec01680210233421c8d785d5210617ec0f6811882ab27943cf89e082331e0424d866d00e2061c08c89fd141626dc4bd8a0506ca071c32988d51f3a22d42688837063104663c0849b0cda1bc43cf871f136627e44bb8a0106020d940e3857903ee04649bd89ef09721f4c41a88ab062a1d0c2c9411993660d9418084cb0de2008401580f71252033c592821d1d623aac41a87850232210203dc0cd00f6061a066c155019a180416f40cd819a061c4fe8a0b059e279436882df210617542fd897b244628141b582e503ee26dc2bc81c70432))) (q (ReplayFast.packedGroup 6 0xbdc07280ef020a17543cd82c908c6117c17e82fb090615cc22280ff06e24de418187c513aa40941b986c326924d3430489d111ea193c0fb882511ba1e64a9986910d4606fc31285b086e31754077846308be248403a83710f8a4094276437192420dc42ea879b0f6e18042fd89d913a2194c3c240ff8592039408280ef05ee0bf417d84830aea117c230857309ea11142ea879b09361c342b187110f6e18042fd84db0c8a03fc49389f700ea18ac68b40ff86d607dc3c28653125e27d407f89e68f0b07dc34788db116e208c46a821f0ef301d4492456386d61754077879b08c6118422f87c50ef240940fb86090ac642dc90386e50c9e57b44f889e301fe24aa2b1c3190ac51c3616480e5020a03bc17b82fd05f6120c2b984450baa0c0c3868778860755d423184610dee1c4418186be8ef30dac077879b08c6117c3e2902514061b0c9a4934d11f2193c42e9207091e2702387c6f713c51c362da810501ca03bc24193792aea15cc386846308c21c3c3e286f70e221afa387c5b520da1e62386c10501ca03bc17d82fd08c61a8c181860904e609e42d843038936126418144458baa03bc24d849908c6118422286f70e221edc6038a6f0d7d03fe03a84ff01fe201a222c9d306d603bc3cd8a090d86509c47c885d048e11144e1456386d612e442c848f0ac627142f3c21f21b24d22247c36b091d158e1b5833b03ee43741d489c089db27544e88373269207dc87344b991e2208c9a4821f03ee280a18cc075124224ac1b5934911f2217418c848f880e0ea486e43038f6e29ba17bc0e5020a324c17b896d01de25dc2ea879b059215cc18189790f8a1b0c1b7870b269a23e4327885d240e25ac222c407075210ca181c5d501de1e6c3db85fb12fa25d438f840d2bf10bde07787bb12fa1c7c4bb85d50f360084013847712ce0bbc4b280990c5e40f4207425392d20eec4b6410581ca03bc082961312ee126c231845f04a6191432485630e1a173c8f882090f760bea129c0ef2c26118c22f825305ee0c944b9859127521f0c4ba95e105f50bde1298021004e03bcb09808726f625c42ba927508c641fc18185a9213a1b644b78979097213f420784451e4a1d247f1425381de008401396130aea021c93a807312ee123c782907f05ee3cec3178445050e2592082c253037e13b408296130ac700848278f3b2656362a276c253037e03940108027020a584c043848fa4ea01cc0df845301de117c2b9937b25220bdc79d94bf020627a46e891dd1bd1109622f8ff320023a148049005126a4042129c49b005a0084129848f03d6079c3248424891f094c83f80e501de117c143828b0aea121493a840f088a3c843a48f36888b49d40818d870e9235fa207cf3d0763040c6c64303805a00840f693fd0b210bde2478ff284a73c14082c0e501de041424d825305ee114c10693910c910bde4fc85df13ed0836231820c84a70394077849b08c6117c2e785cb041219c417d82f70f7216440f0c27908a505564a385e91289041624d846308be176c2f28b191402173c2e582090ce21ee417d40e592f604144fe815503c2039478285e5141503960f0810513fa0394507897b038e4ff44db41e182aa04144fe897b0936008401381e11322026432581c5141618b47c98d9f207a040a0f0c155020a27f40728a0f0dee25ec24d849908c611840f081c7136e0c2436e93fb24461afc1ec87b70e7107862ea8155020a27f40728a0f12f60b242fd8a0503ee07844db93fb244611141ec879b13ae271c20390c283c30b241b281d7103e208441188b3114e216436982c908c611842fd8a0b140a22a481088d5134a19e432982ef030e284c4eb8711216e214c4e341d78baa08640fb85fb1409055608280212301054e20a95f2820b0394507849b08c61b6408291b1025319242d4410599ca03964bd82c906e60394082879b025226940fa8a0b05f60bdc2f48445088e4a6c4db926911ea209446e821f00e6584c2fb8a050caa1a3a094c10512f60dcc37f82c908c6117c50585e902520bbc4eb87c5204a10a450281f702aa23d44129533043e06fc0a9415592f6282c2f4879b06e6118438586c10d8e27942ba84da82a725ec0fb85e9020a1e6c0728373059201cc03a892d0ae657b4095864f01921e649039609138e4ba4abe89b706f651d2094c97b141617a4082879b01ca0b2424d846313221924094815304a6114c360815482a704144bd849b0c92264409480210132282c2f4879b01ca0b24a43842502a627943638155a84e23d441295330bee07dc5024153804e0554076906f125a252403a809119cd0416072897b06e61bfc164846308c2009c22f818700e2033403d86b113ae284c37c841f020a0bbc8128a0b26de264450285e903ee04a4a99881f104e212447c8153290e1b9c97c86bf216e25240ae871d138e0ec40eb895f0ace1eac72041538936118cb04825309da1b0437289f30e1e13f44f24129837e2d6a082c9a500f6284c0f09289138e103c18180cd13ae107c3c986a30f2e25ec0fa80e506e61bbc164846314160bdc72085632362257c4f980a10202211432a85f71409039624d802d025203940f0807b14264a2412d40e592f604a44d281f513fa179c1b982c90f3650a447a88252a66087c0df81c700ea26dc49682fb181a1264015844500f20394082854f02a6) (q (ReplayFast.packedGroup 6 0x28244e189b3075e4342151c2d705450e9e4d089a71346267c4ca865325ea17744839292859b0dfc24d8671061a00b416689a1134e267c32984491e3a0b841d3897e859b126c338830d0c062804506865b06fe126c01684491e3a0b341d3898c8c070c3416b86030caa3c72301c2d7140e195c78e45f985ae19542ee83f18c0a3f42094c60302510a26144802d09360fc2144c5f901de1eec144430d88c6117c3eb42898e1a0b542fc80ef004e02a407280eb0ae615d4144845f1e223c5c789830d1e291e2610087858bfe173a386c2d501ca117c78882d50bf203bc072857308c2117c78b8f1309d213d44cd42d599560b5416b89d28d9b537412d46a38142479a2fcc9a50bf2033450582d70bf7039422f8f110ae624ec7898f1709d227ca2fcc7bb06fe039422845e787762ea2120c34906b209022b1c0cf0241154e059843d8162339a1d8c36926ea4e2219ac4630d821b0c36585a913f50be636786c313690bce0398484847f17647c54229884231d20f0d31322a105c632d93048247008404b893703b60a6a089c9fd139e27ec7c589ae819b033407789d680f703bc03d8a1281cb039424d846308be05c42ea90f70246044c0e58073045a02140f08a052632280c49387a9066907862ea82c90936118c2ee85d7141e24ac4fd80ef08a616bc3cd86490d821b9437382f313c626d411489d4822703940b88113045a072a089c49b01ca05c42ea81290c8a048c0f0802d022610f407281710baa04a40f081230936191408982f7004202641c382f903fa08fc93a83b08227175422f846321ee154c40182c905e6044a2a9c0852c25044e010802b1652044c2a983a913f9154e2eb85890b1a249c4ef89b1019e3aba1d4c0ef0f3624944ee89cf135e1b34114c36d0aa5048e0f0845f08c603940b885d521ee126c0108a0102462824094864513f216242c69613045a49d47cb81030b6e367c7d192c9013104a624d8463041a1b640ee81288247282c077879b08be118c07281710baa43dc500849b0bb227e4b098073045a048a0f0c45f08c603940b885d521ee126c038879b03c201cc1168229141628041d48a090bb227e4091c08508a616bc49486490dca1b9c1ba82f313c226cc09189d2875303940b885d50452282c0f0822d00e21e6c1648021005608344fc86cb010a200c49489e107520bcc59489d302260db44d985538776033c86343a98936191450580210132210c4c682f71b8a02444a2422983c20394116845f08c605c42ea90f70936021411485dd0bae0ea410688030c8a154c17b8f3c8aa72774492849b004200ac1768b290cde26740898655135e033c76243a980e2117c23185d521ee126c50789fb08a616bc37886490dce0bcc17689b513aa19bc1dd8c9c84530784072817108be118c2ea90f7045a021403980710f36126c502892704524c64501833588a616bc1ba86490dca1b9c17989df13622744091c5030776048a114c1e101ca05c422f84630baa43dc116820f010a249c50280710936118410688030c8a35044ef862b0ae63fa427a84ff13d507860b881cb8baa584a0b8c0e503960cd417b82ed05e60784114822f09361914164817101de1e6c2b986070bfe1f1407f866f240e0ea431589cf133a27ec4fb836f0caa4d321d4c0ef0f36274c4d08a09138610241b783a9259505c650589fd13ae269406681710f3640e4502433581ca126c0e58645005a3cf419a844585e610f61788254866b499407281e10936072c3228607110e061c013845f0aea15cc1d880a7032236347a58f571ed2155c7b04171819a1e6c231845f02e2174c507864f0d8a0dbc9a641e18936072c3228f6f01ca0cd40e581e1141627e413b82ed004e02a479d82f313a652fc0ed828713660eecabf41e18936117c23180e521ee0cd4176866f004e02a40e581e10f3610f44fb899d0caa3fd413b82351be110f622f846301ca43dc164862b140a40e44d243358396126c3228f6f05ef0bdc4c8843d13190bde2fc862f0c5a27f20f0c45f08c643dc24d8645019a03bc50589d713fa281417982f113222694337862d0caa404a0e5c0e505ee072c0ee81e08397126c32481ca85ef181407241cb88a60416116961281ff118c36086cb0d8616c44fd40e581ca03bc07f82f7020a17543cd82c908c60084013845f0396021c3e187bb0ae60cd403a8929125624bc1b986c3269a1c7c23b864f0ca6246c58f8926866b117c23084f5088a1c7c19a89ef1412154c494444588be118427a892f1422154c4fa433581de1e6c164846308be11dc19a95f92be2158c327890d11e24d244d18b1f14050cd6077879b05920cd419d8445043e268c41382ef11c2263c31786908ac703bc3cd846308be1e1cafc864f0ac648a42e989a303e611122b1ca03124e27ac2a9c5011a1d072e07280ef01fe1f0c072810505ee03fc24181ca888b0dcc2f3430381de1e6c22241cb81de1eec9bd84470baa459409595cb02620d441ae8371004e029c07785d50f360b2424d846308be58640e582ef0ce2174c18184458d1e11144d384ed8caa281a222c0ef0f361c7c23b8653133d0c0e46d88d911e2442c9a489a3222e28420e5c0ef059211840e58303081d0dc6077879b13de2824506895b0d86509c38f84170aa61e2447643038baa03bc3cd862f0c56253c4c98989082e1c7c2fb8bca81ff) (ReplayFast.packedGroup 6 0x87c19b89cf1046103442c90dc83b7071c3158f8683af03fc4bd8a0b136e27f417383650da6071caac81d6839703fc016802103da1b6401381cb2c262c1c04341cb81fe00b4010860103d9070612389c2834f43dc0d34171931a0f144d94153936606b4504412988360782091c02d0042009c01581090c562512090c46311c904767968f7b26ae4db2089c6f70df21f1207fc17101de054c0fe80e509361264231802d00421184015845f0aea072c0908129090a175430286070c8a1f1437c842901fe0e14aba812b026208e408381c12c4a45249c0878b1e5a1afc19386eb03de039c1238157023a1dc47ee812281ff126c0b880ef08be04a424286050c8a181c2ea812108c215cc27a815303fa072c07f81c1022628244f789290a023d5a089c17102a607f40e5812101de117c09484850baa181430380ff038206fc2b982cd03b608fc08942cd8936191422f846109ea039416689d5139a24844c1850105c23f0211fc6cb01de1e6c11f89d113aa26ac8109377232908fe3658a37047e280c4da83bb14d108fe36580ef0f361c2c7c588f5136222bc81041c1837e0bdc0ed823f0c56044a07fc49b02e203bc22f8129090a18143228607024211842b984f502a607f40e5820f01ca08e41bc80ff141227bc49489b313f208fc28081c903823cd4a638f5681ff126c0b8845f0252121430286450c0e048407280ff13f6275431582cd85d23c6a07fc15303fa0394094823906c205c4077845f090a181c24d86050c8a03fc09087c5085217542ba85730f361c2c47a88dd059a42043cc864f269a1a2c31582e9139d0b3647788ad11ea23740a981fd01ca04a411c8379068605c4077845f090a181c24d86050c8a03fc09087c50df217543cd846308c21bac85b86bf0e3a0b3431586910e960ba499442cd939e0ba41d441298242117c230817101de15cc27a815303fa072c2ba879b01ca0084015807309060214094823b068a0d841c383790f8a0be4166832528e60f2c312879901ee193c1838425066a4d44345442593aa278c17483f1a2ce3c3a19ac5dd13d626c44ef8563124d0c1e50489ef125226cc2b189e0859b054c0fe80e5090604a411d8387010a04840e5817101de15cc24d8645059a0a8e15181a714110b3622f846109ea3dbc16689f9139e0a241748fbe859b52fc79d428993f6249428089e8834f0a8c50085d913f104a611880850906048422f846102e203bc2b984f502a607f40e5857501ca126c0168027005645240d381290f8a1be4214828904b20c2c399917d296204549778aa3256a10d448a8933127e25144a3893d0a020b84ad0428981de1f1437c81fd034e06fc24c80210056091c0ed81dd04fe0a240ac815702b6063c07b8aa1232e0b3411fca0113a628244fc823f13650b3615181130c561092151d3190bae17744fd428985f23f740c68915128624dc4a289412466251c1ba8288825306fc0168021005604a49fe907d23a607bc3608435031e091c48a8943126e25144a0923306ce0a263158a68834f117c23084f5005a008413d81a70f8a04a49fe81ee834f126c47983930616440413d802700561be4903835f228606a408a412188be11840b880ef0ae613d40a981fd039615d4072849b004e0dfc20d87bb0f861124336931328fe029c0d38483024208ec12e88f322022b64324917f07a206ac18381b3128a0b843178f1a834f126c016802108be121457d860504f61d8a090c37f01de1e6c24d80730906021411d827b11e62b643248987131e24648bf83d1066a4b6c090417182a6282c14482e913ae05c43dd81a682e3054c24d817103fa072c3364289893605c40a981fd039619b42fd81a68397118c22f8784834f1e3c066417182a6118c22f8b1f140a282c0b886531426069c34082e9030e1eec4eb41a7804e03940a9846308be2c7c5028a0b02e2194c50984292c4a029c2fd8e4082e3054c231845f163e281450580e502e204a450785dd07e205c4505815303fa039417082e91322275c0ee837f0c0a08ea0b8ca0b02a607f4072849b0042009c322817105c20ba44c889d7048e0dfca3f89c7014e53144a48097034e01ec509879b237e0e841d6829b03b626da0d3cf750d0e1eec0c3417181ca3c720a9c49b051219c4186807b0f360a8c09482cd09360a8c0948645051219c418680e5074e0b540a98a0d140e269c3d589fe82a70a2424d8671061a0a8c09483a705aa191403d879b01ca1c7c2fc8153140227e40fc865b02e215e47da8fd3121a16240d3415381ca126c1448671061a0a8c0948645074e0b542fc871f00f61e6c32b8fd30c56054c2ea81cb16164ff404283a88bf326844cf899d0ca61c321d3c7c300f50a8e144807b093619c418680e50f8a0a8c32283a70bf2283450389a713fe0b5c3d5c6550e1917e63cd85f91342267c4ce86530c563dd22fcc71f0bf228044fb82d70cae1c363158fd28bf307e432d8171121a22dc2fc8a09260627e22fcc171121a22dc45489fb0bba11da1d3c07b0f360b3650589a5140a27f416b85d720710a8e24d82890ce20c3407282a31416269450285f9141d0a8e144879b093619c4186802701520394166834d06a6101410e8419083a1b9c1d382a3141a281c2fc8a1085470c341518a0112b20b5c32b860381423942151c71f06fe05c4485890d121e20dc478882d0546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x974065858701ca3494251827d02ab0ea4674415381960394084c3251a39032e07585d5012a03fc072849b08c600b4010802708be19140f686090b6a0424065815b02a63c340eb93730f3605547c3823f059a347404381cb04190b3607280ff005a00840f68155012a03ac2ea86090b6a032c0ad81531e1a126c322810926e6075c3cd8f87047e3bac7be82cd0aea3e0a166cbdb0a2a1d244db8a0f2a1e1b241d8423f81ca117c7bf8f7d01fe008494a929d1f063a9c3a4920912f626dc5079145090e218436480c110da4e6a0aac49b0c8a03940aa8f1a841b1f1481286cc82ab03940a98f0d0936191407f810900424dcc11f8327059a072c10641538196039407f8109012a03ac304802d0936118c22f83eb07be03340a987c48197039407f8109012a03ac304849b0c8a1754010809701964dca084c02d004207b424d86450669032e1d0802d0936118c22f80cb021225ec4db8a0f038e06b43cd888700f60f4c0a9d02504b504261d0849b0c8a03bc3cd8f1b064e18ac0a940cb874200b401080270056117c4fc89fd13f626bc08487a901de2ea406480d1019627744928bc513d213742b884911c264d02075c09501fe039424d8499005a008401580eb0c8a16440f68f0506fa05547e78fb10b1e27e44fe89fb135e1ea41c780971de64dcc21283c71752426c709438f81d603fc07280950b2205547d8802d004207b4782849b0c8a3f3c2c7897313f627f44fc934911f221741be838f041a273c786848f07be26fa1c7c15501ca025407f80eb0b223ec4016802103da3c1424d86451f9e163c1be825d02b60f2c6d783eb1e1a08fc0e582cc82ab03fc07580950b2200b401081ed1e0a0df424d864501ca009c0f09613010e05541f581cb26e5055607f8021064603bc0f080eb012a164401681ed1e0a0df424d864501ca126401580971de64dcc1e981570aea0e3a075c09501fe126c231845f01d6078419180ef02aa0d842e785cb0f763b82191c0ff12f60b9c505415581d602540aa80ff03c200840139613010e0e04072846106461124a27841b083e15b480e847912ee0dc4505447985ce0b5c4b3432387d60c8a19bc93105ce25120aac021012e03fc01380eb2c26021c2b9857526f6117c0aa8de91ba23764274897105ce27ba0aac02708be11e479d8f551e923d9c7af80a70322155a075c0e51e3203ac072854b012a03fc24d846300421184015845f06c2055437d85cf0b9608241628ee1066e282c07785630f161afc37280f9013a37fa19bc3370936118c22f80ff012a0d842e785cb1dc20b1437d80eb02aa03942a5802108c200ac2f484d912f625a4077878b0d7e1b9407c896f01a237fa19bc49b08c6117c07f809506c2173c2e58ee1068e0d6437d80eb004203942a584610056283c077833703b5109607f80e50936118c22f8daf06c2173c2e5835906a608241628ee11a92158c26c8a0f13460284077842512b9158e24d8ee1058a0d4c1ac8a0b13420284077842512b5136624d846308be03fc1b085cf0b963b84162820906a60d642f4897b12ce0284077894d084b1e340d7415582aa24c2075c0ff01d60c8c072854b0b0e056c1f580cd022613646ab8d7d04ba109226cc0eb01fe0c8c0ad825d0b0e114c9ed80e51afa10960728f0f079712941d4c03f24810c8e24d8649064503ae07280eb03ad0e9e1d6848d09b103ae07581da866f04b43c5929901f103ae0728f0d012a03fc24d846308be0cdc1b085cf0b960d641a982091dc21e341629151035e03ac12985e9141626cc1dd89d284a7094c4bd40eb934603ac4ae43618bc225d450085e914050cde0728f1883b703fc01080272351075e22780cc812b03fc04a81d70db2008401380870c022c1a0ebc0950c02584a04ac095074203fc072849b005a008432281ed03ae076c14d833585ee0df47c341db81ca075c07f802d004207b424d8645012a0e8401381db010e072c106823f1f0e3df424194be847f03941d080ff0042126c3228027010e072c10683271f6616342418fce83b703fc016802103da126c3228095074203940eb81db0396083411f8f1b064f0c9c0e389b30c5626da11fc0e51ded08364fe89af0776273a0edc1d701fe00b401081ed0936191407281db1f0e347411f832700ea24b4315892883b7075c04a80ff01ca0834166858f1a4a076c193c97b0c5625da166c0ff01ca25cc4fe89af124a1d2418980751a4e422467b420d81fe075c24d864501ca34ac106823f8ef225ca106c0e5093619140eb8d2b01fe02540ed897b12d203bc1dd85730aea581c4b641db80ea071c48e41d781fe02541d080e503c243a41d341cb893600b48a88129269d025607f80e50936072c106864503b625ec50589b713fa075c17381c70129076e24d81cb041a191437b80ff01ca118c230845f01de1edc3e181e10a963c3411f82cd0d7e1b04388961300e60c1c2e5833703b625cc4ba93a90c563f3a0edc32713a226acb0081da864f1c7c077879b06d6103486e885510ae442c45692f50e96194c31589f6860f126c01080270056117c7708edd0cd90b3624d8499072e1ce2106c601041908fe077879b12ee26cc50689d306ca1b3c38f840d0866216442b8839115a0c543a581c70c4a2a1c4fc41e183c225dc17189d283c30b9c174896c83b7076c367836501de27dc0fb87b70f86) (ReplayFast.packedGroup 6 0x1edc06880ed01d6251457b898c81d703ac4b2898f1266260c9a483c1025d03b606880cb019a1edc24d86490042026422f84610ae613d42ba879b012a01ec07f80e508aa03b40778965131e26344c38983130a0dac36185e9268213f49a68fc11f7a3ee47d684af0c1a18ac368803f0a6103be04a80cb019a034424d86490ae60394075c45f08c213d47888f1b1e263c5c31794cc81a3032c06680950bf5032e03d82db00f60ddc18480ff01ca118c22f844906aa0d4c10e880d00f21b9c36e85d30c12076a04ac07b01fe03940f0809512ee0b8423c89650836426204ac07b01fe07841bb80e505b20b9c168898d13420f94152407b81fe01ec19180d1012a0ebc06582e705a205c44e182471341032e07f807b0646034404a83af078a25dc4b2896b048e11e204ac0ff00f6034419180ef0f3603ac2ea809502124a4c47788ad106e0be40f080e508c62ea40d680c9037e032c989811905ce11e40948917230625bc0a98f2d064e18a44b9415381de1e6c24d84610c4a19142d082e50e9d046607f807b03c2039407585d50646025417c810901964c4c077879b01a206b40df929311de20dc231802108c2009c4bb82d10422071c4d089f90252021c4948bbb177a460c4f086e50b621afc312871d2375032e077879b01a206b40df80cb023225dc16c82d1131a268414d8625048e46ec39189c2823303bc3cd81ad037e0b84173847912ca0a6c312824723761c8c4b540d192d20b9c4d940cb81de1e6c5d481ad037e032c1e983d506fa0cb419b86e501a2027417089848197126c016811901960cda084c97905ce2822065c02b0932055c077879b25262ea447780c9115a06cc296874d03261eec38f89c880f704240df80cb01d6175404a80ff01ca01ec4bd897712d225e417c87a906d21c2c47a88f711ba1f3c0a9815507420f1c1d7893112d610648a8891708c61a4431285b12c121b94977896f25e225320aac0ff12f625dc2c380e50a9617542308f0d26263c3c6118d7d02aa1c7439190f312d63c6c1e9862f12c905563d48ba906d21c2c47788ad0e9a46ec31790fe82a703ac2ea80ff012a01ec4bc897712f61ea44b4836905f21c2c47c885d04a610dc4b6407b819603ac2ea809500f6282450789b501de0be41b285f70f36054c4ea83bb02aa01cc03a892b02560324863415581de1e6c25c8859086d054e04a807b01d6032c2fb8a031412039424d8153142219b43298f1c82a7025403d8a0f0f7603ba03dc0cb01d6175404a80e506e601ec0c3815305f2509c47688f511f22124412885d02aa01d410f833b03ee075c3dd81f70212032c07585f7066626c450381c31316091c4e083af296d055607585d501ca0254065807b02a60be4a1388f910ba23d441283730396087c19d81f702aa075e2fb89d1136228041dd90dc82ab03ac2ea837301ca0254065807b02a60be4a1388f5104a072c10f8155030e1eec24181f3093617dc84a866d0666041ca3f41cb82aa03ac2ea80e5012a032c03d815305f2509c47a88dd030e0dcc08481bf093601cc0e587bb0bee4254336937b22ca572c083837128fe0c0a0e5c2f9030e17543e281870ae604ac9bc80c9039626cc2f389d283971a449a686250c9e58243cc415581d617540728095019601ec0a982f9284e23e442e88f511ba20940c38373021203fc48e8929038617dc48c892703ee087c0aa87bb063224841dd90a1048e246a0aac927125224bc329868e82a7039404a80eb019601ec1b98109037e175450589b724d21b242fb88f5140a209446e81f7043e01cc03a892d030e15cc348934d26f2189432786532c121e64509407b8baa1e6c44380ef00f626dc20f893b0d9217dc4f98a0503ee40ec49680750a02436a084c0cb01d6175404a80ff01ca04244bd89b7141e17dc50281f72a662084413883711f247fc94983a10f36113c4434109819603ac04a80ff039603bc3cd810901d6175404a80ff02a625dc4bc9293084623d20a9c0ef0f36025417c8109019603ac2ea8153252623d441288dd2a6607dc2ea85f70d2228020a9c36501de1e6c2ea8a090bee280c0fb82191042209c41b88e1062a1a341e283af0caa263c4e282471345042607f809501d6032c08481cb02a61e6c0728154839717544b489b3136e26d49a488f50bee20944d881f72a65055603985d502aa25e4507807506ca0be449585f7140604ac0fb80c91461055603985d5035a4a4c1d088f511de209441b911f019205541299189122e046c789415580e6175403a953303ee04ac2fb892682a703ac2ea809501fe039407780cd00f625ec4db8a0f083e01d45d2892c8213189406580e5021203fc04a80eb0baa054c0e581d701de0394786802102b6025c065854b005a079c2d28155090615d46008ce883af25ec4db8a0f228a086c364955882ab126c24c846308c200ac0ab839907a6044c35f41538196161c07280eb02a63c3424180ff01ca00b40108d1d1a4a079c9ed84a304ba05520e5c1cb03ae0be41e38969250226d20ebc97b136e283c36492808397056c1d0879b0e8601ec0ae8a0b074e26da0a9c3a101ca075c31280cb01ca152c07585d5012a03fc01080270f36054c2d281cb010e07b410d882711f208344db9293141d08361d082f9250226d41d783bb138a438c4ea41ed8742094c10e9150839703fc016802103ce)) (q (ReplayFast.packedGroup 6 0x48e2068407139103be16e82e9131903ae3278653163e2742068c2671131032e36285d90e1501e6068807903a6013a03cc04f0f820b2403886b1004203ac04b8079009e118c230802b019604844f3893d0df2107c975815d01de03e4097856f107d0486027810988c21af2065c781059201c43588187004203ac04b8079009e12642318461005604243d180cb07d20f5c1f6815702421d7c0918a7f18da24f407b81b28247118409141218f461e04010809709361bec37b934b272e251c887865301222f72065c04f019604843bd41239936168a065c079009e15240654121859201c43588079009e126c23181210a921c3c7eb4121859201c4358802101d6025c03c804f093200ac09089e3127a31b43a980f302ae20fa090ccc1009d042603c804f01db11845df40eb809e0084230802b07de0424164812100e21ac42a685fd01da0ca407592f926fa326c07b41218f82013a084c04f07de074a075c3ef093612642318357083210747eb8cbe8197505c4f1409d816a02bc72340798996013c24c802100561f0403c83ef0a9a17f40768329031a464c0ea40798996013c010802b013a43ac07780f306aa01e204ec02101d6032c10784cb004e00ac07c80d10212021c010802b01f22514494809d00ea33d2084c04f0f820e0493740ff9366070c4c640eb809e505c07540ed809e1f041f7854d0bfa0ca40c740eb81fe175406582e7009e1f0403886b109961264231802108c200ac08480ed024226d41b280eb025224ac1c0937d02462a2c98983ef0df240b40ac8136825301d459292d30435048e065804f0f8203fc2ea82e700e21ac408480ed024226d40948a110246268c1b280eb041e132c24c8463005a0084230802b070240ec9be907b17e24c4c1f781e7183604de4a380f9025f1d7c0d941299422048c4d1836505ce01c43588187025220ec4128219043607cc0fb8075272e24ac37d838114ed04a636a8315164a0e8492a892a82471b541b282e703ea105432b8219103e20844148837054e0c5459280a1074224ac92a895c81d7118c22f8353080a106c406841d083e268c2e9895d03ea03ac05082ff0431048607680cb05ce013c3e080710d62083c2318021004e117c3718fab01de0d541a9841b2b2e203420e80791346174c4ae8087125603ac050807519e503be3e082ca81db013c06582e70f8201c435880ff0baa04240c383730f46048409186e31f5603bc5a080ed08360b2a091c7c11372107c975902d0d2e15440914121809e1f040c387a301960b9c03886b101fe1754084820f0936118c22f81210dbe1824094825d0c8e17f418b902501de252c1e188e6825317543e0820f0252107c2c992eb0d2e19ac2a8812f09fa248c4c3838107da1132097c6c7199e2d049c288ed13360cfc857885e8253061c0778993199e2d04477812901d904863e081870f461b1c03886b102123eac0778ccf1682048447780ed132604a641b841b05de2c9481d892e81df140c07741219f561e8c2318461270a239c0fb83ab272e272437d872d0d7d04263e0818708c606fc63c810902421b7c2d88fab0c8626640e1910e821306fc23189b5038e070c4fd898f0dbe561a07fc0cb05ce013c3e080710d62061c10785ab023203fc0df8c7902121b7c09089b5038e27ea090c1bf18f21f040c383730f46048420f92eb205a1a5c2a88123038e255c9b589e8824725449b589ac824304dc4cc4109837e118c7d585af1332071c2ca89fe81ff013c065820f05ce1f0403886b10b5604640c380ff02110466231846106c2164437d80e50dbe42f2084c04f0f8201c42d586b1030e3c142ce8fab14220c1c07293970ca63f4483f8df1009e3eac1838ce10f8201c4013807d046a404cacb8c8f0596260207fc2e7041e17a436387a31e0a16747d580e5272e07dcb01938501df24bc27e937b13e90396231845f060e172a066c46308be1c743968477138a268c20995f68197126c231845f01961e6c06680e501de0bc43c4866e81df20341bf804f093600b49a240e58f36013c2c980e501fe03bc07640ff893600b49a1959e81df1e6c07280ef0dfe013c2c9837f0f3603fc88783ed278503fe14e831681df126c016844481db37dc4d040e5893600b422280e481d703ac2768a0c81d7195c32d8a0081cb013c24d802d26860c34027859306fe009ca7a844b01521074a0b8a09140628444d1895d0ca60b5c30140d19162013a066c04f019a25f4816894d0d2e25c4080841f01961e6c97585510e4e1be4038846308c225dc165941712d225e41b488890d121644358905e819b032c867804e8197013c3e08186812b3eb47e0858f1f0101ee2c6858f1f9d013e06580cd012a01ec072846108be15cc2ba84f501a2013c075862501da042478980ef01fe044c31589f309fa283a089ca0909fa27ba084c4610dd2136a07fc9e50c562782077c46113f627a414484fd119a2772076c1e3024103ae06580cd0aea15cc04a807b01ca117c23084f509363c3c7888f1b1e263c5c78a84cd0c8a13a437384db13b5013e06880cb019a15d4089809500f60c2407f80e50936126423184610dba2a3c3db86bf0e720f649fd804f093619141ce818d1fba3c6c091894881a3032c066809500f6039424d864901a21f1454782f71e35034624d86490042026406580cd0ae61e6c04a80ff01ca) (q (ReplayFast.packedGroup 6 0x24844e8896d019e194c03a8cfe81d7013c36f807908c6078417482e113060774ac340cd80f2274c02780c1030e033450487a5141a40b44ad840b0e4e032c4d983630242278449d89ef022604044448ccf0aa223e4862879510ba270c21483a305aa10c2066c0cb1366030403c804f059e31b44f08929019a27e484181e112ee03960e38128819b013c636892901820b3c4f086d70dee032c4d9807100f2118c230881703c225dc35881290d7e06fc07f86432c11032e060818700f2013c18486e31f56032c4e98a0d0f4a55b450440cb809e1b8c1848fab0182061c03c956d17bd030602787bd019a032c3718109020a0304072836f0f3603ac20680ed087104262da84630baa178415181df0b5d03b642a910b10b223c4060840d01ca0dbc066804f0f361c2c34986c70f0e194c076410581960304027807903b503ae06080e506de013c3d9879b141a0ba407581c101ca033402787b3141a1774060836f0f361c2c363810913cd03ae02780cb0dc60c2406087b308c60084230840b0812048c4b089a70e5a0f740a282470d7e025c4a5899301220ef45ea40cb81ca0334060804f0f661e6c0658a0d13721774174929311f2217442989c90396102c4b0814502b2252a065c0c1019603bc09b8725081a03941b7879b05d226cc1d1884b0719032e060840d020a03ac060840d01ca0dbc066804f0f7a1e6c2318461025e270c185872d0872216447880cb252627e42ea85e10dbe16bc35f9613045a308a097c0e50d9203041b780cd0f36194c41740eb818203941b780cd009e1ecc3cd89b30bba03ac0aa869303821c2a082c0c1081a039406685b5009e1ef43cd8725020a26cc0758152820b0dbc23183a310a62dd442c85d5054620e436f85af037e47fa075c36f035a2442072c0cd0182013c3d987bd0f36282450882e90ca6103407289b501d62714392940510a503ae060804f0f7a03943d98a11019a282432982e9093616d4336879b08c61184013830b0e5a03ac12380a91346041435f86df054640e44fd4105991632cc13b827902062f72075c72d061626d41b1840d0f36126c2318461025e263c219885910aa20e4885901f0f0e27ec34986df062a1afc0df8c8b19321bc42d840e5809e1ecc3de8a11019a282432980c105d2126c2da866d0f3601e4231846106121b8c07289c50e5a0f7435f834b1916506413982fd12060412072c40d0e4a1e1c488885d08720dac4bc90d3131e0e9421b40cd8182013c3d987bd0f3603ac5048a1114060ba407285d5019a013c3de80eb14061bec231846102ba26d418486e30d7d057602787bd01d6280c37d80c114120ba43d98a110f36118c230831102ba271418587590ec21afc36f89fb02e2091c097910d131d05c6075804f0f7a1b7c4fd80c114120ba450187b3142201e424d867113460c3432b859d05f625e40e38f8882bb1034231845f10a61c9442a910b281a1e1cafa89a281d7030402787b30f36118c22f836f01d6280450680e5081a17540e989b3252623b447788f91092442c41b885d03aa0574185834f1386174c392942482bb013c4d987b30df62834060846308c21afc36f89f9203e26340b889c3026e091c0ae41d58182013c3d98a0d081a1e6c03c871d0e5a1e1c4e1864f10a60c340f041d3809e1ecc07285d50182283420686fb06de1e6c03c846308c2117c18486e30d7e1c743ab81d311da23e4885885d0f0e10e43278b1f05a9074e38586c721022782075c0c1009e1ecc3cd80eb03a607540eb81e303ce26e420685f7209226ba0f3c1e301821e6c94988f910ba1b241b7846308be057458f864f26990576060804f0f661e6c0ae41e385d203020ebc0c1009e01e40eb81db83c2434c07741d7809e1ecc06086fb0dc6118c23083090d7e1cb4091836f0f36070402786fb0dc6118c23083090d7e1d5c060836f0f3658bc38586c7210217dc4ee41d581d603041b7804f0f661e6c50382e9081a10e442c88f10e161b1c08489de83a703ac060836f009e1ecc3cd80e5140e0ba420681cb13621b8c0e0879b08c658bc38589f70d8e16a44ef87671981072e1b79293038323e40d6c85d087103ae060804f0f66118c2ea85e30bd203946a089750dbe16a42d786432c260ba40ef8769131608b44d883b71e19030602787bd00f2274c4ea80c10baa17742f48fd4818301e43cd804f13a61ecc4ec81ad0f7a27540e5846308c2030435f872d137603ac48688f10eae070438486ad1379030603c804f0f6627643de89d513a61e6c37086df0dc6272c4e789ab232a23b447a88b3221622bc07589bb018227444548997048e260c0e4902881831e6c03c804f0f7a27544e986e313561b7c4e7919511de20dc1b485e30dc2272c36081d303c225b40e380c1164a447c0398921019204aa0e9c04f0f6617fc07241cb86120c2c4d589bb06d21b24075890d11e22ab438585d50bba3f52075c7250826118c22f83910f0e03ac4cb41ad80f2013c3d989d913a6126c37d934b13a2194c65981ad19ae332c03c804f099a070666089ca835b01e402787b313b2274c37d89d10ca61bf44e6849b26961ef44ea8549139613f4665419382c6090a0b8c3a3296d05560aa89b282bb10e485a840d134d05661dc843682ab26e40a9c46308be0e443c389950c9e194c58f89b0826f01e416a82e9038104be4da83b7131d) (ReplayFast.packedGroup 6 0x129c18142db84fe0b6a080c4a702010ce62578dbc819f023c06741298cea04a2112c33904490ee604683d2874b0c2c1dd4115a0e60ee2036c06d02290db625283a48603129c1804155893a055207ec36d01f90ac61a782b087bf1484277421f8c46087a1ecc59b152d0ece32783b287af01149af4225830608921eac4a70c650b7e16f917c87a7115c29943cd806a16621e3c08b11fd0f162548a9a85630d6415843c3ac1658421dfc4a92c4d0ef6a5f9128830f12840c3423f8c2608fa1ddc737098e1afa1dcd0cb210a07a21dbcf39065e38921dad1671e690ec629091fc822b13c408a43af803a527a1d5c04b24d90ea655c8ab70f3a2ad21d3c42b01d90e9601f8bf483df06d413f81ee873b0e7459783bf16ba0eac5b0439f96e61a745b883b50f522de21cec42d16b22cba1ccc0bf00a2570407c43938f821eec90c92c487230e2c405438f82da0d921b3c36711c50e3657c80a686e712841b9433b86760d7a1bec04906290dce8ce889702b90dc6269921086d305ac1b4436fa34a0c521b5c26b06810da6287836589a6010c25d436382de4f2c83291fa86c351cc183879524310d062c683ca843f0a0c10f433f8426097c18984d484a7094c1619171228e12348a7433b80924da219bd4e323ea53b2129c613228e0a0c0128252866b0cc4374876d0a9d0cce14c93f2865b0a14a28801f02410cae0b783cc865306c41c58ada864f0e540c74325895a54e2191c4ad26690c66a39960d0a561a9c2d74317ac1a071a18ac0bf005d0c4626684ba861b187c0f081b502a90c1e1a990c91aed0a1e13882691e1906de14381b6821b0c8402881b50c3e09ec4798721277a46f41c982c10432469456e820b021a0452181c4cd0b121192180c51529f10b4630b82d083e31c1c38181f085ff1864141915c85f3147c0f042f79cde49d469c40db8176057c06d42f19c7649d469142ed88b21f244368650854b523c15242e58c3e075a090c61927e60482170cfc721223e0a16fc3e3175d0b7630f82af22b50b6e0da812085af0a1430c904516390b562da943a85a3148c0e342cf8c3e440207fc613269603fa166cd6d227e356a165c51f02fa1cf2153c61324150a960ef8f28847f074c11f42a38c324132144c039008a3482129c2c304a908fe9a59053038d087e1cb825880c3076c29540218042018210ec021243901fe010807e84370084a25410f8042043a10cc02114f108360109466821b0084086420b804218f20fcc02108f507de01091de83eb008492b41f38042564a0f6c0212b15079e0108a9281c7008407141e380424eb20f0c02122a9077e01092b883bb008489241db80421ca20ebc0210a310756010930883a7008495241cd8042412a0e5c02120b9071e010849e805f008401741c182ca090a0d6c4e91b1103fe010861320b603fc28d86a50b824d642c241a78156019c21581aa830f4c8c2324171a0863c6a00bc017092618dc0e6415d89a614da0acc52121e505568f4825882a7096421381b9058d05160228e86826f05e406e412f846e1d42094c2b9015644b401293550c3e096c033901b22ee0e7c17d873303424b340ff412385022da2090c619163904660bc824282271becaa54109a91e090a082c03300723602080c16f068103fe01086131d76485206ec5150485035e94e8242800b037400280d681df0084102820b005d03b601091912b861e52075c4590a1e46b2072c5c30199033e8898242819b12aca1940cb842a3bda060c255215248da03cc26d168d01c603890091f8e19fc806407180e23f1433b8fc880e319ec342900a809f400c23a8ece805b0d248b4402b9f9639f40588de8804f43bc846832a804301e406689d3009e00b406580cd1412033c2ea80c100e2061c03c8021004e00ac22f87a5141a3eac1a1834f0d623b7416481e101de4e3415140cf8baa118c22f86a90dbe069c08c40cd819600b42ea80c100e2061c03c804f08c6117c3448bdf0d623eac08c86df21ee0a8a065c02d0baa030416f402d8196030403c804f019e00b44d589cf019a0b3c63689cb1242420c0f080e512d9033603c80cb005a26ac18080cd0182061c027849b17be2754393902d0dde0da40908953139624ec4e68101111213f42a88ccf21da1e54476840508522a546bb8841132e17fc0fa896c805b033c06680cb018201c40c3804f0f5e0ba435880eb205a3eac09086c10dae278c4da89fb12ba0c041b1840b127627c437a810101da03fc5018109134600b408281c9131e091c17689c5074643d478683f7128d00b64da802d004207bc12389c507460bb424d88f31e19041602780c100e21ac47d586d7004e40b40538ef7046a0412084c1f90caa437a082c9fb009e1c9c060802108520bb43c98099131e41443168d9e81ff118c22f878881db033406081870f5e013c06580cf01d640b403882e90d623eac36b895d13f626d401380a700f2118c22f859d12f2071c7828609204a268c17d80a11c6d03ae17480c1030e1e9c03c804f17be27fc4dc82cf18da279c497908301ca25f2067c0cd01960304038818700f2013c24d846300421184013802b08be1b7c07586b11f562f7c37b82cf18da17d440b86bf01ee19b4043872d01da1e9c4dc89e7125e25f44e480cf025201d41d181bf038633dc67c9609051e264a076c021005603dc4ec89ab1396)))) (q (q (ReplayFast.packedGroup 6 0x16dc884910510de122c4318d590086483423486370b0e42ac19583ab19d500ae027802b05c20ce42468ffd1cd23ffc76380b30c1a010c1508d34891b1234164864f00e2382473b8e75008641a4251858909311236164864f00e21234804860d29724524782448d853e124cad991491f3d0ce67ef8f5f1c5612347b042e19a9a37846f1848d1b9900ae02782e100560ce47a483391c4e3d2c74b80b30c1a010c68682a18542446a19cc3391ede38bc306867b016652e468a93d71e090ce633f85b7067237ec2d58e3086730a7c9e995b310ee1fb49a981910efe15bcafe402b9b060b2419c8def1aa235946ec84a3241a2184436932d0ade00aa19cc67f0b6e0ce46a18d530b57010c83484a30b12530a19cc5b70cfe016414f93d3220a56cc437848b1ace55946ed42e19e66013c79d8f3d091a3892027c04f067219d47a286750c4a16ac3458e491d6a3f141f882e127a6010c32e45ab9b5635346f08d630b564f4c021865a8ceb19d4346868b1e211a366c186758cea1a2c78c868b21223a447108f131dee010c268865d27a51a2e99b84848ceb35146c58d851ab215bc9e984d11b1221cc2ba88911cca3642335d3d32486353a32dc86f10c61056596846a86733ccc0278d811e763c3c84893371a163bec79a85631d29013e19c84150cb6013c7fe8fbb1ffe3b1c83f86770086498424282a184ba4802027c339082a196c0278fc525221212027c339082a196c1508ed1009e3f1c73b804320fe4f4c7cf865d90de163433542a1a0d2551c12e80b9211e48043f78d2310520a8232dcd4d1bc2358c6f18dd51b9a569c33a44158672196c20a8f491e224ccc83f8f232c163d2c74b8efd0c1a19dc021826d1921105620a8f1920fe3c147b78f551c5e585c5a244158cba3a4478d8e21082a3c4a33ac0432a624f4a32ed33320fe582c32e8f571c623c1c75093d3008a1344aed466b90c611aa32ed0692a8e09749008d0504da342232dcd830672196c6f78d511aca37642518059241a2184436922f0ade37a232dc3391b1a35146c28d59082b128c32d42a18cd656bc25786770b6e183432e8415094647bc02c805d054119ae2c484a311a1196e22a920c86730ce46c3865b1e2a3d1483f8ff11fde34bc9e48f908cb74a447d743398cb619ac19c8f3b1e663c3c83f8d0b1e7a4f2477d43398672360a338c2150b1601dc3ed85f2867336346738d8b1b12183433b83390f0615d46c8466b9b024a44787465b8ade3cda32bd0911c3d19460588f188c8701148f984671bb213346f0463da146036a31bcd991b9637644808ddc89733c3425c8f1e835f06bc89f463384da134c0b684da8c5b14941904507899a141a190c175064118ae6ca8fa8836f060c0db462981623c4a311c0b11e2918260ad92871fb9181e6b79469277d180e2d9924b240918060598d44800f098c00345fb836a1b6c13d94d127c117e630f93c08beb08f457745e79eb2046c75145e1a7ce187c0f081b504fa1f2c0aa45d98236575a2e9cea309a23d622e1cc752156072c21092208b5756946b084d31ba907be13f8c75215649b40f78c03084257322d4d35511f50bd6a898aff25f60bd22d2c26d2ac5168e3b384f48b3b1d0c2ccc26d299116569d8853c8b27014485581ef063e079a2c8c46720c23a3c2688efe87af0854136831307ad1386268811b09c1088e1118b9882b30b441518159039515e60288314800b47240024571806e00d4754456d806e00d475743f787ee1e7c3d18b4e8ac7046c3ea454f823653b427492488a970d64a5945379782230c27b45338176057c189916a8a63059c12145219e26046c748451b82d633d228cc0a10cc5140e39d84f58c323e821ccc7350731106e20d8f5689e32004997831689df2a647b744eda1661d1c39f884c884f440424e930a87331cdc0e341bdab120a0c30c82ff072a096401481b9037a0b1ca3f8357068a109ca9b876f2176192a190c3210731139e2508619050a0a8c32485870e764ce423644db8e921366250858f21de1354434849529211356250932321dd131e05d932d24fe237a110c58b0441131602594b1010d12e63a187451f8d127e29890ee893705a4aea44998b6e530a249c29f028a01642db848b2209123e84694fe87af163c1eb448d853e56ca243c7050b162e6a23dc4e9288d0b061608da288f3128c9c9919c88ef0a1c2e4447588ae1334aaf44638086446a230c5890795117e1718b6e83e316dc2748b90833300f41308092832f15540cc819709ce07c222ad1f527a510c60bb8430889b0914017444b800258fa06cc86720ae1fec009c01301b111262669202888b52a4917443388664f7a21cc26304d2365a219cb270921009e30680268863427c94394b5035d10ae256929f29d90b5616a8554884b128426691f72659108e0da810e883f05b41b84407899a43bc44b8406883b130c262815688171a14205441b82363a8220cd2772c41104e2748b8e881b13a45278b930a062dfa205c58b26cd1026997847c880f143c25387490a690f5626983d52411101603c8aa8815b092c12380ad038d001ea7f881d000d0fde5a5879d16910fb6b1687910e62071a112c28f04490fae451855a87d31c6c1cf415d82d63254832815c87cb147c0e543d396921e9459843bb8c3209fc324432b84525892132c26506550576250815c8607) (q (ReplayFast.packedGroup 6 0x524c02782ab05520cea027c1b504e60bd2015c02b002607447159149009e3c5479b8f010166344402394cf0541013e7a8847f20fe58647a28f011d36016479b84dd22ce013c1468edf01363444095815b02f2046c51482430176036c0e281c922d5013eb0c91671d3641fc78080411ea23c9c189804f1ec24cdc688812b023628cc91c8904809f585c02783059eba15cc7b241d19b0e004e015847f002503660598d0f19ea342c2688120804f19ec0134013860a004c06c8e211c4e38a4712848319e242246fd856f1c5a53b4437887710c61f741eb83cd1c62084432b41b7a2923bfa06dc04309a202ec853846a806f00dc79940d9890615bc14490890256036424680db03a200e48488a5f21121344059811b1e223c5c7868ef7036e13a4189824302f6147c3bf83351469036e844848d2122297c6868cf51a26341c6848d0500861344996829f062621bc43b87f70fda036c9a9824303221dfa246c33901fb07440598f111e3603f478b43399a1a33d468983391a2d0a26687827781663c4a0e8c0b31d2104866828d17004e341a06ccf0f0166342a009c3052c3215bc0098e271c5237ec71684e9090633c4712811b29da134492440138ade120c00980a18522413c04d801f02f6048201bce95098e3ce2009d3332c3241fc0098d0d1e863d2c74b8efd1e463ccc01b811b07ae09b418984a30b1e134406c4013a66641fc0098f351dfe3d5c7928289009e15d47ad4013a666586483f80131a2e3a847b48f3d0ada3cb4107919f0485004e095848d00263a54b0b8e9c80274ccc02080a104ee4184b0b858f09a221a44338d131e52206c3fd811b04da0c4c00981d084ef3ce468594ed10ee1fb49a981910efe0cba050c4b70142128c83096170b1e21a44308d131e522324436826d24b9028679c8d0b1e4213a408d826d04ee28ac0509277143112366828efb1e0603f474743059a8a36046c2848308fe339c6c18105091a36341828415816635f2182c48319ce041423f8d831b0236142b78d89265a21bc4398863114610546ac85751b220c14a9294e9048510562688414891b351424686011af91236251848d1af608bc2b78d89265a21bc43183d708d235642c39560891b585c245c56f1b110f5e251930c8673128c9f2420f823613440dbc0bb02be576492688de81fb4cb401a84d12a61013e2c7826d294100ae015804f01fa38ac6c396191e2a02cc2408d1081fb00ac02790891a8a361419c81b701fa36146c5864f0aea15bc1458d9114c6362408a867d236506de8448d85067206dc07ec0fd1af906de8448d811b1636342c484a30cee15d42408d9119ce1c14835886911921f34aa785f30e86083c0db8d7e867342246c08d8b1af6163402284b70aea15bc6c884811b1219f43828ce70f06015410a85f3117622e445f886311021f7497e846b00ee122427f8554809f00ac027833907ae120426e848b0166397c73a8e6f026600e410b848d2122423c5c58e76891b39d433f82c9047a2c42245c4dd1a5e33ec69d8d39008613442459091211e2e2c69e448b9a7619fc164823d2b2a2c421ebc02b009e361c19cc2c90672120409583d7016638bc7128e291bf619fc10b803909a2046c2458e31212208f4512448b8cfe55a4013825d211e387a1ebccf51a2a343c685804309a20f5c52e8d1687af19fcab4802704ba423c68243399a8a03f6059848119cd032e109858d0be644bc235404f8056013c0658f1520fe12046888e9b1c563d7c7a88f371e0200d408d805509a258f2065c02b1b0e013e027848101fa3a447878d071e32388478980430a42015426880cb1e364244b1e8ef6819741acab4886b04ba1f7484780cb00ed03f652e857520fe4ccc22983c301fa0ce47b78f2b1ee63c1433c859c867315d483f933302560ce47508e8f1d263a9433b859c867341fc99983391a1e3d5c7928eff0757128c1eb4339808615d483f933309a211ac43488671192224419c811b0a161c1452a86771eed0ce668b86771a2e3424682860d0946169207ecf411d2a342c79a8f3b1c4a3bec79e867d0e0a015401a811b0ce1013e6ac8d8b1b0a15d46c887050cfa360426884810256339c08d8a4728822962015c02b009e03f47158f5f1b0e3d1414f804d2b660a8604c82851ec103f68448d451b06362c14f8059221221dc3f69353032244fc2b7832f1b11013e015804f1b0e586478a40b980b2442443988a310ea235c2db84b70cfa1e0c28c9524809f00ac06490891a8a360c6c58d8500b216dc2b791091b1221d443984e90f9a227444888a30aea3644382867d0f061424a9285f10f6201d405c87f1100a03f2015c04f00560a8419c83ab1cd202cc9078d34875742441d5848b1c1239d473781331c76010c33f85b705c1122e84880b30916483c69d448b853e016433f85b709264f4c8828f991d5a21bc24595648757397c059920f1a5d0ce6027802b1b0e0a8615083391c4e02cc9078d0c8673424419c83ab1c5e38a46fd8e1f0cfe16dc02184d105c10eae05983ab241e34521d5d0910cfe124c9078d048673424419c80b31c5e38a46fd85631c3d0ce69078d0a85430a846c142e18b1a084c45e846a8543360425782a11a96350c6a8804309a219fc2db856f0cd621bc43a886311ae4834235848b0b1a197c8f58d46854336040598d8b053e0164164864f0cfe) (ReplayFast.packedGroup 6 0x14f626784c888eb128425b808b0c1a1d2423a45038b1e43bc13694f089b71864ae444c9894e463c3a4955c841f00e410742e1808a0b820ded3b7037910ae22c842a893f00d446540db8946036a24dd5810be11046ac084108933182421a448984da136a22ec41b1a2d09ae83c826a88b712848e043e1893a3fea094d2270251030e01c857080db030c03642b1868e0ac21ecc35507c10d8e2c38b1481d712b407542cb894e5382115c3d90c8d051633f8144832f183425b83b8802b005416540d58456454a010c4cf02360056253874902da14f444988950f921fe400a80d4802f00840cb801702d2116c22e848906c611fc01e8493084a3b52244c169002e175424482350a111226241801688bb116c7818efb007e109423f8efc88b703842ea85b886c702c478b4169802e065c0158d7b1b12360402284250195036e22b84b70116183422d40cb88fe360a00bc1970042005c06580db0992468a06dc0cb06c605a4240803d01b63d9c79d84251e91036e01e80b101b63c3c0e7cf17084a3c4206dc4a9007a12dc04584890a1e036c79984570b1a133490181cf10fa1cec24c860b27e9036e28784a9007a10949e980db08ba21bc30587e10de213b479044899e7212247a341698c4612040b443639e023c0c77d803f084a120477e43358c32241413c8602839f12a41b140cb839e032c19a4017832e00ac6bd8d8b1b12143c24d849f1afa360425084cd002d127e6c4850f0a06360224dcd890a1e362c6bd84b701163634253860d0b16360422b859c832f065c24f849b090611ca300c0b31e1d126e05784830baa126a2dcc2351e6d127e0cb802b17a635ec5e78d81093e339c0598d7d0b7236342f8c9050c32074c38a90f28b73538c43488c90b1e16aea9d85a58ae6364224fc483032d07ee68880b31e29065e0108197093e07ec19a84c988e613fc01e84c90952142426680af0b1a11b4433886b20c61fa42768d09120a09e430c84f918025182264c0af1a210cd628c833483f700840cb849f019607ec31184a9099200f40588f0f0b1a123423441fb890215cc0b484ff0952036c79984cd078a090c29281ca81b712247a0867d0e0a2cb406d41699e6e3d142528488819712dc19a83c303f605a479d8f6f099a032a0b4c4a902063cf413781692865127e7808efb1e0a12a401f84cd08ce218443693d31dfa12048d141cf9df6040c19a4197805635ec6c58d8109421334022858d08ce21a443087cd10da4f4c6c1848119ce08542b992351b21032e22b803d0c1a09bc2c7849e802f011422b84b70116084c33f858d039e11b443e82e10196218430786110de616e432c8881032e1562004c67f042612dc04584a704c6162c9518009002d168e28a8b7b113614d2243c741090e162ca078b9c8a070114281459d899a21f22b1c4a123dd140e2668503240514fe25093e48a7313a4439889127a113b625495b6891301648f7823488bb12dc0458459253e4f4a22dd3ef21dd104630c82792872492c8e343c78a7e122429c42cb8c1a129c26784b716f614543fa87f90ffe0f1c8959121112a117422d841109da14f205cc67d0e0a4792010c52d002602bc01080b90a5a004c05884831a0d02e62968013015e120c2b14021817214b40098021099202bc19a82cb0b3a124c25291f30162123219ac6510596124c0588f1b04de0cd2249c0b11e1d00862968013015e14b400984ff0a5a004c24985a3004212046858d9d0396342428f819306d5008629680130926168c2d284a523e6218443693d3004234322d2c4930042342a2d1cf051a0a3bec2408efd27a621bc4318b2d0da1124e2968013015e14b400983c30b4613fc296801302063cf42498d0a8b47040c77d459d816234a4692858d094a1b4443587e90c32071c28f8d032a06366c786456d8a82072a135d0cb288203d205cc52d002602bc2968013017209ac1a040b984d602e42968013015e158e2ea852d0026126e11a8d0a838b19e43c181c484d7120c05cc52d002602e41358473815e0d060588d0684d702e42968013244a158c05c852d002602bc24d852d002636742398d0904d60d046854563817214b40098519820614260578d0a893714b4009843f1a0902e6296801301720b2c264852d002602c429680131e1e12948f9848d90c221b49e9846b89023c42165c0b11ded02e6235848d01720b2c29680130786126c0818f3a893714b400981031e7a124e13780cd02d3230443693d309023cca05cc46b0a5a004c24984ff0ade120424c826b017205a474a89131d2d02e61a08f391e6602e42d18f40892714b400984931e763a7c7b78f2b09a2126a249c1031e423cf474a816911d5123623584931b3a14b4009848d1e763a7c7b784d11c265752249c46b0a5a004c121856f0902124c27fc2351e75124e24c81630925126679089131e45124e1358341006d12360818e951dce23ac79e446b9e0a14b40098e8f1df613449cf8861090221b49e98efc886309c49f842678cfe183413391348677085451043358cee011493040db81b64f4a17acd9d0b850a863588bd6849b4ff483b915283a30e7c1ce8f30839318840da915328da07aa0e2c3ed14b506be30c81cb26b64852060c51f086100866ce856f009209e4482861909ea51cc3b680c128460aac126917d004206ba06dc8750f9a4682027c1b504e6))) (q (ReplayFast.packedGroup 6 0x9c45ff400980ca0134821806502e2002426680dd23324e8c0ad81732292090c28a8121004e11d477c412180ca46640b982430a2a056c2668f07008a12ea06ec009099a01940b88005002a345c33d812122b223f40ad81731a12037423a400980ca05c40028d0b233205cc8a482430a2a3cf477d8009022d019604f8017002a193c16d809f002e05c400284b70116082c22b84a100ca090c28a82731b1a339c30682cb0f9235fc43094a5060608cc6c54273816205c2032c0bf084e02c46c68ce71afe01940688d8320d208be2418d8a841705c40e4c0b11b0105c600280151a0e01240e481710392001400a8d07233205cc121851502fe3c340ad84751e1d072600a8d7d0952027c00b852d096e193c04582db1e3618340e48243019e14547878457099a00fc23a87c91e1a2184a9a93808393109c1438f0d26c23c3a0a9c1750c320a0c1ca82ff02a64c420c0c76b058e0d541a2812c80f306048cc4005802a12dc327809f00e6015403c8039000a02cc0e4812b1d22148426880af005635f429694e309421374430886b10da1f7403b90911dee085478c847f148e3c449cd93e50caa194c78b8a2f149a0b44b1d41c9800a57a40e4400580f2005404f80b31e36082c748852109a202bc0158d7d032e090c00291491ded0016306858f291e0012105c07908ae005425b808b013e3c6c30684a30416023c01594e310c21f2428a80d6841700540578d7c80f300543004005894e3c3403c874902da0c4c002863a839302bc00a8414837f0c6c1d740cda0620332051c905043a13d2010c5d50b0e55541954015802a02bc0df8015011e027c00b8021046a0722010c015011e027c00b81bf0592301c2ea8021041612045dc80a28417027c00a808f002e06fc01081c90592301c48285870da2218443693d31a1a30e402741c98592301c619804f1a1506fe00a80af002a027c0df823502d106fe00a808f013e005c0df828b0592301c30c89050e56161c39d81c909024dfc6858bb905ea143400e91671a2207040c341c98baa0054047809f002e06fc14589050c321cac2ae824d0b4e193c19a81c909ba08bc7998d0d1e8a3a5c8b3822d02d6082c55f422f8baa0054047809f002e06fc14589050c321cac2ae824d0b4e161c327833527a621bc43186d11a16054411682b704170bf486b915283930054047809f05ea005a0dfc015015e008400a809f020605a6685811789063cea010c015011e027c00b85d502063cf4685804b045a120479995b3053a46d413981c8803b149c29493b525a1005600a801d013e00ac0108291013605a408b419d82362b2c514416982b6538c43390630942133409bc61928c1045e827801f20fe586429684dd00e604ac148809b1d2a046c2678e951df61864482921f055613d412c86df14ca0e5419888851e41008604f802b0a5a0b246038015003a01545e98d8102d21334a71886110ce21ac43688910fba29cc6c586991b060084051c051036a42aca2482a90556028c9c5820b06bd028e0288619120a31d4855944909ea0aac9bf85a70b3e13e41d290be80430414039812b1ab2137408d8a4700ee17a42854015803a045cb0c8015083601cc095907f0186015425b808b013e3cf401584cd0942538c296886110d613743f5886d0fba01dc277847f148e3d2c2ce82ed261e4e6c7b4850d09ca195432980a3145e29340e381910e5e19a200ac60d003a01cc08b9619025641fc25b808b013e00ac29684a709ba008409b811b099e06740df828d013628a40ad81791596090c6168c31002906fe26784a701863c842c880db10d2143c4648f29073658520ced07f1df23bec08cc28d0772046404d4137ac3241fc74a8e931d1e133414680db026e026a010d6190a5a1374039812b20fe030c1d08749006a046c26780211496143c3bd85731e7218cc78140358e92129c74a8e8f099a140a00ac11b006a133c30684b7011614540b08014822f363400e809f0056129c30684210116360422b94e310d2218446492731b12045c6c1847f1b02362c2c485aa822f027c01584a7096e022c6c084570c1a0074a7188610f92145412192731b121444289850d10d61f74433889110da13340828bd305920a84aa38d8b045e06fc08b811b1ab2522c0ce8d7e837f007425b939b0b7616f45e88bcd037e015416480770ae6142c6c8870110fe54ca0cec0bf00a214b408b8af102b6126489b9347033a0c7c2b8401d8be2007483f82c90d622f4c67383df009e35621efc01d20fe339c2408d830be2027c01584a1241a2184241886d27a6362a1b1c5fd14790cae2c3836327fa07a200ec5f1003a1084195848308fe58645dc8cf51a1a3414021853f08b6344c43485731192346c1cd849b1a2d0e6e2c7953a803b0b242f886b108425864195852d099a128426e929107360a44827809b003a00c4233815b10c2219c4369063099a12848fd8bb91a0a3454689858d27a615cc68694611a360f7c33e8705247e2e0436c8b86873712dc68b8d0519ea183431983b9021234221b7d4bf0e924e3a027c22d00a209cc0da94a5009e0e6ca49836e8be317c483f8d808be3342c9488421813e005a195c09f00550b6e0288c75215606d4210832b058e5294103831505b5167628784cd0b3a00e419b84bb1d92056c0b6809b051a3cb22ceccfd0a7e34da2b8c20d2add) (q (ReplayFast.packedGroup 6 0x1a14b0b85991eba15cc8bc40fb8e420b0200bc017013e03ec2418ed681f7040c11740178c3e00d404f85d505ca0ce426680171db21624181868510d22184464881b10da53fc0588d7f01f635ec229826320820b848ec81b10b6a36442c284812bc6360c3c6932d1b1103ee5e9861f01b20b3c4798d590722090a00bc09f006a0b9419c84cd1afa3c6c01f939f0b12219c8318341002e3bdcaea816b019e3a441ca848101f6073a00bc03f059e005c19d4341850e0efc78640178486312400b433b8902073a19cc0e11b0d0b9604f9301020641b46bd8d8d0b6a4184430886d233612046c1423f8c26071c164829105ca301c82892ed0b42166c30285f7047e0bf43e083e0865f00d40fd432da7ba090a172c613038e41fc148904f090a4144976801b05da11f43368d770f6615a215bcd1b02363a92154c473082a339a00acf3b002a3d020c3c4cd030d041628a810502ca1424a8782a8843b007410e42a9807e13348f083c5054e344a082cd8119ce133408291e12406362428a82a783ea090a107c1031e7907b601a815f813e03a46c340fd8b72361a050c4ff1b1501968b384cf1d2900de79b81031b0d00d600280371e7e15bc01a9089006e00147b580351d4601947ba80fd1a320284090c0b31e3903f600280371ed63a8c0328f75241e00d2032c005006e00d425193e51e9a120468c80b31e3a41fc999847f1e123cbc1d58f70806f0b9401a8065006e422407e82a91e7503f601a80370c2608cc121833302420194154820e806f048407e860100ca03f479d8035233e5864999847f04863a54790815f006d03f601a9089024201940f682a708fe03f2153c0b31e31083e7b38e9f041e3caa090c065006a0484309829f176e2ee468a81c726b60a9c90a85c107c104860328169006a42240908d1508fe0ce2090c035252e120c8cc848104863d9c74f815b098e3d22032c035211207b4090803500ca184c1198333048618040598f171d22083c786406583da048430080fd006a04840f680650baa178422983c30166027c0d4807302563c5c290832f143501962ea817b0466186c0328601016601cc09585d50a423c6c2c49159047a0cec77b41218baa00d40f68121090a00d48cc854503c10486090922d056e0cb2090c4811a0e342c68985d5013e345c2c482f90bc206a41978453047a048468241ed95a600d600280351b1e07b419ec0af1a3107b62b78005006a363c7b581ed03ff02c478e41ed800a00d46c784831ee23cfc0028c6118ca12942408f4d265a4f944378ea310c647cc0278f08806b00d40f6809f03fe1754284823508e507fe0f6848503da00d491281ed006a0cf40ff8473015e1f9c6858d0903260dac2e18d04867b48b40ffc473013e146201ac56f006a0be412181ed068100d62b781ed19ce10540f68ce705f2090c01a8d89065e0cf404f81a91b16184c2ba8bab1b221c14572937f043614749768ae703fe1eb4570403585f207b401a856f04860d066738d89065e11fc19ecd890a2e4e1c6c1403585f215bc2ba80348467147c0e341ed89060cf40f684810aea08cc0f0433d89060b941a0833d09260d0419e80b11e363c6478b85890da22184436932d08d50d0617c861f03c2075c2868d89065e12048f38d82867b0be4121809f0aea12042b7803502063ce41db916f1e6500d604f81a91b1a36046c58d911b120cbc01a433184361912195c613038e583418c85770d66578a18dc55f03c10bfe30982f58ac2071a177c61304e60d8414a92ec85db1b7c2be85ae856f184c2a281c68553184c0e3857507c2086c30985f70c890a7e30981c70a8a4662030c061038d09ce90c830725d507fe0ff82ef256d08ce28e86130466150c3224233a4321e541f083532191082e29280a2832f15cc2274171899a13620aac27d036a45640f0817302a904861098ade81b3187c479830b0219019619e8d33293500d638285890d062b948398ae2802f15cc78f40158d06121a004c1f30cd9001604f8009005602c404f80090056005400b808f01ba129400281211d2200d4328848d241900d600a809f001200ac04780050906048200bc09f002a0024015808f002e00d432782da806b027c004802b0162005404f8009005600141a08f1b1e1e00d478884830ca21154a8e40358012005404f802b000a12041a0400980ca00240239043006900260328035212200d40028015001233d4267852d09ba036468584a117722edc032847f1a1a4f940ac8d1281b334146838d15047a19fc1098b10806b019406c93d7002a002403280d902e212049d180351e0e3d2c79e8059094247bc2418f6e806b0024240829f0c1a065c01a84cf041656cc24183db1e75082e79080271df100d601a8e92832f3ccc77e8e970c663c8a0b8ce911e364e8c8a48f0d1dee18cc78740d980ca45240028d17002a341c33d800901b1048621e8d0680cb027c00b8009002a193c0da80650c3209fc85595a324a256140c082c706b60d1c090809f0c9e00540028009002e01948558181087a42ac0da827f0c32568c163834706b656149288d070243012c8e6406580ca3b640028065087a120414f80b11b0656cc11740dd89263602032c01500123a4478d80650486065c7874065802a3c6c004809f002e00146838f0f00ca3c34a4a829d09023c44ad984831e3101967488d7d1e36) (ReplayFast.packedGroup 6 0x2be85581b5045200bc10382c680ef02bc082807681f712046874077815e001468780fb000a07e47a184831eaa3cd402c8077000a027c2528103221247bc4378eff10c60a2c025822d00421b420fcc077000a3d620f9c679235507be30c827f23d9077e43088930b2a11b2066c03d019900d60b78034819b09bc2c580cd0125076e8518b7a832f145c2154169823614e4a764035806a10c20b3c2110a650486046851505950406028859300ce07ba06ec26904de3e02058c005051101de0588077090200140578d0e816305a4058800514c102c6240807780ee001406e8f57000a02c40578f13006e343a06ec62500ee0014314800502423cd203bc101000a01dc06e80fd29b60b5c7ab41418c3e560c142934b254e050206ec1df01b901de06e8101000a189407e96192112536c2b981970ef63cd478994d51e4a3d6c059842f1a1e120c03b960b08a62db206ec101000a059c0ed80fd21124a7406e80b31eae343c0f6c48321220caa0edc167000a03f479a810121120014a6d80771e2602cc7a88f251dfe343ca7e84830d0a3d520e7c1c11e6d0476315811c83934ed4922415fa0a20bb4976415588ae12848e14141a0a24384976410182be04040578101028201cc00280b31b0a08fc789410182aa0504002810103ea15bc7a881a9aa0a090a0cec1bb1e2504060a08005020206747a983691ea106760028d0f000a36147a98f512332143c0ad8364820300140ce8101016200dc789419d800a343c002829f1b0906560028276828305040578141016605a606e816795a603f20a0c1010282057e0028f3482ab001474c41418282048407d4141820a00140a0815501fa057c767848302ce00147598ecd0d0a45249d18eab080a3ae20b3c0051d95057e0028f57020a03f4900825d2332056c2418155028200140af8f131eaa010c2c4911b092a0dca0afc4830946010c7af8f150b1211a443491492746206c78082211e4d050600281551d3200140a09199090606147aa8f571e263c94251833f036d05060028ddb0086115c002808b0946187c17c81e103ae14346e58d751bae016424180bb032a37642c4846910c21fac81987c726a60ca40a04155800a4a446c24121813e040a08bc2f9048504162408101800a343a07ec0051b0903ee05880dd800a3c4a06cc6e10981028630981c680ff184c3368d7728bd01b690c830701d9015628a81672a1d00d68328100803b122479440178e0a522403a85f2802b1a9c8eb40098e8214d2002c0050012005401a8f3f002e346400e8d8f024234647b18f3f0942133483f8291249e5864784815b09ba3a8c095819c803b0014004833d002f00540028009002e483c6c74017800a00240ff803f006a00140048f63099a00542408f4d084a3dac1e2820b0485005600480051e7e00d400280091ec63dd400a8d8f002e346409094e310ce1fec83f96191e123a8c3198b7b065a3cba00bc0050012005c2418f70802f005c2ea8035000a00247b18f751e7e13342c4801d1a3202cc78e907f2c32114c26e812b0bce291200ec035000a00247b1830310d223242c492911e3a1a14a7f93a31e5d005e00280091b1e3cfc00ac0050012027c08181fe8013002400a8d0b002e36045698600802f00540048508802b002400a80371e1e483c0e4401580e600240b48009002a3c3c01a8f371e7a129c342801723324e8c0f0815b22923c8428695fb0e9253fc46390630a75005e00480dd002b002408b80092522360479e93011df609bc83682af006a3cdc2ea95fb08a6005416e8f390a1e549c74a804909023ccc2c184e903f21a8c5aa4009802e0024151828525da1cec2c3920115a60784286803503f61334250939508c90026004806d003a154c0f6805502aa341a00ec017001201b401a85d502be133400e855300fd007604f81e10c3e4d2c13f83bb2b0a007439d8105048501b600480172602028448284f520da17541764009802e002401b848300ab19446c5403789060152004c06d0942133400b861f006a027c2ea8055006e01fc24080b11af6360c0228643084a21846c4886d233616d4004407f8942187c6be8ef7273e219c43590630fd213b4786828320a2518427c80ce806f09fcac2803680db005c01a8d87090600d43118055855e120413c906d0b0650e201bc1e10c3e4d2c13f81b50776012ca248c7520a200742df81db0dbe303c06c80fb0b3e0ec49da81a922a60e94139807f00d9005e00b803715a6015407e9149039e02cc2668d151a2e34142c790ef04c621a446491d91a3611fc2b98d0d2c2e344a0e7cd071e320556a71886110da00e430f847f1e22073c0f984b1287903f6569832e80ef23f40aa4055806e2b4c00b80350baa07ec26684a1229208f422983c308ca21ac3ee80550166345c2058d0480ab341c78d8ef700aa00e410a80770a42425ca6d815b09123c3201bc017006e0aa4050c035013e028407e906d0b8a16d411a8ce71b06538c25891f5273500de00b82a90baa005c01a809f260245dc2078103006e41b46bd83c30f02189c1818ce70b6a0114434886110d6015410a91330f9a22043ee80770bde1a0c2808d9105ba362425a92e6802f00d400b92910906466424093a303c2056c8a4850d078608bc7af8f6f1e563c142668488845f08bc26684a1263a1192117c0351e2a3d847a28f271e02))))) (q (q (q (ReplayFast.packedGroup 6 0x76e142920106c905ce2508144824311fc1bc400783f600ac090836506820a4c1db9619020a19ec0b9823f03b6009c108858f05da132c8e8800682e70a4c1db81fb02e64562149c34103f600ac149823f20fe52ac08283db05d90a4e1a0802b09a607ec0138633020a4f7417641fb80560a4c1218515094e183408283412c3241fc22b83b7047e058426981fb09aa21843a0950d06c215cc16342f1a9b60bb2149c341229200ac11f8027099a0d520edc67b0056183411f82630b1e536c8e583b682ff076c1eb402b811e00aa090d20104ba01cc306841700ee129c0908431068205fc149919d239621a433b88c90c761d2424182f68527129c1d783390e9204cca78846482ff480412e82931dbe05fc1d894cf06cd05fe30691cb0cf60412090c073082e01dc8cc815b090205fc0b996190652048426682ed0486041428a84c882430a5c17883ad05c21164090432985ca0dcc194840b07c2115c090c4af024110c61a08589084f120c1364417811e14b4015439ba7463ca21bac89706050dc60b0837082eb1a9ca6040b98b6e02e202ed08d0735016e33f92e0801b05d407a400b89d212b4266850f09422184433886d11022244831922f08e20c942aa85050a0e14d4005800d00b6017420b871f0d860dd4a1f84bd108e15ec34f44258a1e112c25d44218b1241ac342848e82530ab415891b9207a04a405580250b51001600291da883f001454e43cf800a0f3a20ac0051c7d04ce0028132881f00146a2440b800a386a202c0051c9d0fe60028e3087c3001472343df800a38421dcc0051c150ede0028dfa876300146ff43af800a38021d6c0051c2d0eae0028e14874b001470c4395800a38721c8c0051c990de60028e0486e700147334369800a39a21b3c0051bf902de00280b686cb00146784361800a38d21aac0051c510d060028e24867f0014701433d800a383219dc0051c1d0ce60028e06865f0014740432d800a38ca195c0051cf10ca60028e56860f001472a42f7800a3962178c0051ca50bb60028e2285cb001472e42e1800a390a16ec0051cd50b3e0028e4a858f001471642c1800a39f215fc0051ce50aa60028e7e85470014741429f800a391214bc0051cb50a260028e6c84f300147134277800a39c2139c0051cc109b60028e2e847f001470f422d800a397a114c0051c7908860028be6843f00145f74207800a2fa20fcc00517c507de0028be483bf00fc25281bb012506de0dd83ca832b298c59b41598046006c0784119858a0ae497193cd259a02ac8ad858105f649ac11b85ce82170fb45ca4105800a388203bc077020a3c52083c50d039504160028d1124ea0bdc72f8bed00ee20ac9488d4d2656040c25284811cd216dc02782f123e6163443488610f9a21b49218e730ae639ec33e85ea809f08b4025828b05fa454c02790eb09e901de03b8d1081b713a4aa6922e810301acacb890925ee186414281cb208a0aec0fb82590136051c10f82df240a497c18c407780ee12047a24077988e310c07e84830c9e0b2406d81051ebe16dc33f8f5d229611bca8a805f2b2e44f4040810703fa18640e3807708de49dc11d8349070e0de40d58147029e2b345c88b5f16c6295c5d084e909d60eb41b341078c9e03f48a5848308de545406d8105241e3d7c04085b72316041c0c481b30215041e07e864f2296120c237951501b604149078f5f0102462c02f8087003e44f42db8106821719fc56641078cfe18640e38147029e096414184351599020602f9597229644f408382bf0356042c813812d06f618640e38147029a053c08c8081005d04661228a7d07f23c9a085c05f2b2e452c1be820324f104162418f5f188e310c07e80db0346193c907914b090611bca8a805f2b2e19fc2db8d871e6e12940a28f012962131402f959705922c6c2b9903b08bd036e06d8f6081fb001471540db8906036c900848104ba3d7c79b90691e89036e7af8d871e6e027e13485c880ef52c40858ad480830c4c020863d21dd00160028077013e00ac0fc40b384da58a2058c20715d1022e8cc93a303150166291872f038d001607e800501163d5c02c8eff20fe0a5c789920114c1016600280591eaa03f40458f57187a30fc05881591ea502c600280fd01163d5c79a850f01624a7474c948f1e4a0a1430c82a30c92161c39d841e8163143c00280fd01163d5c79a8045094214b412180b11e4a0a64a1b8e9922ce05849b8903303bd02c600280fd01163d5c1d082d6811703f4296800503f23cd4045822f1e263a648b3907f1dfe18cc06d8f250a2a0cb2045c00501fa06dc0028f3503f212dc07e852d01160f24013851501ae459a02cc005011602cc05884b100b207e479a80fb820a4422058c0b301fa14b400281f91e863cd425b860d0cee16240588e99090211e468794d502320652058c0fd2c32120405840b383f200140598f5700b203f40028f350ac6424477f40b38442001411480b301f63d0a114c0fd000a08bc1148f34845f5864789422981fa14b40028e991e26459c021924f02b6139a110c0051ead082e105908d20d503f603b80fc818b186414193f6815f18648558c7504fe0eec11486470ed21d548be855d018a02ba0f9c60d03e503ce07980f5017a5512105c5892a9d081ea9792390c9507fe269802683f7163c8ce41058a5e21ba066c4ab0199) (q (ReplayFast.packedGroup 6 0x135a07dc50f09661834255808908ae00fc0aa94eb2abe1fa443080930c6211b2001c00b0652116a000c4af2262000400180fa84cb075c0d0826522e50cce2b982b1057202ac30e8567159d0ca600080ea85df002c18141ff8f0612cc035890925ee11fc0c8829d03fe234c0f942df8cfe16342db85ed117622e440c886d29de410215fc73b0c32028a091c2c3228e187c09192a884bf097c15f84810baa4bdc15d82b6857f0afc0a48d82857f0b7c02982bf016a3c4216fc2bf1e223d0c12f920f250a3ccc6c181c1099a0b5e0dd836c857f2acc12f42b780d624242b2856108fa556c956425f802e088e0298021890209e200bc01f081e02d40828341003e103c2548021087e4bf42c68016804314b41a0802109ba01cc095828b0baa15cc1db835522ce04541b0811b0e0a2922010c341003e103c01984a9004211a400bc86910ce1f34448832d06aa13342b983610cfa005a010c051051614b41a08073003e103c2ea85870042191c96e82230c9a556c2b9841f04f20cb41aa908306c20f6426683c50cfa1c140988243170e522c5c641d3807247e20d2cb0315fa0e8c586419985c60b9c5b2415d80e60adc7ad413d899a09542129465081d042e0d28c3a820f11f423f84f081471c547fb405382ba028c689813d1a32014c3c18d1b0aea344412f814919cd014e687815d027a34640518d130966066468a847f1a1a13a402981070aa9014e68780a31a26066468a847f1a1a13a46858365083204f468c889f1142218c438922f00a6000422d8d110aea346c0858681207a341a0cccd0f027a34640518d1309660d942ea81991a1a01ac97b89091a160a740c881ff114a228446b888f03a616d423e84e50ad64ab430586610cfa177468d85050aea4cfa0ffc5590ab6143427284092559074e1b292f7053a04f468c80a31a2612cc331867f2372341a0ccc4b309d216dc921887510e6235c45185550ab612540c892c30cc9057668780a31a26345c0e98ce703323434274813d1a320d9420c815d1a22342c03e85751a0e346c33d87830215066609e8d1908fe345468581990b91074e1b28d0b03a64eac68341d39a2e04f468c94cf229234120ccc07d04d2341a051c13d1a32066467380a30ade34420ccc3650332026c84b809722b233d400d8d051a1602a414282810492345c68481d70c6634420ccc13d1a320d949d5914903a6341c68281991812536c0408d1119ea342c0ff8d1683330d949d58d0703a6056c1488243027a346468484db1a2e15bc688851503321322148c1a122e60734132c251015506668938d0a827b187c1b282c3057e344c8ad8d1b03ae34448a380ab003600940c881a104b645ec121825302520e2c12e8d171a0e04f40918ce6827b129c28a836503462ee45db8291027a204440788c910a21f948ec82650332161c68485fb1a090afe1b285510557078414cc2c3228e02ac012806726aa4cf40d54255801651c2051cd0b0146341c1b2829103be1f8c43294711a1d028e1b2815d0522343c685803f099a12ec28680a282bb345c0ae8d1b04aa0a620a0c793034a050212fcd0b02ba345c687850f007e133425d816f018a34220aec5731a26097c68381bb0a1e12cc255808905561d246848d0b08ae0f240ae92a31a0a548467a42ab84be341c0dd850f096612ac04492d708ae342a14cc52d05271e6c2bb429182b6070489c851a84ab0954683825f80fa342a12ac679095618341b281bb07e633d412a913929064eec0ad838b109e342212ac1bb0c1a473c46390630457312412141fba97a0bbc82841ef803e001c15441ed816a0b3a0edc0730255036e25680da8393184c1c94195885203b20a4c1490c2e06540e3852905ad065630b86b70d6a1aac14c875d0c96424411594728293020452f944509b5050621480aa8103186404040b19e763d047998ba31e7d02be7528e9f1d462e8c74b408181021c54057829924761922040c1c7010202be0e38285208a096426d81490135020600f93a728ba05e400d852b0ac2029a03fc01f2122020200fc07f05da007c309825f038e149c29482332696483c05780fd03ee0d941a0816d0392128411f8313016101fe00f8613015e032414c833325da414439d85870282007c14c92ed0ede414430981c72696073495d921b0afa01fa0a0c0fd05260d02057c141003e184c05781d701f902be0a080af0772422415f4141815e0b1c296801f0c26071c16883b7286e050200fc01f065902be1a080af076e422407e40af803e0cb41db85510a5a4a740578365007250dc17685310a1e0c441aa40af890207b200fc0af2c320edc05784f5249e413c00f82910c32096412a82ab14ca07341a082c7015e24142c384f50e76493c827801f0522186412c83e304aa0aac532872d25de1dfc0ad921301f902c62708354815f097ca47929d0c32076c082828505da0edc057864703de07ec11f82110626181405840af840e097ca4781db020a0a14900864f04da19fc10b8195015e07ec2fa4195820a186412f81cd058e523c17682850c9e113c1b0842f0f06065484781fa84bf097c16f42938486145414942df85be03f414286190c9218643ad959885bf297c07e425f8c320d04142852d0132026c822804d28720964ad1818b07160e5c16f858704bd0a4e1db83710485097e1db880b048507ee176825f047d) (ReplayFast.packedGroup 6 0x48200ec0170172103c1a080d506aa010c00e833902da058401d805302d211fc1d2948f060d007600f81ef05520cbc241805302fe0e5400e816d0549007600f82a902fe0e540f7832f15e20a9200bc0b9081e03541aa80070682137409983b70086045c00b801d00a6538c08d886710d60ce43fd87dd0582127c10b8ac8803b02e420783550682035400f83b70086001c09984dd022e007400b83390582162434283d50735007619c82a8802f001c1aa83410266137406a80b9081e0edc08b801f002e014c00e8391059e0d94202401d803e41fc76f8415233a219c831939d047e00741544017808601cc00b833915a60b3a08bc15b02da00ec08b810526620bb208bc053003e0b248ac8453082a08f4ae28b0e81730d0406a83550172014c1db94e310ce418c250816b264a0b1a05cc3b7068203542508355000e04cc0b584830172045c9068a2710ce09741349063026e0aa208bc16b007e0ce205cc16b007e20ac05c8339059d02e60b5803f0672128410f8103144e02e4027822881730b04081848105ba483443587e910d21f349188f29022e031419780b90545045e0818481051e07ea06ac00701f900ee0ad816b2332103a009c2af2ba245da003c03b000e004c1a0856f022a007c20782350aea03541aa403b8026007c2078341000e184c11983b704860d5426885d9006e014a009c341000e004c56981b080270d0400381030a5a004c1964007868204140dc81e10ade001c1fc8117076e129422b82c7065a18342798243065a0b1c252857506aa0d842688027047e00ecab288ce807700ec0f9955705d9045e0dc800707f207842b783b7022e09b41aa8bff08c20bb42198e12822f120c1b940078372103c1fc83b7000e0cb46048117047e09f417c830c822f30241768007065a0d542688041022d078608281e1081e0fe4068826305da4f9c11f41e1837604120dcc1b900a606f600f83ad081d06e6241802104da0edc2b782c7003e103c252835509a2483443388910aea39941b041b18206103a0c0c4d10bb2090c0fa8103075905160198034827b07e4110827906820b1c12a835481df09e41368105047e0d040a2832c81c703b41cf4063890603bc136813d020a038c2408279094a00fc03183f922620cb42ba81b9057a15bc2fc406384da0414071848104f2018c1a9834f06b60d640d8832d028a08fca5890a5098a0b6c0c041b186a615d430981e31dc104f6071848101de09e403e820f046a15d42b780d50566516a077c0ef094a120403181f9044209e407e825528e20b1c43587e9027a04140dd81df03820f3c292837d064206c421392bf047d04f607e848104f251c4433889103f2088412a82c7099a03bc0248063044e4cac2b9808724b60d82077c06306a60d1c1a7835b06b206f43b583b701fa13140b5823f06da575413083f9020a06e420840e3868204f407784a50092018c102837d01c6120c10082090b6a021c240826d04f2090c10a80fd0ade0784163810509d212b4238886f0fc2218c0ef91f30da254740b1823f0b0e0fe462c82ec842b090c26683c483c30d4c1ad810305f608942ba937c81df01241008063081e03bc8cc80df010d04f6240822d0906038c09e81e10ed60d4c1ac85750ade13ec076834109a2085419e837907720f7c2e3840d0cfa0cea116c13d0ed6038c241806306a60d3c1ad8359090207842ba856f09f603b426282150b0215f410d8645082a2e0c522850116f908562e5861f2bc507861a385750e3506f609981bd045904f607e83b70902038c24184cf068209b413c81f9044204f416381e10ae60d843829505048607345c385810d06172c30983f883c30d1c2b9871a837b133c19f40e38402081403181bd0092038c04341bd8906120426e81bd0b9615040f041bd8d721a9426f415380ee0caa06ac01f081e12942ea832d058e0d84921878310de035443191f3047d0456111801f081e01cc037c02b065a014c05a809d02a606f423f806f0aea0b1c082835506820d8425287830e0a19f406a8115047d06f602980b5020a31140f64153802e03f208ac58d042a2b5c97e40d5851604545318ba6813b014c05a810502060d02037c47f04d900ae00b832d0056103c2b780e8802f0e2c207801707260d0403e810480c307049d783b6802f014c1c5840f00660fe400b827300c202d41f082e1067205941d581530379018629683f9002e154404e8273066a241427a86df2542562430c828f090a13e4956942300c20c6426183dd0d5e157406a806e84e7027400b80530716103c14b827300660bdc0b7833904ed0a5e176838b052e103c2548053053e1f8c432843f25fa0d0214fc4ed047d0a5e1fc827f264e081ca24409d80a60e2c2078017013a175414b8235016a11fc14f4297802e014c1c5840f013a11fc14b409d8baa027419b8340813b0b9411a809c802f0fe400b838b081e0e5c02943ad816a04121cbc5d5068202d411a8104851311fc13c41ed846a0d0200bc053065a0e2c20781ed002e09b434c886f10c60d54a388340802f0b7400b828883db0e2c207805308de0e5c0f68053002e09b21cbc2c908de0e2c2078053000a005c163439387160dcc207438b803e0cb400383f886eb42242074373816a014a0ead59703aa02a21b3c2e9148d0d961ba939c8673143c188432989660f220aac5d12a2a))) (q (ReplayFast.packedGroup 6 0x1c081902b1eae1d0412185151d323bfc79a858f06e1040e00281172756040c003c0070292045a003c005021a45042b9808b205604740d98121074204b4082845109ba014c1bf838306ee452c0038483090201e4a8a828314da2b045418aa5157e4352096c0052282068c1588443187a30fc1af4121800a15cc559844e823b4e9c927844e821b0524086811780de0622086c005021a0b442b9808b205606cc08a810509ba014c003814100f22b145618ab10f423d6a08acab3000904360028149156600140458573020a014c89e9285000e120c9e781b30312503c26e80791eb62b1455887a51581041678980b51b09040e002808b1e6a3d5c7898eff00f2009c2c78f59293a3cd47a88f571e263bfc03c8f5b21de098ca8040e985d22c42070c2c30009022e04e804f0116001404e804f01c2029c00d80992ba6025a070c05301c2046c74d809d0486013c2b9815d1d2a1454029803908921d040a4845c81c30384027809d031604ac26e856700f203a2077c0ef147e0b8c51240ef85d20b9c50e40e9949a15cc077814927b6291c07480fd1e3e1d941748a3c81fb4eac00240ef82924f6c50f8a4705ce03a478f828d14520bf41f383ef1466292c0e1862f1f4903a63cf87a706c6292a070c005009e025c00d80a90136035e2b080c18492071a027c04f2b4e001406b8573034602740c481b3009e1374060812b025a409c1c4838524ea44f45588ac114da159c1718ac50f4a3c7a06bc0050ae602740c481b3009e02e40299275227a159c2b284dd2b4e2aec2808ac10906420c843940f14d62d9c78f40d59afa085c6c540c189ba569c50b40b98236356204ec2910009013e04e8005009e090c05c805324ea44f40c88f371d2a3c3c2548515037623a205cc04f0172046c74a40b9809e3cdc0328809011e0624039812b09ba285a04ec08f00dd013e002804f00a64a14404913d24ea459c121809d15da0b5c748409d8aa201dc00b8f62809f023c039809d014a3a6c036804f0485027605a84a5007e459c23388670ff6023c04e8e9100da0f14121409d96f601bc1214079a2ce3cdc032c065076901be0029173064e40aa036d28b0009018e09f8004809f13442ec4043833a361201bcf7b023900ae78e8d7d1e3611dc78c4017802e007e2b7801d8556001200bcf5d000a005c0918d86802f001400b801d229a014a00ecf61011e01cc03e80a4802f001454f8f1506e6001e00282ff227900160038483000e1754002801f081e07b40154007803a001c002801f081e01bc039815306aa09b41a0801708de00dc16486b1040e018c09e832d009e17442b985b7047e01e41b0858d0e0a19f41d98b96806f00740038005003e103c037807302a60d04252801708de041407781bb008500761aa80170682001c2378005003e103c01b80e1099a0074153813c806f005c2378005006e1212030c60b20b1001e2b78005003e103c1a0801708de001c242809d018201b406a80b904da018417640d5800a001c0c18c2a80db15bc00b846f0682001c04e8575000a007c20784a501aa060c3b9828f052a2fcc322806d01dd035612e856f002e11bc1a08485000e02740608005003e103c01f84a50172024c3ef886d000a007c2078341094a005c1aa826d058e090c92185170d360cb430580208173001400f840f03260bb204ec56d000901e69fe800720f24aaa010c4ad09d221b444082d50645005e00b828904d90076002801f078a103a00bc3410042005c00e802b000a1f9c3098233003e103c12182ed02c601861b585c3047d00ae0308052803b0074196834106aa01e401580050baa007c20784cd273e21ac3f4822300c20a7c176828f02be41b203cc02b06aa088c002801f081e184c9a581f700c240d4881828b0b0e1cec10e8243038214540c34061837a0012015c005003e103c1b4848101d100763278017822a00161aa800700560dd400b801d013a120c0024017802e0074213401780560dcc00b402b805603f200ec02b01fa0d0400e8061081e040c1fc81050b12018420786d110d21f3410381f7000e1a140dd81b70b920cb417c857504860d840b1870505da17cc0868213047d018603c8006803b0d040038053003a041405a837480771204029402b86820fe401d806100a6001c015840f2c32041421082f080c30fe4015840f229200ac207920104ba001c9d1803b0baa0d54b0c841505da1d2403086850209018631a88c510ca0c0c1a0403b87f20d54003802b081e0d04136848300a6536c176874900aa035a015c02b041e0d0403e802b87f200ec01583550902001c0648341020a08fc09e84cd2b6a575403082ec80770fe401d8105016a014c240804386aa0d0426680b500a614b4003813d2b6a0db4176862d038100ee134810480570eb4029401d800e58640d8401786ea001e06a8017076e001c1a0801d00a600ac095835509ba0604021840e803b005c00e83b70ae60d8401d834109a61284136800706aa1374906950510ce090c83183c70172120400f81f504f2103c0e6832d0b6e018c30a867d0b9e2e1205cc3f90e820d8200ec483000e137400e812b00a60edc021c0170ae6007c003835506c20fe4267811b094e1d0452385a314961a1c121877b27ba041200ec0170056014c1db840f068206041aa401786aa0d0406a8017003a0ee42418053066e) (q (ReplayFast.packedGroup 6 0x4c78c415582aa00120bfcb451ebd05a600981d91f763f147e18fc91f8e3a347de4037802600da0a2c1d5000904f6002806903fa02a2094c005074e065405541058026041208cc0b517c104561ae83570355044e6c28e9902d63d4205cc0b91b09042e00992591b2103f600983ff28fa1002076c399029e306435f40eb802635f203ec1ad1b05013e0098f0f03763602019cf1300270014559804f006601f400291c5000a30cc1648c0701da004c0758f3f022604640a840eb800a3cd402780ed0aea042c2378c330592301c158808f0c9e03ac0d1926b088203f2085c00523723cca076c03301da042c09e8f371e82001402784ab0112004c1218f33022a1454094889329ce3cfa08ac04f002608aa085c07d009d03b6019804f00fa004c1218005286a3cd401980ed0ade013c047816881db03b4002851724ea014c9c380051e664f3479f40ed800a145c02784ab011249d4029860d032e3ccc0a28f4080673cf40d480052372001415880ed00660b2435881150346042c1af856f19a5045600282ad000a02ac93a819100a63d5c7b48517270e3d2a089c00505620ae49e680ab022649ac0cf81a702fe17fc33940ed80663d8400281150f360d141a492751eae013c04780130ade05441c680ed2c422424055802300364d7415c8237033a04ac1c4838101c615342a49566822b04542ba8f76822b3d84019c0050026013c0e0927500a600cc1218f570a2a0c42027c005275604540278d8c825f0014035890925ee0e340978111203104c66c383371b0104be21d955b0662061a07ec00524ea0ab48dc82fb046e1212033c08d032d013e00280fd0336019c0d881b7055a001402782c90542042c0d182b1015604c40978bd324d504be00280a90562004c1a58237025e0bec0c6951102b106de07e8d84833700148dc80fd1b1600140cd8067037206dc93a80532a8e06f20cdc00500ce06e40db81b101fa004c93a8d731ba2066c6e641bd800a019c0dc81b7036203f400992751ae236fc0cd8dc2837300149e68332836f03f46c7406780ce03f46c4417f800a004c0bf41b181fa122c033c00501fa0ac400992750aa2019c03593cd12120e340a88111203211fc2da843b2ab617343528719036215d4956850d036e37c46ee8dc709c637e20dbc00508fe4bdc14e801324ea12cc0ff8df31af2372433b808d08ae128c43c41b1800a004c2a88067121201ac1c68111279a40640c392f680cf03f46c180fd1b0200140d48517011a154407e927500a6128c6c2842b0c16019a0d4c0130485069e0028013034e02a2033c00500260ab481e80ab004a019ca40825a833f00141588013057244b4055806715a1066e28a808d094e014c9608d82832701d451c8a3b074629020c3d2290b020c5a0c1c11b1e6905fe05482fb0156019c0f241518692498a0a2c0050c1a01ac3c18679236d04ce4848004820745cc002406da5ee0012006c31d0019004e009811502063d5a009c005020640f401282751e4a4eac009857500da49d40298f511ea6361428781448263001493a9095223a0bea08ec131023a288c2f28a528263295c51285db14a904762eb85df1441040e00291b9000a040c009818124ea44740988447202d040e09980130aea01b408a81512c3203ae08e816901d6040c6c14169833e3da2075c00524ea014c02b94ed10de218c0b48f3d1b023cdc313860d011203aa0b4c00524ea014ca718f6100fa361a0a8c005002615d4036927500a6054408d8e9d1d2e3a6c19b8e9482a3001403680130aea045420c815102d23da42748f4a82d3137403c8a4282a3001403680130aea04549d5800524ea014c31381511b0e36246c181691ab10546002927500a601f40a8807902063ce457a8f3682670014009818102660ac493a93cd0572044c0bf8441205e12120a9c4ad29da13a41f58872802700140368153225a0094009415d8e8a1d04796415382a601b42bb800524ea060484a812b223a499c17d824705f9054e0a9813300da1e5c0c08115030608dc0c3819b02ba467c23f84fb033a064c0cfcd8900fa3ce20c9c005033a49d4029819302390676002927500a63da408e8f4b0f0613a4589807514a1047608e8d8e833701b42bb818702a6060c11b813300da1e5c08a919f1eae001493a80530336064c6eb807d1fc9066e6ee807d1fd5064e3c181c50cf201d45914187822a061c7f6900702ba467c03e8dde830f01b40a98f6d030615dc08a919f08fe3ddc0c38fe100fa374a0c3c00524ea014ca76886f10c63d04002927500a601f41eb90611ad2368405f831f02ee4d1a0c1c005022a01b4099817f03020ac493a805306be30d40c18f6d196a338c65e8ccd00fa0cdc5f0919f19b1060e00281810562045403681330f2e05fc1af86fd262e30fc20f8c4d18ca19e423d4181800a019c0cd80a682ff0b246034153800a4d740a9415f82be19f43418f7482bf3dc433c8f6e82bb01b42bb4153a07a001209fc00504661214aad8c16827b46e400240b181623ce209bc41f189a31945d18c548267001415a819f015504b676d94bf28d63e7a090c5e70cf6106a02dcd7b1b1e362c6c0805b1b05047679f807d1ee9040e799807d1e95001e003810d01163d440818f34821b001408b829127b6062a081c0051d3240ac0d440078116001c2b98f5a800f022c7a880050116) (ReplayFast.packedGroup 6 0x56206cc54701b103ce44c822081db02d4006408780be021a067c48300a502f61368cba816f003405b40ab8342090a03fc217001901b6035847c808703ac6c682631af5008e1308f9a802b0dfc0f6400d800a01cc067800d08fe01b40f882ac801b02ac03f80cf00460014035827700da04cc0398043022206ac23f811109ee005435c86b50d4e12fc0e68801032a047458a93fd19721c641c19175001a03d4145877d25de0a441ce4043819e001423f807f00da01ac23e932f0b66200435c8c070d4a09b409980ab030e03b412c825d008502ae067800500d609dc036813300e615bc2ba847f051202ac23e8209265e200409f821b0d4a0a84389828f01c502ae088856b178213dc0d5937f0d4e09443898491017a055a03fc0cf000a02ac07983e500fd02ae23f806d026601ac2b28409015501fe0fc820f006615dc00280cf040e00e419c807f018a00aa03fc47f00fd01eea5f807b0385040e0f7839e805703ac145816f03f1008e0118005005615bc0678c8101e711fc099854b025d00ae00280f3020600ac2bb410380460014036813300d632dc63a85610ad6053c08340f3804600141368c07018a512206dd073281e571a011c00508fe008c067c2a7000900ae01580ab826615849bf402b80da04cc03586670aca11f2011c0230ade4524103802b0046001c0288005034601b40f8806b04ee09b40398c072702529488e95ad01e609ec09981b500d604349c0860702ea34fc23e4023800a01b40f8914900d6081c01180ab0a3e1f2caad825108fa14dc20e817d005502f62ba854d051207bc07140ab800a008c03681f1229201ac13b813300e606ac0a88111048211f421d932f0b9a1a9438c80ab04f623cc0f483d107ba15d40718288815700ac10340a58946082a011c1b5000a01b40f89149014a4524002806b04ee01b4099826d00e6301c0d581510482079c01140a5800a01ac103803900e615e426e82a3025609e4011822d014a041452484a1032a22342728a4708fa178c21d8a44804701cc10384dd054604ac13c80a5020a538c43388910a161bfcaee8194803f008c05e82a0800b007c00280ab253a040c067857303f2143c28a8224819f001405594db009a026400f80db020614340e3824b051601cc0f785770c82068c02c814124464c1c84180cf02920a920a0c39f0511016602c814082070014055909702b6007c103803903f20c4401940db82460012067c1930349001600280ea803f02ac0029089003e15bc0d8401f800a02ac844801f035a069c2ba82890352015c081878302a6066c0c8829a8157040c0fb4005820607dc0f080ab011e033c0fa82f90ade001406d8104800b182c00281c6819f033c11080ab0c1a15d414480330cf2036c09a82730562099206dc207094a02241218197056d033e02b80ab00e615d41f282890486033c0fa856f041e145c3c180db0065033e60380ff090902ae103808f00e6078405282270456085411080ab019e083c12a8104815708e4121829f0a1a143c0e380ab041d0a7e103808f00720c440824239840e1294044803908ae145411c886110ce21ac83187e90126097414f81f5095e1f243058033099a518214fc613178508e6103808f29c6041210ac08f00e6029408282070072538c266833710d6083c3f480cf27e2575414381b7275e0a7c121869503e9033e0ad8239019d040e08182b505720324003821484cb083c132824285730ad415bc56f041d0ad60f0820700660ace268854e820714b40648007041e081c90481e1044e08ac005803281570684081825101550ac6155812908f50abe24e935b0661067e33f819e845b04f411642998afe34ca021c20704420654a9e81f48027004c021402b802600aa002c2990009099613280048283050400242ad856e0012155c419000904060808004855317ec00240dd80260372153d47700090a9600984b8815b02b400242a380261482150c38d0009094e1298004850f004c143429fa946001214dc01305990a5e8bd8004819f004c06741238246001204ac013012901ee009807a805b004c016424180260902038c01300e10a460098a7a851f004c883428da2820012052c01301490a2e0098f0c8513004c78f427d96d2001213cc01307e109deacb800483cf079c0024275a44e00120d1c1a3000909cea8f800484db30d40024247a28e001211fd197000908f69ae800484774f840024239a272001211bd18d000908d61628004845b004c88c422b80263072114c0131845089e0098c20844b004c777406980d20012111c0131b6108860098f1a843f004c7e0421d80263f3210ac0131f85083e0098f16840f004c787420580263222100c013190d07fe0098fc883fb004c6d541f980263c520fbc0131d2107d60098f1c83e7004c77641f1857600120f7c013089d07b6009845083c7004c14d41e180263c420ecc01304750756009823880bf017c00241cd802608f20e2c0131b25070e0098f86837b004c7c241b980263e220dbc0131ded02ae0558004814f029c00240a9815200120d0c1a1000906c60098dac835b004c6d941a98026369a0d3c0131b5101ae0358004833f085c9728698833b004c6be8d8b1b0636346c48d8f0d0a07c20cdc51701b505662b081472c19035600980d481e300140ac80f129a6029a08ec01300a604ac290811c832b)))) (q (q (ReplayFast.packedGroup 6 0x20e024805280a336740518051010602b42b78575025207bc7b69073073d020e05195c701061bdc2cd8031035d0146051803100a2020c37b86191d12071a05cc5d31e7d0146028857503de1544051812901b60e7a028c575014614b47988f4101723dcc0a4805107ca090c0b1836b07763c2a05cc1490aea042c06740ad8146571a052c0091b01020e2ba847f0106028e2a181ca810700c407f856f07da07bc0678005073e05240e58119055d005e296856f01463da400b80831ed5028e2b780a3003a3daa051c619043615bc2ba864f07da3db410781bb1ea6023c0e382330a8a090c6ce8f2903de10bc5ff816307523a7403780cf04d5020e10781bb007e023cab4817f00de033a028cd910aea361a010c6850cfe1284266805100be029c01d808317a22f346c68d831b1e0bfc30980a11b1201f4286800b0042119444585e30a09020e26680510076017c29681bb06da0704031824702f902067b48c5718b609547a5407f87122a22037c0ed0011019e14681ec802b0a3400a405b817a337a028c0b5001300c45e9806f010600246c6808100a20abc0e540519b1e360c0068d8b00b6067c2c3861904fe461c2e14009801236240378d8300fe020c6c7800d00de360ca678d7b0c1a128c31280091b1212b402b8d8509d2019c0e98243099613446ac80512a46499c0bb80bf0aea1ddc07c408380120072040c0091b1201bc6c1807f82623612037c47f054e01bc0358039014e36140e5850d0ad601b42d9807f20ea571c39d85430892361a03fc6192872096c14180ac80df00346c6806f08fe187c0708d8b0d0a01fc2da866e80df363c037847f1b1501be6c6860d001a19ec251806b0012362422b953d022201fc83580431afe16d44308867036a01b4a86889109ca2f046c282430af212446ac80b927a2361a004c0ed001201bc179846f1b1e362c0418d8d010202943a085a48107097c040406f81da01bc1218d8517a600e4018808305a215bc6c38515057e1122041c0ed0012363c03782431b0a3634040869501950026076806f048636145e985510072005ca718515099a219c83180830146363400485a4814700c4168861301461cec224408381da36142a8806f002e538c433906310d21f3426682430a2a00e4006857301aa362c6c887050d1200242f984491b1a161c39d92d4810315bc6c3406f80de0362018c0310d6e1aa41a6834306a20c2c184856f0aea1e5438b81ed0102017c0f481dd0542012c28f95732af2072c2a681e3027d020661e80310aea0d342b78c2f06860d4454481ed0d521c5c6038309061e31a4071854d0a9203d45fb811b09a20d9c50a40318062070c0e681ab009a03da018c16102b61aec3548351010206ac02f81dd014e012402581170542310c0a381cb0b6200ec02f81dd00621aec354834f0686033c04187190b9e2c547aa8cdb067232a2040c08103aa45240a481d081ef2a841a1835106120c3c54480f7021107a602f804703b907460b0815b180e09d40e881e903e231ec0138cd483e32bc4067836e83d309d40e8816102b6334463e804506220ce428a8cdd013a30520eac08103aa052465641d599460e845508c070d6e1aa431287490efa09d45c4867b196102065508c070d6e020413a914903aa32b46588c71191a19ec13182811675075635b808104ea45240e8816102b607546688f2d18fa536c0228007067233720eac6bb0d6e020435491490b6209d45508c0703aa325c63f82810b1e098c59c41d58d761adc04086a9229216c45508c07299e19ec6378b8129b6165c08480ce83a3301c64f8cc51992533c63b41cd80be01240ee41c3975a328c64f84cf17f5058655086bb0d520d3c1a1835106120c3c07a810900be00ec0ee804b019e020c38c85cf0b5e2c546284109800e03b46178c4b187a310c5fb8bcf0072143c19c838f02c2042461341ab81da2f3a07ac0f501f22a24024406980d207c405441a99dfa3bec77f8f01066e3c0a0d3cefd1df63a3c77f82b31e050696253853a8307060c74a407989ba114c03c83c3161d068604395c508a60f0c58b40559e5a3d8479e82431eae3ddc0ae8054833700e41884199824e065e0a0805283273d5c7b483371e9502f63768bb104aa02f20c3c05f024e05120becf6b1eb23d346c78f6318be318c12a41759e7a19ec79f416d9ec2533c780414d84ba09a404c8d8481d3060411a835e818f066407485ac806f017c0538157086a00dc02580cf22c605d40b68245049200bc063814d038d05b68a9803789ba00dc0f18a8314ce2a04171827882b30f2c79d40d9813a15bc06c815900be091c6c741599b0e03646c28d7f048636046c780550e92094c6c640d99b0e06347ee8d8502b203ac6c68d7f1b02133430c81c70ae607bc6c88745085e2adc06c8ab082b336147ee80eb1afe090c6c08515099a13220abc05f0151054e02f8049089a02a2037d3af0ade01ba039c07303a9021e03981cc80a7021c0294125824a014a093c12700a505061188052810b021402940838106014a023c04700a5012602480528097012c029405f80be014a02dc05b000904fe1fd81d081c71e6c07141378df604da001c4a1000504be0b6853c8257129ca75411d84260b7a004c4a70011007e05f801e80b301641f6411184ce0032086c439040d01fe03f9092820f18fc14c41058a8a) (q (ReplayFast.packedGroup 6 0x3cd479981910ae63ce4192889f11421f844388444808b05bc25481bb144e0efc9b081df0b0e1f8c01880cf10ca3d5474c8c3f23e6040477f40438026005c7988c291e4e30947908045008635fc2b98f2900763c9412a8f228087010c79040459e420144021c1491e5a452413e8ef9299e3cba00ac1b504f608ea009c01300aa097404c804d0165004e0098055002a013c0228055002a010a027c055002a02ba012c0170aed004e009805504ba51e200ac05504ba423c012804f00b2015412e80130f3606d403681eb002a0e7a027c05900aa09743cd804f036a501a02cc05504ba423c012805504ba01748a980590f3601b49118013073d017602c879b00da004c40b839e80b31e6c02780150f36015412e915306ee019a027c04b00aa09748478050804b014402540138026015412e80250f36005c0da8069211e00c40528bd300be055c067804b014e00bc6c280b10432013c0cc808b0295013e00b81b518ea09643bd80c3020e0aa2009c05504ba0094847805100aa0974012908f009e01540098017037607e2009c03f00be029c012805504ba423c39d81bb002613341e291e10156083a029c05f014e012c0188053014604f4100823f03e5009600b805504ba1e6c01280990292006c023804d0ef6029c006948f0322090c07982631df63c045da8e8e808b02f40794025802e015412e80250e76016403f8d85012206b40e281fd008a133404d822300ba43ba04dc1cb0a1a1122048c01700fe361402c805504ba009439d8091039614346bd80450892379406d8076812301fc021805480ff015403f809100470374011821e8123015412e802500b2024439d81bb001a01d426683c728b22252048c09100a901fe02c805504ba00940e5850d00aa004c01f873b00aa06ec006844900eb005c03b81fe80b3013c02a4057802e329c6528bd917fa549c6504055802e015c3cd809b01720a0402a82850ef5015600b80bb000e1e6c02c80550f3602b41cf405581761e6c02c839f001a02ec3cd809d03460a0403f908301de01d414280170f36015406086871641030600b879b00aa05743a18f268173015c05c8051018102b602480cf0159030602f80a70ac203040ab40c3802e1a843558774817302cc00f805102a502ce00b879b0165026e00b879b0aee005c003879b002a07bc033838129b601440414057802e1e6c04d805100ae019c00a838100a60124059c0070aed015e05c80a700ae159c05d40ad8e360e241c3805280af005c3cd8577002e015c59b80c3151a026c05c80a700c63f74064873b015a02ca064c79b1666488c20140c3802e015c59b809b0172029c3cd80bb0aa2001c0d18063031a159459f80c316a61eb45a640c38742014402480c9017209dc05483f51656030c5168053023e420c2808b508167005c05981f8818701240188c6d024e039c06f8b51041a2cf427e8c3e8167081c0558c6701d5026e00b80b9014e015c3cd80990136011c026800d000e04a405981ef051e05e40f240b3966e02b61748b4c80af02cc1fb8017015a1e6c033801500ae0e0404d80510176014c02480068177005c14940b98036017c04c8050816702b43cd838300cd02b63cd80ad016602e436b80c315de2cc417180ba818702b405c86d701661e6c3d38aeb05ce02ee389800d019d02e63c0959b0f3e1e9c59a40b3815a1e6c84140adab3a0f4a036c12900b30c6c02c4025852e0094123405787de07ba028c0db00190106103810d1b8a09847c94017802e003406d805100823cf479a8017001a02b40ad9089229206140bd81831d2a030c77d8f21048602ec108831301a61ff43fd881b0fb202cc1e683c308fe3cca020c04100d603d400b80ad00620354052812300d204cc13b856f02a251bc036847f0b9a04148b04041802e003407180f50486005c00680ad00a203540529149030a01047a58ea11e5a106c783805702cd010600b80d5014a048c0568185229203d412180f901723a8c79780411e1103e600b800d01aa02948a4856f299e069a07bceff299e3d6207ac017001a02b40bd80da815b005c00680ad03b6038e84480da815b02b400b800d00a2036c84491490246106c2f381210c1a060ca5c8eff02363a3a056c0e3002e003406d9149012e01a4604801b288a02b41a4802d00e603ba071c017001a026c06dc0b50149035607680168197080c18a876a80f701ec10340bd84de06da058c04b0845027e62e8bd3186608a4632809f18a902be0dd8042815b02a4150824903ad028e0258196802f017c0538191048e15d42b78051002e3db47a08f771ef23d6c22b84a30c1a12cc0518243011a145c24b803b114649ec7a740a380a215d400b8f770512017c1238f790c1a3d040ab82330492094496c92671b223a941348463019e3dca00bc0cf00be029c2ba824700b215bc00b821b04660a840a8828f07d1005e028857500be091c02c803b02aa15bc058815f00d2055c1248251049e005c7a58f431e923d1c7a681e10b12533c3c18efd174e2e7c025824c802f15d401d815500b215bc00b8f551ea62e8c7ac40178aea016401d81550ade014405881370556057c02f8277014e055c0188017043200bc051815102861524a2080fd0205005e0aa8051008e012c0ce84530786104c00b40a380a201640aa80b1013200bc0ce801f002e02bc27484d116fd) (ReplayFast.packedGroup 6 0x182009c009000a004c012806d00210096012808c8027002401880e1005a02cc00981bb144e02a2018c025011a4524066402d800a01dc05e4025800a00b40238024805b002400280cf007603840598013005a0304019809702e60162016c005019e00ec059801304c2027c04d811d01450096004800d0132035c01240298322003200bc29d0011003e0038276801b001c0534009800a055a003c05f000b001c00280b5001a002409180b3001e0034003800500520234a6780a2801f00340038005229202d4004400d801a048c028400d800e15cc00682ab005a003c0038005005200c425386251e7205d479f8f330a1e13a430689ed0855003e2b9800d000e00b40149149000a00c425394e310d22184464886d002e098c108858f255e49f40078f4d245e3daa016c0292292001c00280f71e690036076806f1b0a001c00280290062129c6e08dbb1b8e143c274867b0c1a10ac15589ec800f003403580290c4a02d423f80a52292114cae28087078601e400394db253a07bc0168573054100260048038806300c403780ac806301c4018847f012101c60148625024600348a48071034100c62378005005202b40189149024601cca6780c2806311bc06d8004805300a40768149014900560188014802f005c0d44079802e01e201bc017006d03be00b81688117005c0454065802e019203bc01700ed03a600b81ce80e3005c03840e7802e04b2072c03114ed038e00b81b28027004c14440df802e4fe206ec031046d036600b84dc81ab005c0c440d3802e0632068c017188d03360098d90800f001c58440c9800e2daa063c01703fd030e00b8f628183005c0098de6817b004c00b900e8177005c7b040b9802e361a05bc01703f102ce0098f40815b005c79b40ab802e3f8a054c0131d49028e0098f78813f004c7b9409d800e0baa04dc0131e9d025e0098dd28123005c7a2408d80263c2a039c0171e0101b60098c6a80b3004c6fc403980263722019c0131be500a60768f3d006600a423f8573002e064c7b0403380263dda014c029001a048c8a480331ff23fcc33f81a08067005c003802922920034ae2823d01520a740198f6101e63c1c25082eb1062218c97e8f6e806700a400681231ede19fc7ba402980de371200ec02901e2491c43d401b809204940c34011806201b2003c0170066004401c8059014a0524a6d828127b6001c00e8099291e01a400d82430542029c1a4819100e602440468f5d176a3a72046c017011a145c04b8bb51ec23c041948f62812f3a8474783291d45024600b808d1e6e3cf474a8efb1e723cfc28a84a70c1a04ec10882630966204c4b1888280b300cc05a803980660044216803900b200ae0098081019e06ec015805f04ee029c0ab8031007602440278155144e025c0628c6b1ef23dcc7a7811d00da3c2a04bc0171d46459c26e8e9f2b623a5a048c017037600c4050861305fe583c2bb934b03f61da414a92d50b0e457c90c831907961edc0748147029e0ff418e94030226459c0634081802603147a04059806600e400880591e7a018e00b81bb02ae0a74067803b1e763cd479980e11e7e3a340728f390b0e57ec9c0808a80b300e4008802b02ae017c067803b00b203840274059802e00fc01981bb0022016403381c100c602440408f548123005c01f8033037601fc040d56901c205f203fcf6718a6313c12a8f4880cf11841b684cd1ea9016600b8a271eae3a842668081275e510c1b6404f802e01dc7b14039802600440158d911b02055c01980cf0076362c6c18039018a363201cc0171b0e00040708d8e8067004c00883a1086e216c3f980b68057011c9d0401f806609540f04011802e004c0088207051207e400f85730292083c075802b007e0ce4019401f802e0a2c00682070442007c075802b04e2033c2308194803f005c14581f904421d240068207008e01648a48099012e08bc0db825d02b605c2008c01f008609f402780db02924524008806700fe005c0098039060901fe0098f790ae63daa033c0131eee15cc7b44039a31e2314463886520c6538c1808243013a3d4a008c01700223dd47b18f59080e3c22008c01708ae12cc01c8f511eae3bfc28782cb0422004412b4039802e05b42878038809f005c009827d00863cdc7a08f3f0ae63cd479c850f009e019c79e8749231e04bc4638e9520c64a7429881a480cf0524027c0db003d00e601c819b0782112200fc04300be013c068801f00ba05bc123806700fe31746198c65007e19ec9d2407f80be091c0ab8031019e01b41e183cb02b23cf479f80cd1df501b6024805f0332079a033c01700be091c2168043009e007c02e816f011e063c03381e3019e027c02f80a70162055c0188237028229aa033c0170086013c00f808f031e01740b780d10271017600b805f00b9007e00b805f003e017603b82471ec5007e068801f1e7a36348a480cf007609f47838f6f1e9604747ba401f80be029c0ab805d008e026402c815304920bd400f405d979a2f446c080cf007603646c28d8b1b060bbc6c44059802e011c04b818b00ab017c0538157008e026404b8249028e071a027c043009a013c02f803b014e06440a48d811b0a03646c184a1099a3624563928d0649013e00b81491b0d013600b804500ee09f47b14045837605bc02280130952017c01d80a71e82))) (q (ReplayFast.packedGroup 5 0x2c0da85788017000401480130016056c00f801b003a003c20f8c3f0aae313200ec00100060024005801b02d6007c03281f71d1e3a8401380e11d45006e002805c801f004400b8007000a003c0098049062a02fc00d814501064c5400e401f815a000c0028001040e05bc0108f3c8017002c00f80030026001400082071e7a3bec79c803d0a1e00d4010c0631e41007e056800b8006000400f81df0fc62194005807320c202ea005c0010042007c0ef87df0046004c001800b0012115c7a98f57025603847ac40238002000c00981df0fca418c266939d27c63da42c78f028043000c00c80af003f00240028003003e008c0708075099a03cc004800500260004070807504de06f407d81b8803f0014003801f00ee091c063401f8002000c00984a5007e024c3f29063003e13349ce93e3037a163c10e401f8006000404a83ca802f06040084015826a004600280cf0032000c0008005002a03a40088041040e114c79e83c300c6000c00c81e301a62a1200ac00d001e001400480170032000c0088453002a004c0a8854b219a0764041803b01b2038c06a801f01c203bc2668abd14da0b6403d401f8002000c1e5836d099a039a008c00d00220454009c5730025004600a8009000a0034058801101ba022c0a8401580063d540108f570002003400380050096007c12e8287029a01a40da80b1040200540178141037d007e00080250b12007a012c009000a000401484ab0156328477a851511d2004475e4021802e00047aa8023004a12ac1de8021040e02ac7c78ef50d0a00f41098165013a41c404940258006008c7cd8fe90b1a0082011c0010006008a010c001003f037c1e54019811e0002005c0890003004c2b980190016001c00082471bd9000600180050032002c6f58dc1036202e401d80cf1b9e00046f44019801200140068007008e02641228055021e0a82005c0030052002405c800b1b8a129c103850f1b0a00641558dbb09d20c9444f80e11b8e0b4c33d89ec8033001401d400b800a02e46c2803b1b0600a4192889f1142218c438952908b5000e00281490006081c0568d81010201147904003800a004c067803b0006002c02780b701420724002802b009a010a005c013000a000c00c803b0ae6002c113801f041d002e00280130006011400580c51e49002e00b80290026002400280030376289c0678573029200ec266807f273e008443488611066220404e821300160c9477e841f00223a5a005c013001200142b98c4d1e06004474e4003800a004c067803b0ae60aac0a48d851b1636240758bcd17a202e46c184cd004201f400584a113da032423280030f82) (q (ReplayFast.packedGroup 2 0x2c02580cb01ca0dec0078639010a06d48a9802f04f6050c01b40018036000400980d08003000c000820704d232ba009c001002a0014009800f17f2006c005928f007e007413480530672081200ec0010006004c02d8cc68037001400c80130002000c00780cf00ae03445fc8a2700ce3012007c0070022) (ReplayFast.packedGroup 1 0xa002c0258001000e000c0cb40078012005c06e40038012001c008800d0006001400b80190002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39680 : (runProg 6 (evenMask 217) (s39680,get4 s39680 0) p39680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s39680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,Z7791,(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R Z4696 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1551,Z6210,Z1551,Z1551⟩,⟨(R u100 Z2687 100),Z7042,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3668,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u85 Z1129 85),Z5091,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6449,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2868,Z7165,Z2868,Z2868⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5359 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2233,(R (R Z6764 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3064,(R (R Z7405 u16 16) u80 80),Z3064,Z3064⟩⟩,⟨⟨Z715,Z4320,Z715,Z715⟩,⟨(R u91 Z1426 91),(R Z5803 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),(R (R (R Z6936 u16 16) u80 80) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,(R Z7505 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1015,Z4946,Z1015,Z1015⟩,⟨(R u91 Z1590 91),(R (R Z6303 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7070 u16 16) u80 80),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u8 Z308 8),Z3753,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1169 u21 21),Z5115,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1910 37),(R (R Z6544 u98 98) u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u121 Z2930 121),(R (R Z7199 u16 16) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z589,Z4080,Z589,Z589⟩,⟨Z1350,(R Z5413 u120 120),Z1350,Z1350⟩,⟨(R u101 Z2313 101),(R Z6799 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),(R (R (R Z7434 u16 16) u80 80) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z765,(R Z4408 u120 120),Z765,Z765⟩,⟨Z1500,(R Z5863 u120 120),Z1500,Z1500⟩,⟨Z2578,Z6958,Z2578,Z2578⟩,⟨Z3268,Z7561,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1040,Z5010,Z1040,Z1040⟩,⟨Z1641,(R (R Z6325 u16 16) u80 80),Z1641,Z1641⟩,⟨Z2788,Z7092,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z443 65),Z3810,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1189 85),Z5162,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2096 121),(R Z6638 u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,(R Z7253 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z644,Z4168,Z644,Z644⟩,⟨(R u27 Z1377 27),Z5494,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 Z2356 112),Z6882,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3172,(R (R (R Z7452 u16 16) u80 80) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z892,Z4496,Z892,Z892⟩,⟨Z1516,Z5993,Z1516,Z1516⟩,⟨Z2621,(R Z6996 u98 98),Z2621,Z2621⟩,⟨(R u112 Z3306 112),(R Z7670 u108 108),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z5067,Z1107,Z1107⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6342 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2830,(R Z7133 u98 98),Z2830,Z2830⟩⟩,⟨⟨Z488,Z3832,Z488,Z488⟩,⟨(R u8 Z1217 8),Z5265,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2168 u98 98),Z6696,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2978 121),(R (R Z7302 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z678,Z4252,Z678,Z678⟩,⟨Z1394,Z5661,Z1394,Z1394⟩,⟨(R u112 Z2412 112),(R Z6910 u108 108),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3195,(R (R Z7476 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z926,(R Z4608 u120 120),Z926,Z926⟩,⟨Z1535,Z6100,Z1535,Z1535⟩,⟨Z2656,Z7023,Z2656,Z2656⟩,⟨Z3373,(R Z7740 u98 98),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3437,Z7837,(R u1 Z7 1)⟩,⟨(R u91 Z980 91),(R Z4712 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1558 27),(R (R Z6234 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2695 u120 120),Z7047,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3716,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1133,Z5099,Z1133,Z1133⟩,⟨(R u37 Z1875 37),Z6476,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2877,Z7177,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5367,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2248 u36 36) u48 48),(R (R Z6782 u16 16) u80 80),(R (R Z2248 u36 36) u48 48),(R (R Z2248 u36 36) u48 48)⟩,⟨Z3073,(R (R Z7409 u16 16) u80 80),Z3073,Z3073⟩⟩,⟨⟨(R Z719 u80 80),Z4348,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1430 91),(R Z5812 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2553,(R (R Z6941 u16 16) u80 80),Z2553,Z2553⟩,⟨Z3234,Z7510,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z4957,Z1022,Z1022⟩,⟨(R u91 Z1597 91),(R (R Z6307 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2762,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3763,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1175 85),Z5132,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1914 37),(R Z6554 u98 98),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u121 Z2934 121),(R Z7205 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4108 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1354,Z5441,Z1354,Z1354⟩,⟨(R u101 Z2322 101),Z6825,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R (R Z7439 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4424,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1504,(R Z5871 u120 120),Z1504,Z1504⟩,⟨(R Z2588 u98 98),(R Z6975 u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3275,Z7640,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1072 85),Z5026,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1653 u80 80),(R (R Z6329 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7112,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨Z1201,Z5181,Z1201,Z1201⟩,⟨Z2112,(R Z6646 u108 108),Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z7262,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z654,Z4184,Z654,Z654⟩,⟨(R u91 Z1381 91),(R Z5503 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2367 112),Z6889,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3178,(R (R Z7457 u16 16) u80 80),Z3178,Z3178⟩⟩,⟨⟨Z901,Z4512,Z901,Z901⟩,⟨Z1520,Z6016,Z1520,Z1520⟩,⟨Z2639,(R Z7000 u98 98),Z2639,Z2639⟩,⟨Z3319,Z7676,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,Z5074,Z1111,Z1111⟩,⟨(R Z1735 u36 36),(R (R Z6346 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2847,Z7139,Z2847,Z2847⟩⟩,⟨⟨Z499,Z3841,Z499,Z499⟩,⟨(R u8 Z1221 8),Z5314,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2175,Z6719,Z2175,Z2175⟩,⟨(R u121 Z2982 121),(R (R Z7306 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z688,Z4264,Z688,Z688⟩,⟨(R u27 Z1398 27),Z5724,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,Z6916,Z2420,Z2420⟩,⟨Z3199,(R (R Z7480 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z931,Z4628,Z931,Z931⟩,⟨Z1539,(R (R Z6112 u16 16) u80 80),Z1539,Z1539⟩,⟨Z2665,Z7027,Z2665,Z2665⟩,⟨Z3380,(R (R Z7751 u98 98) u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3447,Z7843,(R u1 Z13 1)⟩,⟨Z1001,Z4728,Z1001,Z1001⟩,⟨(R u27 Z1565 27),(R Z6254 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2714 37),Z7052,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u8 Z261 8),Z3729,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1137,Z5106,Z1137,Z1137⟩,⟨(R u37 Z1880 37),Z6497,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2885 u40 40),(R (R Z7190 u16 16) u80 80),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u91 Z557 91),Z3886,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,(R Z5386 u120 120),Z1307,Z1307⟩,⟨(R u37 Z2281 37),(R (R Z6787 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3089,(R (R Z7425 u16 16) u80 80),Z3089,Z3089⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R Z1473 u21 21),(R Z5828 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2562,(R (R Z6945 u16 16) u80 80),Z2562,Z2562⟩,⟨Z3258,(R Z7525 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z1029,Z4980,Z1029,Z1029⟩,⟨(R Z1627 u16 16),(R (R (R Z6311 u16 16) u80 80) u98 98),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2771,(R (R Z7079 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z356 8),Z3783,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1180,Z5139,Z1180,Z1180⟩,⟨(R u37 Z1971 37),(R Z6562 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),Z7213,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4128,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1358,(R Z5460 u120 120),Z1358,Z1358⟩,⟨Z2339,(R Z6844 u98 98),Z2339,Z2339⟩,⟨(R u121 Z3143 121),(R (R Z7443 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z830,Z4452,Z830,Z830⟩,⟨Z1508,Z5942,Z1508,Z1508⟩,⟨(R Z2592 u98 98),Z6979,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R Z3289 u48 48),(R Z7648 u98 98),(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3603,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1083 85),Z5035,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1657 u80 80),(R (R Z6334 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2807,Z7116,Z2807,Z2807⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨(R u8 Z1207 8),(R Z5187 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2132,Z6662,Z2132,Z2132⟩,⟨(R u57 Z2954 57),Z7280,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4204,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1385 91),Z5507,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z6897,Z2382,Z2382⟩,⟨Z3183,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z908,Z4536,Z908,Z908⟩,⟨Z1527,(R (R Z6043 u16 16) u80 80),Z1527,Z1527⟩,⟨Z2645,Z7005,Z2645,Z2645⟩,⟨Z3339,Z7683,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨Z1115,Z5083,Z1115,Z1115⟩,⟨(R Z1786 u36 36),(R Z6362 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7154 u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,⟨Z1232,Z5328,Z1232,Z1232⟩,⟨Z2211,(R (R Z6733 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7343 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z697 u16 16),Z4284,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u27 Z1402 27),(R Z5747 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u112 Z2464 112),(R Z6922 u98 98),(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3203,(R (R Z7484 u16 16) u80 80),Z3203,Z3203⟩⟩,⟨⟨Z935,Z4640,Z935,Z935⟩,⟨Z1543,Z6154,Z1543,Z1543⟩,⟨(R Z2672 u36 36),Z7032,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3394,(R Z7756 u98 98),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1011,Z4922,Z1011,Z1011⟩,⟨(R u91 Z1580 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7059,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3747,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1141,(R Z5111 u120 120),Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z6528,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2918 57),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z574,Z4064,Z574,Z574⟩,⟨Z1331,Z5405,Z1331,Z1331⟩,⟨(R u101 Z2304 101),(R (R Z6791 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),(R (R Z7430 u16 16) u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z744,Z4388,Z744,Z744⟩,⟨Z1483,Z5854,Z1483,Z1483⟩,⟨Z2567,(R Z6952 u108 108),Z2567,Z2567⟩,⟨Z3263,(R Z7546 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1036,Z4989,Z1036,Z1036⟩,⟨(R Z1631 u16 16),(R (R Z6316 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2777,(R Z7085 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3793,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1184,Z5147,Z1184,Z1184⟩,⟨(R u57 Z2067 57),Z6585,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),(R Z7241 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z639,Z4144,Z639,Z639⟩,⟨(R u27 Z1369 27),Z5475,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2352 u48 48),(R Z6863 u108 108),(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨Z3155,(R (R (R Z7448 u16 16) u80 80) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4468,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1512,(R (R Z5972 u16 16) u80 80),Z1512,Z1512⟩,⟨Z2601,Z6988,Z2601,Z2601⟩,⟨Z3297,(R Z7653 u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5051 u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6338 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2817,Z7124,Z2817,Z2817⟩⟩,⟨⟨Z483,Z3826,Z483,Z483⟩,⟨(R u8 Z1213 8),Z5191,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2162,Z6672,Z2162,Z2162⟩,⟨(R u121 Z2974 121),(R (R (R Z7297 u16 16) u80 80) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4236,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1390 91),Z5596,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2406 u48 48),(R (R Z6902 u16 16) u80 80),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3188,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z918,Z4552,Z918,Z918⟩,⟨Z1531,(R Z6064 u98 98),Z1531,Z1531⟩,⟨Z2649,(R Z7018 u108 108),Z2649,Z2649⟩,⟨Z3355,(R Z7693 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z175,Z3661,Z175,Z175⟩,⟨(R u85 Z1125 85),Z5087,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u100 Z1801 100),Z6377,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2861,Z7161,Z2861,Z2861⟩⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,⟨(R (R Z1251 u72 72) u120 120),Z5338,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2220 u108 108),Z6753,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7400 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z705,Z4304,Z705,Z705⟩,⟨(R u91 Z1422 91),Z5751,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),Z6931,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3207,(R (R Z7488 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z954 27),(R Z4680 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1547,(R (R Z6176 u16 16) u80 80),Z1547,Z1547⟩,⟨Z2677,Z7036,Z2677,Z2677⟩,⟨Z3415,(R Z7766 u98 98),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R Z7820 u108 108),(R u1 Z4 1)⟩,⟨(R u91 Z973 91),Z4700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1552,Z6218,Z1552,Z1552⟩,⟨Z2688,(R Z7043 u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u100 Z183 100),Z3670,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u85 Z1130 85),Z5093,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6454 u98 98),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2870,Z7166,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5361,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2239,Z6767,Z2239,Z2239⟩,⟨Z3066,(R (R Z7406 u16 16) u80 80),Z3066,Z3066⟩⟩,⟨⟨Z716,Z4328,Z716,Z716⟩,⟨(R u91 Z1427 91),Z5804,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,Z7506,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z4947,Z1016,Z1016⟩,⟨(R u91 Z1591 91),(R (R Z6304 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7071 u16 16) u80 80),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z326,Z3754,Z326,Z326⟩,⟨(R Z1170 u21 21),Z5116,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1911 37),(R Z6546 u98 98),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u121 Z2931 121),(R (R Z7200 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z590 u16 16),Z4092,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1351,(R Z5414 u120 120),Z1351,Z1351⟩,⟨(R u101 Z2316 101),Z6800,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R (R Z7435 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4412,Z768,Z768⟩,⟨Z1501,(R Z5865 u120 120),Z1501,Z1501⟩,⟨Z2580,Z6971,Z2580,Z2580⟩,⟨Z3269,Z7564,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,Z5021,Z1041,Z1041⟩,⟨Z1643,(R (R Z6326 u16 16) u80 80),Z1643,Z1643⟩,⟨Z2797,(R Z7108 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z3811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1190 85),Z5163,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2102 121),(R Z6640 u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R Z7254 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,Z4172,Z645,Z645⟩,⟨(R u91 Z1378 91),(R Z5495 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2358 112),Z6884,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3173,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z894,(R Z4500 u120 120),Z894,Z894⟩,⟨Z1517,(R Z6002 u108 108),Z1517,Z1517⟩,⟨Z2624,(R Z6997 u98 98),Z2624,Z2624⟩,⟨(R u112 Z3309 112),Z7673,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R Z5069 u120 120),Z1108,Z1108⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6343 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2831,(R Z7134 u98 98),Z2831,Z2831⟩⟩,⟨⟨Z489,Z3833,Z489,Z489⟩,⟨(R u8 Z1218 8),(R Z5299 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6708,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7303 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,Z4255,Z679,Z679⟩,⟨(R u27 Z1395 27),(R Z5698 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u112 Z2414 112),Z6911,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3196,(R (R Z7477 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z927,Z4612,Z927,Z927⟩,⟨Z1536,(R (R Z6109 u16 16) u80 80),Z1536,Z1536⟩,⟨Z2658,Z7024,Z2658,Z2658⟩,⟨Z3375,(R (R Z7748 u98 98) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3441,Z7838,(R u1 Z8 1)⟩,⟨(R u91 Z982 91),(R Z4716 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1559 27),(R (R Z6236 u16 16) u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2700,Z7048,Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3725,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1134,Z5100,Z1134,Z1134⟩,⟨(R u37 Z1876 37),Z6488,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2880 u40 40),(R Z7178 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5370,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2249 u36 36) u48 48),(R (R (R Z6783 u16 16) u80 80) u98 98),(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨Z3074,(R (R Z7410 u16 16) u80 80),Z3074,Z3074⟩⟩,⟨⟨(R Z720 u80 80),Z4352,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1447,(R Z5813 u120 120),Z1447,Z1447⟩,⟨Z2554,(R (R Z6942 u16 16) u80 80),Z2554,Z2554⟩,⟨Z3239,(R Z7512 u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1026,Z4958,Z1026,Z1026⟩,⟨(R u91 Z1598 91),(R (R Z6308 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2764,(R (R Z7076 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3775,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1176 85),(R Z5134 u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1915 37),(R Z6556 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z2935 121),(R Z7208 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4112,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1355,Z5442,Z1355,Z1355⟩,⟨Z2325,Z6826,Z2325,Z2325⟩,⟨(R u121 Z3137 121),(R (R Z7440 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4428,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1505,Z5872,Z1505,Z1505⟩,⟨Z2589,Z6976,Z2589,Z2589⟩,⟨Z3277,(R Z7643 u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1077 85),Z5027,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1654,(R (R Z6330 u16 16) u80 80),Z1654,Z1654⟩,⟨(R Z2804 u102 102),Z7113,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨Z1202,Z5182,Z1202,Z1202⟩,⟨Z2117,(R Z6648 u108 108),Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R Z7272 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z656,Z4188,Z656,Z656⟩,⟨(R u91 Z1382 91),(R Z5504 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u112 Z2368 112),(R Z6894 u108 108),(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3180,(R (R Z7458 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨Z905,Z4520,Z905,Z905⟩,⟨Z1523,Z6028,Z1523,Z1523⟩,⟨Z2641,(R Z7002 u108 108),Z2641,Z2641⟩,⟨Z3321,Z7678,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,Z5077,Z1112,Z1112⟩,⟨(R Z1736 u36 36),(R (R Z6348 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2850,Z7140,Z2850,Z2850⟩⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,⟨Z1223,Z5316,Z1223,Z1223⟩,⟨Z2188,(R Z6724 u108 108),Z2188,Z2188⟩,⟨Z2998,Z7308,Z2998,Z2998⟩⟩,⟨⟨Z689,Z4268,Z689,Z689⟩,⟨(R u27 Z1399 27),(R Z5728 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,(R (R Z6917 u16 16) u80 80),Z2421,Z2421⟩,⟨Z3200,(R (R Z7481 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨Z932,Z4632,Z932,Z932⟩,⟨Z1540,(R Z6132 u98 98),Z1540,Z1540⟩,⟨(R Z2668 u36 36),Z7028,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3382,(R (R Z7752 u98 98) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,Z7849,(R u1 Z15 1)⟩,⟨Z1002,Z4732,Z1002,Z1002⟩,⟨(R u27 Z1566 27),(R Z6256 u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2729 101),(R (R Z7053 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z272,Z3742,Z272,Z272⟩,⟨Z1138,Z5107,Z1138,Z1138⟩,⟨(R u37 Z1883 37),Z6509,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2915 57),(R (R Z7191 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3891,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1324,Z5396,Z1324,Z1324⟩,⟨(R u37 Z2284 37),(R (R Z6788 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3099 u108 108),(R (R (R Z7427 u16 16) u80 80) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z737,Z4368,Z737,Z737⟩,⟨(R u85 Z1475 85),(R Z5832 u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2563,Z6947,Z2563,Z2563⟩,⟨Z3259,(R Z7528 u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z4982,Z1031,Z1031⟩,⟨Z1628,(R (R (R Z6312 u16 16) u80 80) u98 98),Z1628,Z1628⟩,⟨Z2774,(R (R Z7080 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z359 8),Z3784,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1181,(R Z5144 u120 120),Z1181,Z1181⟩,⟨(R u37 Z1972 37),(R Z6564 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R Z7231 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4132,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1362 27),Z5461,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2348,(R Z6847 u98 98),Z2348,Z2348⟩,⟨(R u121 Z3144 121),(R (R (R Z7444 u16 16) u80 80) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4456 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1509,Z5962,Z1509,Z1509⟩,⟨(R Z2593 u98 98),Z6980,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u112 Z3293 112),(R Z7649 u98 98),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5042,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1658 u80 80),(R (R Z6335 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2811,(R Z7118 u98 98),Z2811,Z2811⟩⟩,⟨⟨Z480,Z3822,Z480,Z480⟩,⟨Z1208,(R Z5188 u120 120),Z1208,Z1208⟩,⟨Z2135,Z6664,Z2135,Z2135⟩,⟨(R u57 Z2955 57),(R (R Z7293 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4212,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1387 91),Z5508,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,⟨Z3184,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z909,(R Z4540 u120 120),Z909,Z909⟩,⟨Z1528,(R (R Z6044 u16 16) u80 80),Z1528,Z1528⟩,⟨Z2646,Z7008,Z2646,Z2646⟩,⟨Z3341,Z7685,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨(R u85 Z1122 85),(R Z5084 u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1787 u36 36),(R Z6364 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7158,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,⟨Z1238,Z5331,Z1238,Z1238⟩,⟨Z2214,Z6746,Z2214,Z2214⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7347,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z702,Z4292,Z702,Z702⟩,⟨(R u27 Z1403 27),(R Z5748 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z6923,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3204,(R (R Z7485 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨Z936,Z4644,Z936,Z936⟩,⟨Z1544,Z6156,Z1544,Z1544⟩,⟨(R Z2673 u36 36),Z7033,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3395,(R Z7763 u98 98),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1012,Z4931,Z1012,Z1012⟩,⟨(R u91 Z1584 91),(R (R Z6296 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2738 101),(R Z7061 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3749,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1147,Z5112,Z1147,Z1147⟩,⟨(R u101 Z1899 101),(R Z6534 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2925 57),(R (R Z7196 u16 16) u80 80),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z580,Z4068,Z580,Z580⟩,⟨Z1344,(R Z5408 u120 120),Z1344,Z1344⟩,⟨(R u101 Z2307 101),(R (R Z6792 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3103 u108 108),(R (R Z7431 u16 16) u80 80),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z761,Z4392,Z761,Z761⟩,⟨(R u85 Z1487 85),(R Z5857 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2568,Z6953,Z2568,Z2568⟩,⟨Z3264,(R Z7549 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1037,Z5000,Z1037,Z1037⟩,⟨(R Z1632 u16 16),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2778,Z7089,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z411 1),Z3794,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1186 85),Z5157,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2076 57),Z6592,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),Z7242,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z640,Z4148,Z640,Z640⟩,⟨(R u27 Z1371 27),(R Z5477 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2353 u48 48),Z6870,(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨Z3158,(R (R (R Z7449 u16 16) u80 80) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z872 65),Z4472,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1513,Z5986,Z1513,Z1513⟩,⟨Z2606,(R Z6992 u98 98),Z2606,Z2606⟩,⟨(R u112 Z3300 112),Z7654,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5053 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6339 u16 16) u80 80),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2824,(R Z7128 u98 98),Z2824,Z2824⟩⟩,⟨⟨Z484,Z3828,Z484,Z484⟩,⟨Z1214,Z5192,Z1214,Z1214⟩,⟨(R (R Z2164 u98 98) u108 108),Z6674,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7298 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,(R Z4240 u120 120),Z671,Z671⟩,⟨(R u91 Z1391 91),Z5599,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2407 u48 48),Z6905,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3192,(R (R (R Z7473 u16 16) u80 80) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z920,Z4592,Z920,Z920⟩,⟨Z1532,Z6090,Z1532,Z1532⟩,⟨Z2651,(R Z7019 u108 108),Z2651,Z2651⟩,⟨Z3357,(R Z7695 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3663,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u85 Z1126 85),Z5088,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1811,Z6378,Z1811,Z1811⟩,⟨Z2863,Z7162,Z2863,Z2863⟩⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨(R (R Z1252 u72 72) u120 120),Z5339,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2221 u108 108),Z6758,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7401 u16 16) u80 80) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z706,Z4308,Z706,Z706⟩,⟨(R u91 Z1423 91),Z5752,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2499 57),(R (R Z6932 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3208,Z7501,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z964 91),Z4684,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1548,(R Z6194 u98 98),Z1548,Z1548⟩,⟨(R u100 Z2681 100),(R (R Z7038 u16 16) u80 80),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3417,(R Z7767 u98 98),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R Z7827 u108 108),(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u100 Z2689 100),Z7044,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3697,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u85 Z1131 85),Z5096,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6456 u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2872,Z7167,Z2872,Z2872⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5364,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2244 u36 36) u48 48),(R (R Z6779 u16 16) u80 80),(R (R Z2244 u36 36) u48 48),(R (R Z2244 u36 36) u48 48)⟩,⟨Z3069,(R (R Z7407 u16 16) u80 80),Z3069,Z3069⟩⟩,⟨⟨Z717,Z4336,Z717,Z717⟩,⟨(R u91 Z1428 91),(R Z5807 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2537,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2537,Z2537⟩,⟨Z3220,Z7507,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R Z4948 u120 120),Z1018,Z1018⟩,⟨(R u91 Z1592 91),(R (R Z6305 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2753,(R (R (R Z7072 u16 16) u80 80) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3755,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1172 u21 21),Z5118,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1912 37),(R Z6548 u98 98),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u121 Z2932 121),(R (R Z7201 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z593,Z4100,Z593,Z593⟩,⟨Z1352,Z5431,Z1352,Z1352⟩,⟨(R u101 Z2317 101),(R Z6819 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4416,Z770,Z770⟩,⟨Z1502,(R Z5869 u120 120),Z1502,Z1502⟩,⟨Z2582,(R Z6972 u98 98),Z2582,Z2582⟩,⟨Z3271,Z7565,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1069 85),Z5023,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1647,(R (R Z6327 u16 16) u80 80),Z1647,Z1647⟩,⟨(R (R Z2800 u102 102) u120 120),Z7109,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1193,Z5164,Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R Z6642 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),(R Z7255 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z647,(R Z4176 u120 120),Z647,Z647⟩,⟨(R u91 Z1379 91),Z5496,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2359 112),(R (R Z6886 u16 16) u80 80),(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3174,(R (R Z7455 u16 16) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z896,Z4504,Z896,Z896⟩,⟨Z1518,Z6005,Z1518,Z1518⟩,⟨Z2626,(R Z6998 u98 98),Z2626,Z2626⟩,⟨(R Z3312 u120 120),Z7674,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1109,Z5070,Z1109,Z1109⟩,⟨(R Z1733 u36 36),(R (R Z6344 u16 16) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2832,(R Z7136 u98 98),Z2832,Z2832⟩⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨Z1219,(R Z5307 u120 120),Z1219,Z1219⟩,⟨Z2170,Z6712,Z2170,Z2170⟩,⟨(R u121 Z2980 121),(R (R Z7304 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z680,Z4256,Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z5721 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2415 112),Z6913,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3197,(R (R Z7478 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z929,Z4616,Z929,Z929⟩,⟨Z1537,(R (R Z6110 u16 16) u80 80),Z1537,Z1537⟩,⟨Z2660,Z7025,Z2660,Z2660⟩,⟨Z3376,(R (R Z7749 u98 98) u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,Z7840,(R u1 Z9 1)⟩,⟨Z985,(R Z4720 u120 120),Z985,Z985⟩,⟨(R u27 Z1560 27),Z6237,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),Z7049,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3726,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1135,Z5101,Z1135,Z1135⟩,⟨(R u37 Z1878 37),(R Z6494 u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2881,Z7182,Z2881,Z2881⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5371,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R (R Z6784 u16 16) u80 80),Z2276,Z2276⟩,⟨Z3075,(R (R Z7423 u16 16) u80 80),Z3075,Z3075⟩⟩,⟨⟨(R Z721 u80 80),(R Z4356 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1469 u21 21),Z5816,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2557,(R (R Z6943 u16 16) u80 80),Z2557,Z2557⟩,⟨Z3245,Z7519,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,Z4965,Z1027,Z1027⟩,⟨Z1606,(R (R (R Z6309 u16 16) u80 80) u98 98),Z1606,Z1606⟩,⟨Z2766,(R (R Z7077 u16 16) u80 80),Z2766,Z2766⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3776,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1177 85),Z5135,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1969 37),(R Z6558 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2936 121),Z7209,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4116,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨Z2329,(R (R Z6841 u98 98) u108 108),Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R (R Z7441 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4440,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1506,(R (R Z5894 u16 16) u80 80),Z1506,Z1506⟩,⟨(R Z2590 u98 98),Z6977,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3279,(R (R Z7645 u98 98) u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1079 85),Z5028,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1655 u80 80),(R (R Z6332 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7114,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u8 Z1204 8),(R Z5183 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2128,(R Z6652 u108 108),Z2128,Z2128⟩,⟨(R u57 Z2952 57),(R Z7274 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z657,Z4192,Z657,Z657⟩,⟨(R u91 Z1383 91),(R Z5505 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u112 Z2371 112),Z6895,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3181,(R (R Z7459 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z906,Z4524,Z906,Z906⟩,⟨Z1524,(R (R Z6041 u16 16) u80 80),Z1524,Z1524⟩,⟨Z2642,Z7003,Z2642,Z2642⟩,⟨Z3326,Z7679,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1113,Z5079,Z1113,Z1113⟩,⟨Z1737,Z6357,Z1737,Z1737⟩,⟨(R (R Z2853 u103 103) u120 120),Z7141,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,⟨Z1228,Z5322,Z1228,Z1228⟩,⟨Z2193,Z6728,Z2193,Z2193⟩,⟨Z2999,(R Z7336 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z690,Z4272,Z690,Z690⟩,⟨(R u27 Z1400 27),Z5741,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2434 u103 103),Z6920,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3201,(R (R Z7482 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨Z933,(R Z4633 u120 120),Z933,Z933⟩,⟨Z1541,Z6148,Z1541,Z1541⟩,⟨(R Z2670 u36 36),Z7029,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3390,(R (R Z7753 u98 98) u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,Z4910,Z1005,Z1005⟩,⟨(R u27 Z1571 27),Z6282,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2732 101),Z7056,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3745,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1139,Z5109,Z1139,Z1139⟩,⟨(R u37 Z1885 37),Z6517,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2916 57),(R (R (R Z7192 u16 16) u80 80) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,⟨Z1329,Z5403,Z1329,Z1329⟩,⟨(R u37 Z2285 37),(R (R Z6789 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3100,(R (R Z7428 u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨Z739,Z4372,Z739,Z739⟩,⟨(R u85 Z1481 85),(R Z5834 u120 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2564,Z6948,Z2564,Z2564⟩,⟨Z3260,(R Z7529 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z4983,Z1032,Z1032⟩,⟨(R Z1629 u16 16),(R (R Z6313 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2775,(R (R Z7081 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z365 8),Z3786,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1182,Z5145,Z1182,Z1182⟩,⟨(R u37 Z1973 37),(R Z6568 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z7232,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,⟨(R u27 Z1363 27),Z5462,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2350 u48 48),Z6850,(R Z2350 u48 48),(R Z2350 u48 48)⟩,⟨(R u121 Z3149 121),(R (R (R (R Z7446 u16 16) u80 80) u98 98) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4460,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1510,(R (R Z5969 u16 16) u80 80),Z1510,Z1510⟩,⟨Z2594,(R Z6982 u98 98),Z2594,Z2594⟩,⟨Z3294,(R Z7650 u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5043 u120 120),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1659,(R (R Z6336 u16 16) u80 80),Z1659,Z1659⟩,⟨Z2813,Z7119,Z2813,Z2813⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨(R u8 Z1209 8),(R Z5189 u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2138,Z6666,Z2138,Z2138⟩,⟨(R u57 Z2956 57),(R (R Z7295 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4220,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1388 91),Z5560,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2403 u48 48),Z6900,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3186,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z911,Z4544,Z911,Z911⟩,⟨Z1529,Z6060,Z1529,Z1529⟩,⟨Z2647,(R Z7016 u108 108),Z2647,Z2647⟩,⟨Z3351,(R Z7688 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3649,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u85 Z1123 85),Z5085,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1788 u36 36),Z6365,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2858 u103 103),Z7159,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z508,Z3862,Z508,Z508⟩,⟨(R Z1248 u72 72),Z5334,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2217 u108 108),(R (R Z6749 u16 16) u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7355 u98 98) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z703,Z4296,Z703,Z703⟩,⟨(R u27 Z1404 27),(R Z5749 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R Z6925 u108 108),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3205,(R (R Z7486 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z941 27),Z4648,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1545,(R (R Z6173 u16 16) u80 80),Z1545,Z1545⟩,⟨Z2675,Z7034,Z2675,Z2675⟩,⟨Z3412,(R Z7764 u98 98),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,Z4941,Z1013,Z1013⟩,⟨(R u91 Z1585 91),(R (R Z6301 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2740 101),Z7063,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3750,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1148,Z5113,Z1148,Z1148⟩,⟨(R u101 Z1901 101),(R Z6536 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2926 57),(R (R Z7197 u16 16) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4072,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1345,Z5409,Z1345,Z1345⟩,⟨(R u101 Z2310 101),Z6794,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,(R (R Z7432 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z763,Z4400,Z763,Z763⟩,⟨(R u85 Z1493 85),(R Z5858 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2571,Z6955,Z2571,Z2571⟩,⟨Z3265,(R Z7550 u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,Z5003,Z1038,Z1038⟩,⟨Z1634,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1634,Z1634⟩,⟨Z2779,Z7090,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1187 85),Z5159,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2086,Z6600,Z2086,Z2086⟩,⟨(R u121 Z2944 121),(R (R Z7250 u98 98) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z642,Z4156,Z642,Z642⟩,⟨(R u27 Z1372 27),Z5480,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2354,Z6871,Z2354,Z2354⟩,⟨Z3160,(R (R (R Z7450 u16 16) u80 80) u98 98),Z3160,Z3160⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4480,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1514,Z5988,Z1514,Z1514⟩,⟨Z2613,(R (R Z6994 u98 98) u108 108),Z2613,Z2613⟩,⟨(R u112 Z3302 112),(R Z7667 u108 108),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z5055,Z1095,Z1095⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6340 u16 16) u80 80),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2827,(R (R Z7130 u98 98) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z485,Z3829,Z485,Z485⟩,⟨(R u8 Z1215 8),Z5194,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6678,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z676,Z4244,Z676,Z676⟩,⟨(R u91 Z1392 91),Z5606,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2409 112),Z6906,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3193,(R (R Z7474 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨Z922,Z4600,Z922,Z922⟩,⟨Z1533,Z6096,Z1533,Z1533⟩,⟨Z2652,(R Z7020 u108 108),Z2652,Z2652⟩,⟨Z3359,(R Z7696 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3665,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1127 85),Z5089,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1817 u103 103),Z6390,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2864,Z7163,Z2864,Z2864⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5350,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2226,Z6761,Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7402 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z707,Z4312,Z707,Z707⟩,⟨(R u91 Z1424 91),Z5790,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),(R (R Z6934 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,(R Z7502 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z967 91),Z4688,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1549,(R Z6196 u98 98),Z1549,Z1549⟩,⟨Z2682,Z7039,Z2682,Z2682⟩,⟨Z3418,Z7783,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3436,(R Z7831 u108 108),(R u1 Z6 1)⟩,⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1554 27),(R (R Z6233 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u100 Z2693 100),(R Z7046 u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z188 u72 72),Z3708,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1132,(R Z5098 u120 120),Z1132,Z1132⟩,⟨(R u37 Z1873 37),(R Z6468 u108 108),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2874,(R (R Z7173 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5365,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2245 u36 36) u48 48),(R (R Z6781 u16 16) u80 80),(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨Z3072,(R (R Z7408 u16 16) u80 80),Z3072,Z3072⟩⟩,⟨⟨(R Z718 u80 80),Z4340,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1429 91),(R Z5811 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,(R (R Z6940 u16 16) u80 80),Z2541,Z2541⟩,⟨Z3233,Z7509,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,Z4953,Z1021,Z1021⟩,⟨(R u91 Z1596 91),(R (R Z6306 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2760,(R (R Z7073 u16 16) u80 80),Z2760,Z2760⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3756,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1173,Z5127,Z1173,Z1173⟩,⟨(R u37 Z1913 37),(R Z6552 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2933 121),Z7203,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨(R u101 Z2320 101),Z6823,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R (R Z7438 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4420,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1503,(R Z5870 u120 120),Z1503,Z1503⟩,⟨Z2585,Z6973,Z2585,Z2585⟩,⟨Z3273,(R Z7633 u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),(R Z5025 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1650,(R (R Z6328 u16 16) u80 80),Z1650,Z1650⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7111 u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z455,Z3814,Z455,Z455⟩,⟨Z1199,Z5180,Z1199,Z1199⟩,⟨(R u121 Z2109 121),(R Z6644 u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z7259,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z648,Z4180,Z648,Z648⟩,⟨(R u91 Z1380 91),(R Z5499 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,Z6887,Z2361,Z2361⟩,⟨Z3175,(R (R Z7456 u16 16) u80 80),Z3175,Z3175⟩⟩,⟨⟨Z898,Z4508,Z898,Z898⟩,⟨Z1519,Z6014,Z1519,Z1519⟩,⟨Z2633,(R Z6999 u98 98),Z2633,Z2633⟩,⟨Z3317,Z7675,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1110,Z5073,Z1110,Z1110⟩,⟨(R Z1734 u36 36),(R (R Z6345 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2845,(R Z7138 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z498,Z3839,Z498,Z498⟩,⟨(R u8 Z1220 8),Z5310,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2171,(R (R Z6716 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u121 Z2981 121),(R (R Z7305 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z681,Z4260,Z681,Z681⟩,⟨(R u27 Z1397 27),Z5723,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u112 Z2418 112),Z6914,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3198,(R (R Z7479 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z930,Z4620,Z930,Z930⟩,⟨Z1538,(R (R Z6111 u16 16) u80 80),Z1538,Z1538⟩,⟨Z2662,Z7026,Z2662,Z2662⟩,⟨Z3378,(R (R Z7750 u98 98) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,Z7842,(R u1 Z10 1)⟩,⟨Z989,Z4724,Z989,Z989⟩,⟨(R u27 Z1564 27),Z6249,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2712 37),Z7051,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z247,Z3727,Z247,Z247⟩,⟨Z1136,Z5103,Z1136,Z1136⟩,⟨(R u37 Z1879 37),(R Z6496 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2884 u40 40),(R (R Z7188 u16 16) u80 80),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u91 Z555 91),Z3884,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5384,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3076,(R (R (R Z7424 u16 16) u80 80) u98 98),Z3076,Z3076⟩⟩,⟨⟨(R Z723 u80 80),Z4360,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1470,(R Z5824 u120 120),Z1470,Z1470⟩,⟨Z2560,(R (R Z6944 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3251,(R (R Z7524 u98 98) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3543,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1028,Z4970,Z1028,Z1028⟩,⟨Z1621,(R (R (R Z6310 u16 16) u80 80) u98 98),Z1621,Z1621⟩,⟨Z2768,(R (R Z7078 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z354 8),Z3780,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u85 Z1178 85),Z5136,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1970 37),(R Z6560 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2937 121),Z7212,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4120,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1357,Z5452,Z1357,Z1357⟩,⟨Z2335,(R Z6842 u98 98),Z2335,Z2335⟩,⟨(R u121 Z3142 121),(R (R Z7442 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4448,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1507,Z5910,Z1507,Z1507⟩,⟨(R Z2591 u98 98),Z6978,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3282,(R Z7646 u98 98),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1081 85),(R Z5032 u120 120),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z1656 u80 80),(R (R Z6333 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2806,Z7115,Z2806,Z2806⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨Z1206,Z5184,Z1206,Z1206⟩,⟨Z2130,Z6657,Z2130,Z2130⟩,⟨(R u57 Z2953 57),(R Z7275 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z660,Z4196,Z660,Z660⟩,⟨(R u91 Z1384 91),Z5506,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u102 102),Z6896,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3182,(R (R Z7460 u16 16) u80 80),Z3182,Z3182⟩⟩,⟨⟨Z907,Z4532,Z907,Z907⟩,⟨Z1525,(R (R Z6042 u16 16) u80 80),Z1525,Z1525⟩,⟨Z2644,Z7004,Z2644,Z2644⟩,⟨Z3337,Z7682,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z5082,Z1114,Z1114⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7152 u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,⟨Z1229,(R Z5323 u120 120),Z1229,Z1229⟩,⟨Z2207,Z6730,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7338,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z691,Z4280,Z691,Z691⟩,⟨(R u27 Z1401 27),(R Z5743 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u112 (R u104 Z2463 104) 112),Z6921,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3202,(R (R Z7483 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z934,(R Z4636 u120 120),Z934,Z934⟩,⟨Z1542,Z6152,Z1542,Z1542⟩,⟨(R Z2671 u36 36),Z7031,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3392,(R Z7755 u98 98),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1008,Z4912,Z1008,Z1008⟩,⟨(R u27 Z1572 27),(R (R Z6293 u16 16) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2734 101),(R Z7058 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3746,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨(R u37 Z1888 37),Z6526,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u57 Z2917 57),(R (R Z7193 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨Z1330,(R Z5404 u120 120),Z1330,Z1330⟩,⟨(R u37 Z2291 37),(R (R Z6790 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),(R (R Z7429 u16 16) u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z742,Z4380,Z742,Z742⟩,⟨(R u85 Z1482 85),(R Z5853 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2565,(R Z6949 u98 98),Z2565,Z2565⟩,⟨Z3262,Z7536,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1033,Z4988,Z1033,Z1033⟩,⟨(R Z1630 u16 16),(R (R Z6314 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2776,Z7083,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3787,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1183,Z5146,Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z6577,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R Z7238 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,Z4140,Z621,Z621⟩,⟨(R u27 Z1364 27),Z5463,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2351 u48 48),Z6853,(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨(R u121 Z3150 121),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4464,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1511,(R (R Z5970 u16 16) u80 80),Z1511,Z1511⟩,⟨Z2600,Z6986,Z2600,Z2600⟩,⟨(R u112 Z3296 112),(R Z7651 u98 98),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5047 u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6337 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2815,(R Z7121 u108 108),Z2815,Z2815⟩⟩,⟨⟨Z482,Z3824,Z482,Z482⟩,⟨(R u8 Z1211 8),Z5190,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2150,Z6668,Z2150,Z2150⟩,⟨(R u121 Z2973 121),(R (R Z7296 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4232,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1389 91),Z5587,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2404 u48 48),Z6901,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3187,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z914,Z4548,Z914,Z914⟩,⟨Z1530,(R Z6062 u98 98),Z1530,Z1530⟩,⟨Z2648,(R Z7017 u108 108),Z2648,Z2648⟩,⟨Z3352,(R Z7691 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3651,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1124 85),Z5086,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u100 Z1799 100),(R Z6374 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2860,Z7160,Z2860,Z2860⟩⟩,⟨⟨Z509,Z3863,Z509,Z509⟩,⟨(R (R Z1250 u72 72) u120 120),Z5337,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2219 u108 108),Z6752,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7399 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z704,(R Z4300 u120 120),Z704,Z704⟩,⟨(R u91 Z1421 91),Z5750,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u112 (R (R Z2484 u80 80) u108 108) 112),Z6926,(R u112 (R (R Z2484 u80 80) u108 108) 112),(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩,⟨Z3206,(R (R Z7487 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1546,(R (R Z6174 u16 16) u80 80),Z1546,Z1546⟩,⟨(R u100 Z2676 100),Z7035,(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3413,(R Z7765 u98 98),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1014,Z4943,Z1014,Z1014⟩,⟨(R u91 Z1586 91),(R (R Z6302 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7068 u16 16) u80 80),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z300,Z3752,Z300,Z300⟩,⟨Z1158,Z5114,Z1158,Z1158⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6542 u98 98) u108 108),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7198 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z588 u16 16),Z4076,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1347,(R Z5412 u120 120),Z1347,Z1347⟩,⟨(R u101 Z2311 101),(R Z6796 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),(R (R Z7433 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4404,Z764,Z764⟩,⟨Z1496,(R Z5859 u120 120),Z1496,Z1496⟩,⟨Z2574,Z6956,Z2574,Z2574⟩,⟨Z3266,Z7554,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1039,(R Z5008 u120 120),Z1039,Z1039⟩,⟨Z1636,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1636,Z1636⟩,⟨Z2784,Z7091,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1188 85),Z5160,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2093 121),(R Z6630 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R Z7251 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z643,Z4160,Z643,Z643⟩,⟨(R u27 Z1374 27),Z5487,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2355 u48 48),Z6878,(R Z2355 u48 48),(R Z2355 u48 48)⟩,⟨Z3166,(R (R (R Z7451 u16 16) u80 80) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z883,Z4492,Z883,Z883⟩,⟨Z1515,(R Z5992 u98 98),Z1515,Z1515⟩,⟨Z2616,(R Z6995 u98 98),Z2616,Z2616⟩,⟨Z3303,(R Z7669 u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,Z5059,Z1106,Z1106⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6341 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2829,(R Z7131 u98 98),Z2829,Z2829⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨Z1216,Z5202,Z1216,Z1216⟩,⟨(R (R Z2167 u98 98) u108 108),Z6680,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z677,Z4248,Z677,Z677⟩,⟨(R u91 Z1393 91),(R Z5643 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2411 112),(R Z6907 u98 98),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3194,(R (R Z7475 u16 16) u80 80),Z3194,Z3194⟩⟩,⟨⟨Z924,Z4604,Z924,Z924⟩,⟨Z1534,Z6098,Z1534,Z1534⟩,⟨Z2654,(R Z7021 u108 108),Z2654,Z2654⟩,⟨Z3372,(R Z7735 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z181,Z3666,Z181,Z181⟩,⟨(R u85 Z1128 85),Z5090,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6394,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2866,Z7164,Z2866,Z2866⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1254,Z5358,Z1254,Z1254⟩,⟨Z2227,Z6762,Z2227,Z2227⟩,⟨Z3052,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z714,Z4316,Z714,Z714⟩,⟨(R u91 Z1425 91),(R Z5792 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3210,Z7503,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z970 91),Z4692,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1550,(R Z6206 u108 108),Z1550,Z1550⟩,⟨(R u100 Z2683 100),Z7041,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3420,Z7784,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39680 ok39680)

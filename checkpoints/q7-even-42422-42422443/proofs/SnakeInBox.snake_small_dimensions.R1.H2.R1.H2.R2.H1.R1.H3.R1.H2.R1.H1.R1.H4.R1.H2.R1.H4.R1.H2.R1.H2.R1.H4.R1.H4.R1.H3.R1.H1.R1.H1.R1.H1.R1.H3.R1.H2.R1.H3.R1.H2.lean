import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s31814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 57349) (lf 57349)) (node (lf 1017911383462019235) (lf 8264952087519248678956) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1613893) (lf 1044912086343565324) (lf 1613893) (lf 1613893)) (lf 128108608659625)) (node (node (lf 122891) (lf 3359079) (lf 122891) (lf 122891)) (node (lf 90068884478223274941366282) (lf 1135017070146060352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184725470322766) (lf 8117414147233648443406) (lf 184725470322766) (lf 184725470322766)) (lf 70926084202577)) (node (node (lf 7895918115861830975622) (lf 9298023787849274884120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 9372063014101892137072) (lf 1515671) (lf 1515671)) (node (lf 53332555816989) (lf 8191345248612301635616) (lf 53332555816989) (lf 53332555816989)) (lf 8658034793)) (node (node (lf 990895282853224588) (lf 9298023790048298139676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557187765) (lf 630578717441228808) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564843680) (lf 127557308317776) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023611969))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 1080973873275338796) (lf 99517145063557) (lf 99517145063557)) (node (lf 117661167575174) (lf 7305793435686459179020) (lf 117661167575174) (lf 117661167575174)) (lf 7315742819)) (node (node (lf 10671480967) (lf 3252619) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 9372081002112122585152) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 10335109146) (lf 14430134419) (lf 14430134419)) (lf 1153054011731837136)) (node (node (lf 101165808427144) (lf 9150593950447406153752) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120705081) (lf 1112497969007476748) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 8117450188125295378468) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139654890217658)) (node (node (lf 122606352326811) (lf 8855446047466539712540) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971869) (lf 107761266884616) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425509) (lf 140753327095916) (lf 128108474425509) (lf 128108474425509)) (lf 141304358904001))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 9372080991117006307372) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249747592) (lf 8781587004781436207116) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13429788193594314358828)) (node (node (lf 114359947870348) (lf 131954818023491) (lf 114359947870348) (lf 114359947870348)) (node (lf 130854635823270) (lf 1117018065336205412) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376054855) (lf 8707800036183045177370) (lf 6376054855) (lf 6376054855)) (lf 1728691)) (node (node (lf 18143888236557) (lf 6641602571436743295004) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064422427) (lf 13154312260) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269340830) (lf 990899676335603754) (lf 123160269340830) (lf 123160269340830)) (lf 141304224522429)) (node (node (lf 18144022470681) (lf 900818892124225566) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 78074720927756) (lf 12953575583) (lf 12953575583)) (node (lf 57731273482311) (lf 8191345268403510935620) (lf 57731273482311) (lf 57731273482311)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 1135017069340753972) (lf 92919941079177) (lf 92919941079177)) (node (lf 1941645) (lf 90169483231246) (lf 1941645) (lf 1941645)) (lf 110621361578709332299202606)) (node (node (lf 10182981059645553180690) (lf 8264898033328603856920) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 93091568025198314593337380) (lf 9298239993616737894484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885273) (lf 120957017227296) (lf 8120885273) (lf 8120885273)) (lf 16980549845)) (node (node (lf 6241361933) (lf 8264952078723155656732) (lf 6241361933) (lf 6241361933)) (node (lf 33539064504365) (lf 16577822828) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838173) (lf 114362363281476) (lf 8657838173) (lf 8657838173)) (lf 141304358756543)) (node (node (lf 15100813471) (lf 1080973873006903336) (lf 15100813471) (lf 15100813471)) (node (lf 11806492703664571351072) (lf 8559982881516640485388) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 9076870067985174806694) (lf 9445732873716808532038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244303)))) (node (node (node (node (lf 548869) (lf 3375401) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 7084387488397454164012) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 107761535320076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136904835915945)) (node (node (lf 1206980094170578948) (lf 3178861) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538124898341) (lf 9298113881832055013440) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206729) (lf 7674737325460087685134) (lf 15101206729) (lf 15101206729)) (lf 70926084153425)) (node (node (lf 3825475609) (lf 1080973871933161496) (lf 3825475609) (lf 3825475609)) (node (lf 1466519) (lf 806221308240166920) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 9445732852826087604256) (lf 68725718556701) (lf 68725718556701)) (lf 136905641238713)) (node (node (lf 18144022421519) (lf 1026930676673052700) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 8781280757807751200776) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 122060555403356) (lf 15504007331) (lf 15504007331)) (lf 70926889525345))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 7896161321232462676012) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 8560172032700990390284) (lf 114912455614661) (lf 114912455614661)) (lf 8255266859)) (node (node (lf 9597722761) (lf 3473785) (lf 9597722761) (lf 9597722761)) (node (lf 129754989961356) (lf 1144030867007455316) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241820741) (lf 114359544709146) (lf 6241820741) (lf 6241820741)) (lf 2023669)) (node (node (lf 85232590831888008332066826) (lf 7822131141761518780444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 12013649934) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 13153894442) (lf 69825498701911) (lf 69825498701911)) (lf 70926889492541)) (node (node (lf 122606352326799) (lf 8486529180390187106332) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697948) (lf 122054918258696) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132901) (lf 8560181066288524214332) (lf 130307766132901) (lf 130307766132901)) (lf 141304224555201))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 8265096203806836424750) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 8707854071681992327180) (lf 647179) (lf 647179)) (lf 139104396091565)) (node (node (lf 188435) (lf 6346382606463792283672) (lf 188435) (lf 188435)) (node (lf 1466419) (lf 1144040762612105318) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 9445723842328297963546) (lf 118211661586583) (lf 118211661586583)) (lf 8121131109)) (node (node (lf 4093878299) (lf 7822194192156302082076) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 13959618640) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 1044956066809085994) (lf 1843297) (lf 1843297)) (lf 9445872513900345131196)) (node (node (lf 53328528793625) (lf 6641602578033813061672) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 8190993956846249820172) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 9445723865418042146884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178761))) (node (node (node (lf 1188972293469052932) (lf 3227993) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128105521160357) (lf 8855446060660679245876) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449747535) (lf 103363622961166) (lf 7449747535) (lf 7449747535)) (lf 140203773452463)) (node (node (lf 2080579607) (lf 7895981166252251250712) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 8855473106447699329120) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967193) (lf 130852622024736) (lf 8120967193) (lf 8120967193)) (lf 16443416757)) (node (node (lf 103914654638235) (lf 7084387479601361141788) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860077) (lf 1112497972765573188) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 129755526299716) (lf 70925010313249) (lf 70925010313249)) (lf 9445881521099733975230)) (node (node (lf 12953329821) (lf 8412724196293774934056) (lf 12953329821) (lf 12953329821)) (node (lf 141300197728441) (lf 7231844329804901122060) (lf 141300197728441) (lf 141300197728441)) (node (lf 57731273498665) (lf 8781641085360360095824) (lf 57731273498665) (lf 57731273498665)) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 900825490133614636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276696404100) (lf 122055186694156) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 136905372803273)) (node (node (lf 11610988677) (lf 3309933) (lf 11610988677) (lf 11610988677)) (node (lf 59927477723179) (lf 9150593972437638709312) (lf 59927477723179) (lf 59927477723179)) (node (lf 1974481) (lf 8707854072781503954958) (lf 1974481) (lf 1974481)) (lf 141303419363561)) (node (node (lf 2214797321) (lf 7896161310237346398232) (lf 2214797321) (lf 2214797321)) (node (lf 1368215) (lf 1071955126732570632) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 108862657576996) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153058410315284664)) (node (node (lf 34636696870927) (lf 1144024266984898588) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557138605) (lf 84671522357256) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971973) (lf 140752253354076) (lf 59930430971973) (lf 59930430971973)) (lf 70926620958785))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 8412724198492798189612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 7674737324360576057356) (lf 128106595147913) (lf 128106595147913)) (lf 68726792478821)) (node (node (lf 14026924169) (lf 3391869) (lf 14026924169) (lf 14026924169)) (node (lf 34637770743823) (lf 1144031966519083094) (lf 34637770743823) (lf 34637770743823)) (node (lf 6241820741) (lf 129752707727386) (lf 6241820741) (lf 6241820741)) (lf 2007219)) (node (node (lf 102814874558611) (lf 9371657643955939688476) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526441) (lf 936847139119169562) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 14898937898) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 114852675792889672658288700)) (node (node (lf 122606218076303) (lf 9150620974244193681436) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 140746616209416) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 8191246189211708604484) (lf 134706081079461) (lf 134706081079461)) (lf 9482770506747171569856))) (node (node (node (lf 10134560903) (lf 3260747) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 8264979113515059462196) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810641) (lf 9445732841830971326476) (lf 1810641) (lf 1810641)) (lf 15906676909)) (node (node (lf 14161240211) (lf 8264843990133075312664) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 1144050658216755320) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 10737762336) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566517)) (node (node (lf 51131384569883) (lf 9150359765465805717532) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 14764925020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 114361826410556) (lf 53332690051105) (lf 53332690051105)) (lf 9445872510601273245884)) (node (node (lf 10625756950164884652056) (lf 8412490009113151242280) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9371810785588751483038) (lf 5903651734897633214476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777063) (lf 8117504250012521594950) (lf 131407277777063) (lf 131407277777063)) (lf 3178765))) (node (node (node (lf 110512261111943) (lf 3244381) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 1080973874214862906) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302181903) (lf 120955809267726) (lf 5302181903) (lf 5302181903)) (lf 1144046262788341934)) (node (node (lf 10671562903) (lf 7084360455804573614104) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 9298276029010826690656) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956256280) (lf 8560136014899087638560) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 974951)) (node (node (lf 121508719730843) (lf 8855274910680699322396) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 1112503470458011718) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 120959567364166) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841393)) (node (node (lf 15100813465) (lf 8855464068462118993960) (lf 15100813465) (lf 15100813465)) (node (lf 1153027620231151800) (lf 9445453618654073847820) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642341) (lf 9445777915210640457808) (lf 66528037642341) (lf 66528037642341)) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 9298023798844391161900) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 140746884644876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8855486620552901755048)) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59926403915789) (lf 9298239982621621616704) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586579) (lf 7231844337501482516506) (lf 6107586579) (lf 6107586579)) (lf 132507057856721)) (node (node (lf 87971199107208) (lf 8265105198911463276568) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543157) (lf 9396215820) (lf 4362543157) (lf 4362543157)) (node (lf 123709890928797) (lf 127554355527716) (lf 123709890928797) (lf 123709890928797)) (lf 8389615675)) (node (node (lf 86441664369572614550765582) (lf 9298113862040845713436) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472877) (lf 90169080578056) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162274341) (lf 129757942218856) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002337))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 8855464070661142249516) (lf 3154452519) (lf 3154452519)) (node (lf 1044949476249747652) (lf 8117504218126684389388) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13429788193594314408036)) (node (node (lf 14027071629) (lf 3441023) (lf 14027071629) (lf 14027071629)) (node (lf 11142328850567594852390) (lf 1135030264822464608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134154714497220) (lf 7305793443383040573466) (lf 134154714497220) (lf 134154714497220)) (lf 2056403)) (node (node (lf 102265051635858) (lf 8412471988117571960860) (lf 102265051635858) (lf 102265051635858)) (node (lf 16711622825) (lf 1466410) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 17180917802) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719085)) (node (node (lf 8191210140627843104918) (lf 9372062967922403770396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 8560181037701221892104) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041039229092) (lf 8191291225207982391364) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 9298023803242437673012) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941701) (lf 8117261024846317568014) (lf 1941701) (lf 1941701)) (lf 62129856897071)) (node (node (lf 5704491027) (lf 6346391613663047041048) (lf 5704491027) (lf 5704491027)) (node (lf 1466515) (lf 8486511196778003169364) (lf 1466515) (lf 1466515)) (node (lf 8120885333) (lf 103364830920736) (lf 8120885333) (lf 8120885333)) (lf 16712114405)) (node (node (lf 33537319477261) (lf 8264925057125391384604) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026805) (lf 14899142750) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 129754989428796) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985967)) (node (node (lf 123705863954589) (lf 8265006128515753967656) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806492703664705601592) (lf 7305604284502109274124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143297191) (lf 8191345269503022563398) (lf 131407143297191) (lf 131407143297191)) (lf 3293453))) (node (node (node (lf 13490135177) (lf 3318163) (lf 13490135177) (lf 13490135177)) (node (lf 25841543503907) (lf 9298167921729048674362) (lf 25841543503907) (lf 25841543503907)) (node (lf 1712209) (lf 130851414065166) (lf 1712209) (lf 1712209)) (lf 70926084202605)) (node (node (lf 14429642899) (lf 9150395792063801491480) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 9150621013826612281444) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 8117504229121800667168) (lf 6241869851) (lf 6241869851)) (lf 2023655)) (node (node (lf 121508719730829) (lf 7822284264148849655836) (lf 121508719730829) (lf 121508719730829)) (node (lf 33538661785629) (lf 1071965574978715718) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 130855172161606) (lf 141302345474209) (lf 141302345474209)) (lf 70927023808609)) (node (node (lf 1335331) (lf 9150666016837537234984) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 9395585036) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 9445777921807710224476) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440927))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8412526040109193527340) (lf 1351717) (lf 1351717)) (node (lf 1459221260487139394) (lf 1062926485121482764) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 136905372803303)) (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 90068884532267570048622602) (lf 1144024269400817728) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513271053890756686) (lf 8117450176030667472910) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084186217)) (node (node (lf 1253401) (lf 954873082366558232) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 9372081028500401651824) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 8560280130087163756576) (lf 68725987057749) (lf 68725987057749)) (lf 8121032761)) (node (node (lf 1302559) (lf 9371810766343270563868) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 76974940848136) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214430625952) (lf 129756331606096) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926889590897))) (node (node (node (lf 89070240841860) (lf 3408183) (lf 89070240841860) (lf 89070240841860)) (node (lf 125906229469349) (lf 1117002670294368300) (lf 125906229469349) (lf 125906229469349)) (node (lf 126457260597382) (lf 7674728317161321299980) (lf 126457260597382) (lf 126457260597382)) (lf 8255283307)) (node (node (lf 11745222791) (lf 3408249) (lf 11745222791) (lf 11745222791)) (node (lf 130304812884109) (lf 1008922878186094676) (lf 130304812884109) (lf 130304812884109)) (node (lf 117661972979858) (lf 103364428267546) (lf 117661972979858) (lf 117661972979858)) (lf 1153054011731804368)) (node (node (lf 1269787) (lf 9298167903037351002136) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 936847138179645452) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 8707745998485074772004) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 88521357582479) (lf 9150593952646429409308) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905906333) (lf 108860778528776) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 7305793462074738245692) (lf 130307497681061) (lf 130307497681061)) (lf 141304358772929))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 11342766215) (lf 954873083842953262) (lf 11342766215) (lf 11342766215)) (node (lf 1044949476249731208) (lf 9445669791436188024844) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104396091621)) (node (node (lf 114359947870344) (lf 1080987063388209163) (lf 114359947870344) (lf 114359947870344)) (node (lf 130853629116558) (lf 1144039663100477540) (lf 130853629116558) (lf 130853629116558)) (node (lf 103367511432038389123694614) (lf 9445669799132769419290) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9224480056518695862450)) (node (node (lf 33537319477275) (lf 6862963500321660567580) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 13289021510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139653010940062) (lf 936857579513495594) (lf 139653010940062) (lf 139653010940062)) (lf 139104664527037)) (node (node (lf 35736342749213) (lf 1080973872335814686) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 7231763265011608305676) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616135) (lf 8560280149878373056580) (lf 61029942616135) (lf 61029942616135)) (lf 3326211))) (node (node (node (lf 1122313) (lf 3162451) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 1144024268595511348) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298741900) (lf 7231862345302922264590) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 140203907735783)) (node (node (lf 10182981059645284696068) (lf 7084324427007554584600) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 103916265447589) (lf 9372026969911710318676) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967253) (lf 122056528871456) (lf 8120967253) (lf 8120967253)) (lf 16980549813)) (node (node (lf 6241624093) (lf 8855247889082935050268) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 15973376110) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321697) (lf 120959433146436) (lf 6510321697) (lf 6510321697)) (lf 140204578824415)) (node (node (lf 123708011454623) (lf 1117002670025932840) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 9445426597056309575692) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908841) (lf 9445777909713082318918) (lf 1908841) (lf 1908841)) (lf 3260687)))) (node (node (node (node (lf 155655) (lf 3408169) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 900822191598682156) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295834821) (lf 108861046964236) (lf 14295834821) (lf 14295834821)) (lf 128108608430249)) (node (node (lf 1206988890263601156) (lf 3195245) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 24741897609229) (lf 9371900858127027437632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712329) (lf 8191246159524894654478) (lf 1712329) (lf 1712329)) (lf 132507192107241)) (node (node (lf 270361) (lf 1117002668952191000) (lf 270361) (lf 270361)) (node (lf 1564839) (lf 12013600776) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 11006197796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141303956185273)) (node (node (lf 34636831121423) (lf 1080973872201596956) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399599773) (lf 9445363544462503018504) (lf 103916399599773) (lf 103916399599773)) (node (lf 126459139874978) (lf 127558113624156) (lf 126459139874978) (lf 126459139874978)) (lf 70926889525313))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 8265096202707324796972) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 8707745985290935238668) (lf 128106595147973) (lf 128106595147973)) (lf 1941613)) (node (node (lf 10805698701) (lf 3539321) (lf 10805698701) (lf 10805698701)) (node (lf 1062952877763625100) (lf 1008923977697722454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 761941) (lf 120956614574106) (lf 761941) (lf 761941)) (lf 2056437)) (node (node (lf 85232590957989897477251082) (lf 7895918118056491204636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622761) (lf 891811142040076302) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 13288128554) (lf 53332690001951) (lf 53332690001951)) (lf 70926889361469)) (node (node (lf 122608365609119) (lf 8855464061865049227292) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 127552476479496) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705812644037) (lf 8560280145480326545468) (lf 134705812644037) (lf 134705812644037)) (lf 141303956250817))) (node (node (node (lf 1543626759) (lf 3162443) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 8855392014166615818286) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 8781641047976964751372) (lf 876635) (lf 876635)) (lf 16175177901)) (node (node (lf 221203) (lf 7084252369413516525592) (lf 221203) (lf 221203)) (node (lf 434227) (lf 1117024662405972080) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 9445732849527552720922) (lf 122609976533143) (lf 122609976533143)) (lf 8121131093)) (node (node (lf 6241361947) (lf 8264916049926136627228) (lf 6241361947) (lf 6241361947)) (node (lf 138001528610971) (lf 16577593424) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510338141) (lf 1153049056546455594) (lf 6510338141) (lf 6510338141)) (lf 9445872513900345000124)) (node (node (lf 53330676293663) (lf 900814494748737576) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 8707502790911056789516) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777123) (lf 8560289157077627813956) (lf 131407277777123) (lf 131407277777123)) (lf 3211529))) (node (node (node (lf 10268778631) (lf 3277145) (lf 10268778631) (lf 10268778631)) (node (lf 128104447385737) (lf 9298167918430513791028) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465167) (lf 107761669537806) (lf 5436465167) (lf 5436465167)) (lf 139654084813030)) (node (node (lf 5838675991) (lf 8264916047727113371672) (lf 5838675991) (lf 5838675991)) (node (lf 846777897163571364) (lf 9150666047623862812768) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549304248956272724) (lf 140748226822176) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9298276040562678857908)) (node (node (lf 121506840682651) (lf 900822190524940316) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860061) (lf 936856486645727300) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838161) (lf 130855037943876) (lf 8657838161) (lf 8657838161)) (lf 9408965512754617893054)) (node (node (lf 15100813469) (lf 8486511172588747358248) (lf 15100813469) (lf 15100813469)) (node (lf 141300197728417) (lf 7674566187574735667212) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642343) (lf 9445723872015111913552) (lf 66528037642343) (lf 66528037642343)) (lf 3227925)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 8265006130714777223212) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 132506789159081)) (node (node (lf 11611119757) (lf 3342701) (lf 11611119757) (lf 11611119757)) (node (lf 59926403964941) (lf 9298167925027583557696) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206729) (lf 8781641049076476379150) (lf 15101206729) (lf 15101206729)) (lf 132507192074449)) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023591) (lf 806222408020246540) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 114360215797796) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1121531563521933496)) (node (node (lf 52228882915343) (lf 8265096193911231774748) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 9445426594857286320136) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971941) (lf 127558247841886) (lf 59930430971941) (lf 59930430971941)) (lf 70926084087873))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 9150593961442522431532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 8117459182130410602508) (lf 128107132035269) (lf 128107132035269)) (lf 68726792478765)) (node (node (lf 14027071631) (lf 3416479) (lf 14027071631) (lf 14027071631)) (node (lf 61027123585067) (lf 1026943873765376096) (lf 61027123585067) (lf 61027123585067)) (node (lf 1098999269653364932) (lf 130852219371546) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056439)) (node (node (lf 837756402579759250) (lf 900812294920142876) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 12013797408) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 15570108458) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768237)) (node (node (lf 122606218043535) (lf 9150666010240467468316) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 7305757404690416893960) (lf 4362592315) (lf 4362592315)) (node (lf 130307497435301) (lf 8560181070686570725444) (lf 130307497435301) (lf 130307497435301)) (lf 9482770506746634698944))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 9297996781644673400884) (lf 31338833158153) (lf 31338833158153)) (node (lf 1941713) (lf 9445777877827245113356) (lf 1941713) (lf 1941713)) (lf 16980484269)) (node (node (lf 945853788618670227) (lf 8855139800492854706200) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 1144052857240010876) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 882793492458586144) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 7852564565)) (node (node (lf 2214830093) (lf 9297933718055750565916) (lf 2214830093) (lf 2214830093)) (node (lf 1126003273486450842) (lf 16577691740) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338129) (lf 120958896275516) (lf 6510338129) (lf 6510338129)) (lf 2089087)) (node (node (lf 10625756967207516209176) (lf 8855211866882985787432) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 84671790792716) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 8191291226307494019142) (lf 128108608413863) (lf 128108608413863)) (lf 3195149))) (node (node (node (lf 11342520453) (lf 3277149) (lf 11342520453) (lf 11342520453)) (node (lf 1044928033423917192) (lf 1135017069743407162) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449862223) (lf 122055320911886) (lf 7449862223) (lf 7449862223)) (lf 139654017630382)) (node (node (lf 10268893319) (lf 900818891721572376) (lf 10268893319) (lf 10268893319)) (node (lf 516153) (lf 9372063005305799114848) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 8117450185926272122912) (lf 6376104027) (lf 6376104027)) (lf 974935)) (node (node (lf 103914654638221) (lf 9150422815860589019164) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 1112510067527876678) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025212065) (lf 122059079008326) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841377)) (node (node (lf 123708011454617) (lf 9150611973642008690728) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231151776) (lf 90169349013516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129454227497) (lf 9445795929609149972560) (lf 62129454227497) (lf 62129454227497)) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 9371810775139363586092) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 7305757406889440149516) (lf 127008023060679) (lf 127008023060679)) (lf 9150634525732254580904)) (node (node (lf 9961593105863866925062) (lf 3482023) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59927477723149) (lf 9372026958916594040896) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 8117288053041151606810) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141303419347153)) (node (node (lf 101165808427158) (lf 9150548914451132366872) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825639449) (lf 16577036300) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 129753378816036) (lf 139103322218653) (lf 139103322218653)) (lf 17114833147)) (node (node (lf 88521357615255) (lf 8265105201110486532124) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472861) (lf 7231862342004387381256) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678076773038304280612) (lf 130857453863016) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 6912548903) (lf 9150666019036560490540) (lf 6912548903) (lf 6912548903)) (node (lf 936859236700815496) (lf 8191291194421656813580) (lf 936859236700815496) (lf 936859236700815496)) (lf 13429734148749317144620)) (node (node (lf 14027071625) (lf 3309953) (lf 14027071625) (lf 14027071625)) (node (lf 131403384938639) (lf 1144037464077221984) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 7674737332057157451802) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056371)) (node (node (lf 102265185853586) (lf 8486258964412544385052) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622809) (lf 12617932860) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 882808885621522474) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719037)) (node (node (lf 8191210140627843072142) (lf 9372080982320913285148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 8117504215927661133832) (lf 8523341855) (lf 8523341855)) (node (lf 9003056068993060733092) (lf 8560226106682844512324) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440740) (lf 954873084245606452) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1613965) (lf 87970459942926) (lf 1613965) (lf 1613965)) (lf 110621361578709332567834702)) (node (node (lf 5704687641) (lf 6641539518842936737816) (lf 5704687641) (lf 5704687641)) (node (lf 1482805) (lf 8855446078252865290324) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 107762877497376) (lf 5839167513) (lf 5839167513)) (lf 16712114389)) (node (node (lf 51129505521677) (lf 6862999529118679597084) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026797) (lf 16577708126) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689952801) (lf 130854501072956) (lf 53332689952801) (lf 53332689952801)) (lf 141304358985951)) (node (node (lf 10805829785) (lf 1008916278968844328) (lf 10805829785) (lf 10805829785)) (node (lf 96718788228421268288241696) (lf 7674539165976971395084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394278) (lf 8560280150977884684358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326221))) (node (node (node (lf 13490266249) (lf 3342687) (lf 13490266249) (lf 13490266249)) (node (lf 32438747504683) (lf 1008916280579457088) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 140747018862606) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946257)) (node (node (lf 10671546503) (lf 7084387477402337886232) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 9150666049822886068324) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 8191291205416773091360) (lf 6376087579) (lf 6376087579)) (lf 2023639)) (node (node (lf 990879889489084556) (lf 8265006121918684200988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810925) (lf 990906279244038224) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564942032) (lf 140750776959046) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023808577)) (node (node (lf 2885984291) (lf 6862999537914772619308) (lf 2885984291) (lf 2885984291)) (node (lf 581699) (lf 882782497342308364) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 8781713150650979549278) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 9150395803058917769260) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463387459588) (lf 1071933684510441484) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132506789404841)) (node (node (lf 352267) (lf 3506535) (lf 352267) (lf 352267)) (node (lf 90068884532266470469812234) (lf 8265096213702441074752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271053890756686) (lf 8707745986390446866446) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129722695761)) (node (node (lf 1677910025) (lf 963880281621315608) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 9372081032898448162936) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 8707854082677108604960) (lf 53332555767837) (lf 53332555767837)) (lf 113643749955258445950943288)) (node (node (lf 18144022454287) (lf 954873082634993692) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 7231754255613330292744) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040483) (lf 130855843250256) (lf 6913040483) (lf 6913040483)) (lf 70926889590881))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 1135017068803883052) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575462789254) (lf 8117450174931155845132) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315742763)) (node (node (lf 11745353871) (lf 3424633) (lf 11745353871) (lf 11745353871)) (node (lf 129754989961380) (lf 1080980472224153684) (lf 129754989961380) (lf 129754989961380)) (node (lf 1744981) (lf 107762474844186) (lf 1744981) (lf 1744981)) (lf 1153054011597586640)) (node (node (lf 17044376608787) (lf 6346391615862070296604) (lf 17044376608787) (lf 17044376608787)) (node (lf 8120639529) (lf 1071933684510515212) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034775) (lf 8117504231320823922724) (lf 53332690034775) (lf 53332690034775)) (lf 68727732019293)) (node (node (lf 122606352326807) (lf 9298167905236374257692) (lf 122606352326807) (lf 122606352326807)) (node (lf 7084401006900703232156) (lf 114358336749576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 125909316706469) (lf 8560172059089269456956) (lf 125909316706469) (lf 125909316706469)) (lf 141304224751841))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1080973873409556526) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 8191345237617185357836) (lf 745551) (lf 745551)) (lf 16175177957)) (node (node (lf 114359947853960) (lf 1080987063388209219) (lf 114359947853960) (lf 114359947853960)) (node (lf 130854635823246) (lf 1080990367828803686) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609976631495) (lf 8191345245313766752282) (lf 122609976631495) (lf 122609976631495)) (lf 2007157)) (node (node (lf 51129505521691) (lf 7084324429206577840156) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 13959299123) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621446814) (lf 990906273405468714) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 139104127525053)) (node (node (lf 53328528793629) (lf 1144024267119116318) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 7305550241306580729868) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 8707854102468317904964) (lf 57731273252903) (lf 57731273252903)) (lf 3547567))) (node (node (node (lf 1188963496369373188) (lf 3408215) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 8265096207105371308084) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 9529802766) (lf 5436465223) (lf 5436465223)) (lf 132507192058031)) (node (node (lf 10182981059645553131524) (lf 900814493674995736) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 134702859493557) (lf 9372081013107238862932) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510256153) (lf 127554087092256) (lf 6510256153) (lf 6510256153)) (lf 16443547861)) (node (node (lf 51131384569869) (lf 9150395794262824747036) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 17181335680) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 122058944790596) (lf 70925010313297) (lf 70925010313297)) (lf 140203773386943)) (node (node (lf 10805813401) (lf 1144024267790204968) (lf 10805813401) (lf 10805813401)) (node (lf 141300197744801) (lf 87970325725196) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243941) (lf 8191345275000580702288) (lf 62129454243941) (lf 62129454243941)) (lf 3326223)))) (node (node (node (node (lf 286727) (lf 3457321) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 8412553061706957799468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495621) (lf 114358605185036) (lf 13490495621) (lf 13490495621)) (lf 132506789388457)) (node (node (lf 1206988891270258698) (lf 3244397) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926403964965) (lf 8265105220901695832128) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079633) (lf 9445624756539425865742) (lf 16175079633) (lf 16175079633)) (lf 141303419363565)) (node (node (lf 204809) (lf 1135017067461705752) (lf 204809) (lf 204809)) (node (lf 1564823) (lf 882803942382665736) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 882795691481841700) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153058410315284712)) (node (node (lf 52229017165839) (lf 1117002669220626460) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021037) (lf 78074452492296) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 129757136912476) (lf 1876069) (lf 1876069)) (lf 70926621089889))) (node (node (node (lf 106501) (lf 3408193) (lf 106501) (lf 106501)) (node (lf 6641602578041397330052) (lf 9150539918246993887276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514274869385) (lf 8781532961585907662860) (lf 110514274869385) (lf 110514274869385)) (lf 62129722712165)) (node (node (lf 14026924173) (lf 3187075) (lf 14026924173) (lf 14026924173)) (node (lf 1433647) (lf 1080981571735781462) (lf 1433647) (lf 1433647)) (node (lf 696389) (lf 122056126218266) (lf 696389) (lf 696389)) (lf 2007267)) (node (node (lf 85232590957988797898440714) (lf 8264852999531353325596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 1071955127135223822) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 13959299114) (lf 69825498701855) (lf 69825498701855)) (lf 68726792364093)) (node (node (lf 87421577519247) (lf 9150611967044938924060) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298010295745849426076) (lf 129751499767816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705812644005) (lf 7674737355146901635140) (lf 134705812644005) (lf 134705812644005)) (lf 9482770506747171700960))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 7084387492795500675124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063621130) (lf 9445723834631716569100) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16980484325)) (node (node (lf 10403111059) (lf 900805697581842456) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1135039060915486832) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 9445777885523826507802) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131061)) (node (node (lf 33537051025421) (lf 8412490002516081475612) (lf 33537051025421) (lf 33537051025421)) (node (lf 855787295844221082) (lf 14764703795) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 107764756545596) (lf 53332690051153) (lf 53332690051153)) (lf 9445872513899808129212)) (node (node (lf 35736342732825) (lf 7822194198753371848744) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 8781289767206029213708) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 9445732872617296904260) (lf 128108608643271) (lf 128108608643271)) (lf 3227913))) (node (node (node (lf 11342520455) (lf 3178845) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160329) (lf 8265006138411358617658) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 108861181181966) (lf 6375989319) (lf 6375989319)) (lf 131957436235950)) (node (node (lf 5838725143) (lf 9150359763266782461976) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 9298240000213807661152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054145634328) (lf 7231970441589584003104) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 991351)) (node (node (lf 103914386186381) (lf 7822257242551085383708) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 1153029268759904324) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510223393) (lf 140750642741316) (lf 6510223393) (lf 6510223393)) (lf 2105473)) (node (node (lf 123708011454621) (lf 8855446054063609479208) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 8117288045344570212364) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243881) (lf 8560289163674697580624) (lf 62129454243881) (lf 62129454243881)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 8855301941074556616748) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027664488512300269574) (lf 129751768203276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9150666052579048063176)) (node (node (lf 1417357) (lf 3162479) (lf 1417357) (lf 1417357)) (node (lf 33538124849165) (lf 9371954901322555981888) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948553) (lf 87971265249306) (lf 16174948553) (lf 16174948553)) (lf 141303419363537)) (node (node (lf 101715631349897) (lf 8855392002071987912728) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 9395658764) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101305045) (lf 120957285662756) (lf 15101305045) (lf 15101305045)) (lf 1153058410315186360)) (node (node (lf 86441664369572614550798358) (lf 8412670146501176623132) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472885) (lf 87970057289736) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731139018789) (lf 129757271130206) (lf 57731139018789) (lf 57731139018789)) (lf 116061638510497148659695712))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 9298167914032467279916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 8560181039900245147660) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930661)) (node (node (lf 10805682313) (lf 3539325) (lf 10805682313) (lf 10805682313)) (node (lf 61026049810447) (lf 1080987069293920352) (lf 61026049810447) (lf 61026049810447)) (node (lf 120960574963908) (lf 8117414153830718210074) (lf 120960574963908) (lf 120960574963908)) (lf 2023603)) (node (node (lf 86871888846994) (lf 7822176177757792567324) (lf 86871888846994) (lf 86871888846994)) (node (lf 16711688377) (lf 12013830180) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 15838576682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768189)) (node (node (lf 122608365592719) (lf 9298239962830412316700) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 7674728314962298044424) (lf 4362592303) (lf 4362592303)) (node (lf 134705543946405) (lf 9445624786226239815748) (lf 134705543946405) (lf 134705543946405)) (lf 9482770504547611443392))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 900825490670485556) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712269) (lf 8781713105571002810380) (lf 1712269) (lf 1712269)) (lf 1135039063399366828)) (node (node (lf 1946361875) (lf 9150287705672744402968) (lf 1946361875) (lf 1946361875)) (node (lf 1532083) (lf 8265105231896812109908) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 990879885126090784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564533)) (node (node (lf 4093911069) (lf 9371720694350722990108) (lf 4093911069) (lf 4093911069)) (node (lf 1126004372998078618) (lf 14898937907) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 122058407919676) (lf 8657838175) (lf 8657838175)) (lf 70927023726687)) (node (node (lf 10805829789) (lf 9150359772062875484200) (lf 10805829789) (lf 10805829789)) (node (lf 70922862567457) (lf 6936669403027247153164) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143526599) (lf 8560226107782356140102) (lf 131407143526599) (lf 131407143526599)) (lf 3244301))) (node (node (node (lf 13490004101) (lf 3342685) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279962468488) (lf 1144024268998164538) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6375989263) (lf 127552879132686) (lf 6375989263) (lf 6375989263)) (lf 1974385)) (node (node (lf 14429659287) (lf 7822230218754297856024) (lf 14429659287) (lf 14429659287)) (node (lf 466983) (lf 9372081019704308629600) (lf 466983) (lf 466983)) (node (lf 6241869907) (lf 8707745996286051516448) (lf 6241869907) (lf 6241869907)) (lf 2040055)) (node (node (lf 121506840682637) (lf 9297996768450533867548) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 1112511167039520838) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490641) (lf 127556637229126) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841345)) (node (node (lf 15101075617) (lf 8855473075661373751336) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620231119008) (lf 7305649320498383061004) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500738601) (lf 8560289170271767347292) (lf 66527500738601) (lf 66527500738601)) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 1008916279237279788) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 8117414146134136815628) (lf 127008023044231) (lf 127008023044231)) (lf 9150666052578913616040)) (node (node (lf 9961593105864873598986) (lf 3391859) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103915460010125) (lf 9298276011418640646208) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 8560009910810986151962) (lf 14430150867) (lf 14430150867)) (lf 141303419314385)) (node (node (lf 101165338640520) (lf 8486511163792654336024) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639541) (lf 882803942651101196) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 130852890460196) (lf 139103053717661) (lf 139103053717661)) (lf 16980598971)) (node (node (lf 88521357615247) (lf 9371909845535072895004) (lf 88521357615247) (lf 88521357615247)) (node (lf 103915996946589) (lf 9127149576) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132963) (lf 140753058660456) (lf 130307766132963) (lf 130307766132963)) (lf 141304358969569))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 6912598055) (lf 9298276000423524368428) (lf 6912598055) (lf 6912598055)) (node (lf 8560226109437932765320) (lf 8560226075896518934540) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429788193594314407980)) (node (node (lf 87970460827784) (lf 1080958476085461003) (lf 87970460827784) (lf 87970460827784)) (node (lf 131404458745999) (lf 1035953272043389028) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283844) (lf 8117504225823265783834) (lf 134155184283844) (lf 134155184283844)) (lf 1859795)) (node (node (lf 1286173) (lf 8855193845887406506012) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 13153894451) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 891820483057057834) (lf 140202699579551) (lf 140202699579551)) (lf 141304224653533)) (node (node (lf 8191210140077751713934) (lf 8264898036627138740254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 9445777875628221857800) (lf 12953575611) (lf 12953575611)) (node (lf 9003074083391570215076) (lf 8781587035567761784900) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 3260753) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826474012186542088) (lf 1008916279774150708) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1941725) (lf 7231844330904412749838) (lf 1941725) (lf 1941725)) (lf 110620845065368920025317422)) (node (node (lf 5704687645) (lf 6346436649659320827928) (lf 5704687645) (lf 5704687645)) (node (lf 3825639461) (lf 9150593983432754987092) (lf 3825639461) (lf 3825639461)) (node (lf 8120967255) (lf 108862389141536) (lf 8120967255) (lf 8120967255)) (lf 16712114357)) (node (node (lf 51131384602653) (lf 7084360458003596869660) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026781) (lf 15570722920) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329633) (lf 140750105870396) (lf 70925010329633) (lf 70925010329633)) (lf 141304358887647)) (node (node (lf 106113677910169) (lf 1026930677478359080) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806492703664705601568) (lf 8117261023746805940236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076843046387410583718) (lf 9445723866517553774662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162383))) (node (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 58827026554915) (lf 1080973874617516096) (lf 58827026554915) (lf 58827026554915)) (node (lf 1513271053890756686) (lf 7231970431693979353102) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084202601)) (node (node (lf 14429708439) (lf 8264979098121896673304) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 9150666050922397696102) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 8560226086891635212320) (lf 1810525) (lf 1810525)) (lf 2039929)) (node (node (lf 8117414157133615939724) (lf 8855301932278463594524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 1062963873282097232) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 120960238452816) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023743073)) (node (node (lf 11208532131) (lf 7084360466799689891884) (lf 11208532131) (lf 11208532131)) (node (lf 680003) (lf 936825693676060684) (lf 680003) (lf 680003)) (lf 132506789404901) (lf 3211553))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 9297969755648862617644) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221259480481796) (lf 103363488743436) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 136904835915977)) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8855392024062220468288) (lf 1417261) (lf 1417261)) (node (lf 184725470445649) (lf 8781532962685419290638) (lf 184725470445649) (lf 184725470445649)) (lf 70926084186193)) (node (node (lf 2214797321) (lf 1008916277895102488) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 1466487) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 9445723845626832846880) (lf 68725987057693) (lf 68725987057693)) (lf 141303956283625)) (node (node (lf 52229017165851) (lf 1008916278163537948) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399665309) (lf 8117197971152999383048) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 140751448047696) (lf 15504023779) (lf 15504023779)) (lf 70926889590849))) (node (node (node (lf 73733) (lf 3522875) (lf 73733) (lf 73733)) (node (lf 99517413499013) (lf 1144024268058640428) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200121478) (lf 8191237151226128269324) (lf 126458200121478) (lf 126458200121478)) (lf 7449960491)) (node (node (lf 95668115988614) (lf 3449251) (lf 95668115988614) (lf 95668115988614)) (node (lf 129753983254668) (lf 1135023667752697940) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995625029) (lf 108861986488346) (lf 51132995625029) (lf 51132995625029)) (lf 111830139851395718072385586)) (node (node (lf 50031738724379) (lf 7084261378811794538524) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639513) (lf 1071933685114978316) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034719) (lf 12616957994) (lf 53332690034719) (lf 53332690034719)) (lf 70926889492573)) (node (node (lf 105014166282383) (lf 9371954881531346681884) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697964) (lf 120955406614536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081112293) (lf 8117459208518689669180) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751809))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 15503515811) (lf 1144024268192858158) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 8560280119092047478796) (lf 876623) (lf 876623)) (lf 16980517101)) (node (node (lf 1204243) (lf 5829873772398985314328) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 1117019164847833190) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631447) (lf 8560280126788628873242) (lf 122609976631447) (lf 122609976631447)) (lf 8389599349)) (node (node (lf 1946378253) (lf 900814493943431196) (lf 1946378253) (lf 1946378253)) (node (lf 138001528627387) (lf 13960110160) (lf 138001528627387) (lf 138001528627387)) (node (lf 139652943757470) (lf 999920069864292394) (lf 139652943757470) (lf 139652943757470)) (lf 9445872513900345131228)) (node (node (lf 35736342749209) (lf 8855446048566051340318) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 8117206980551277395980) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 8781641078763290329156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3383707))) (node (node (node (lf 1188972292462395396) (lf 3211609) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101716168319113) (lf 8486511179185817124916) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 882783596853936142) (lf 6376005711) (lf 6376005711)) (lf 140203907735727)) (node (node (lf 10182981059645553180676) (lf 7822194189957278826520) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 134702591025317) (lf 9150593984532266614870) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120868889) (lf 129753110380576) (lf 8120868889) (lf 8120868889)) (lf 16443547829)) (node (node (lf 88521223397517) (lf 9297969746852769595420) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064438813) (lf 891820490371940420) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555735073) (lf 127556503011396) (lf 53332555735073) (lf 53332555735073)) (lf 9445881521099734106302)) (node (node (lf 123705863938201) (lf 8265096200508301541416) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171361) (lf 6936696424625011425292) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 8560280156475442823248) (lf 66527500755045) (lf 66527500755045)) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3522857) (lf 548871) (lf 548871)) (node (lf 88255274414891845003001860) (lf 9297996777246626889772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 120955675049996) (lf 125908377215173) (lf 125908377215173)) (lf 136904835899561)) (node (node (lf 9887652997285959254020) (lf 3260781) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 8855446067257749012544) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843409) (lf 8191345238716696985614) (lf 1843409) (lf 1843409)) (lf 132507192107217)) (node (node (lf 31338296188937) (lf 1144024266716463128) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023615) (lf 936847137911209992) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 107763145932836) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445854497302812360888)) (node (node (lf 17044242358287) (lf 1135017067730141212) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021021) (lf 8707502788712033533960) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520101) (lf 130856648556636) (lf 59930162520101) (lf 59930162520101)) (lf 70926621089857))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 9150548925446248644652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614601) (lf 9445615748240659480588) (lf 114912455614601) (lf 114912455614601)) (lf 68727060930667)) (node (node (lf 10805698697) (lf 3219847) (lf 10805698697) (lf 10805698697)) (node (lf 25841409253391) (lf 1117010368754810966) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 127553684439066) (lf 64327672045637) (lf 64327672045637)) (lf 2007251)) (node (node (lf 102815008792731) (lf 9150296715071022415900) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 12013748250) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 14764703786) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658419772)) (node (node (lf 105014032031887) (lf 8855473069064303984668) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808193998979228) (lf 130851011411976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108474179749) (lf 8117459212916736180292) (lf 128108474179749) (lf 128108474179749)) (lf 9482770506747171700928))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 900822192135553076) (lf 1384489) (lf 1384489)) (node (lf 1712325) (lf 8560289126291302236172) (lf 1712325) (lf 1712325)) (lf 139104127590573)) (node (node (lf 14161207443) (lf 7822122132363240767512) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 1144046260170244208) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 90170691190816) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566565)) (node (node (lf 51129237069837) (lf 8855211860285916020764) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004373065261234) (lf 14765416540) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 108864268189756) (lf 70925010329693) (lf 70925010329693)) (lf 9335178535360133824700)) (node (node (lf 53330676293661) (lf 8264916056523206393896) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 9445372553860781031436) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 9445777908613570691140) (lf 131407277777095) (lf 131407277777095)) (lf 3326217))) (node (node (node (lf 13490004103) (lf 3195229) (lf 13490004103) (lf 13490004103)) (node (lf 828755251310133384) (lf 9298023806540972556346) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731143) (lf 114358739402766) (lf 7449731143) (lf 7449731143)) (lf 139654084812974)) (node (node (lf 10268893331) (lf 8264925054926368129048) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520925874) (lf 9372026976508780085344) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12691900407449786155032) (lf 8117414157129253093408) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1040503)) (node (node (lf 121506572230797) (lf 8264979100320919928860) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 936857586157355078) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010214945) (lf 114362497499206) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841401)) (node (node (lf 12953329817) (lf 8486529186987256873000) (lf 12953329817) (lf 12953329817)) (node (lf 869299194305118368) (lf 8560009903114404757516) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500754985) (lf 9445732879214366670928) (lf 66527500754985) (lf 66527500754985)) (lf 3326229)))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 1106053) (lf 1106053)) (node (lf 125905424130211) (lf 9150449846254446313516) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736546106338197510) (lf 130851279847436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9150666052579048063144)) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 9150666030031676768320) (lf 59927477723173) (lf 59927477723173)) (node (lf 16175079633) (lf 6936696432321592819738) (lf 16175079633) (lf 16175079633)) (lf 141303419347177)) (node (node (lf 828750302635278472) (lf 9150539907251877609496) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515577) (lf 12013633548) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 122056797306916) (lf 139103322218709) (lf 139103322218709)) (lf 8523849851)) (node (node (lf 86441664369572614550798350) (lf 9150539909450900865052) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115557073053) (lf 7674566185375712411656) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 130856782774366) (lf 64328745918501) (lf 64328745918501)) (lf 141304359002361))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855876) (lf 9371954890327439704108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107132035209) (lf 9445624755439914237964) (lf 128107132035209) (lf 128107132035209)) (lf 62129722662957)) (node (node (lf 14026907785) (lf 3383707) (lf 14026907785) (lf 14026907785)) (node (lf 61026049777679) (lf 1117015866312949856) (lf 61026049777679) (lf 61026049777679)) (node (lf 134155184283858) (lf 8560136011600552755226) (lf 134155184283858) (lf 134155184283858)) (lf 2056419)) (node (node (lf 102265185861787) (lf 8264898035527627112476) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416524441) (lf 417834) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 15972810794) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139105067180221)) (node (node (lf 7010483411371519295630) (lf 9298275991627431346204) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 8707745983091911983112) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041039229124) (lf 8117504248913009967172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482761497348356702400))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 8265006135112823734324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1810629) (lf 7231817309306648477710) (lf 1810629) (lf 1810629)) (lf 1957999)) (node (node (lf 5704458259) (lf 9297861658262689251352) (lf 5704458259) (lf 5704458259)) (node (lf 1466531) (lf 9150548947436481200212) (lf 1466531) (lf 1466531)) (node (lf 6510272597) (lf 1044923081459843104) (lf 6510272597) (lf 6510272597)) (lf 16980582645)) (node (node (lf 6241394717) (lf 7822203199355556839452) (lf 6241394717) (lf 6241394717)) (node (lf 1548349) (lf 14899634270) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 127555966140476) (lf 6510338081) (lf 6510338081)) (lf 115457138711704186634616894)) (node (node (lf 106113677910173) (lf 8264952085320225423400) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806208975238779568160) (lf 7231817308207136849932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 127008828350631) (lf 9445669823322025230406) (lf 127008828350631) (lf 127008828350631)) (lf 3260685))) (node (node (node (lf 11342651529) (lf 3162463) (lf 11342651529) (lf 11342651529)) (node (lf 1044936279962452104) (lf 8265096210403906191418) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449731087) (lf 129751902421006) (lf 7449731087) (lf 7449731087)) (lf 62129856946281)) (node (node (lf 10671546515) (lf 7896017195049270280216) (lf 10671546515) (lf 10671546515)) (node (lf 516135) (lf 8855473108646722584676) (lf 516135) (lf 516135)) (node (lf 8255152219) (lf 7674737335355692335136) (lf 8255152219) (lf 8255152219)) (lf 2089207)) (node (node (lf 121508719763613) (lf 900825489059872796) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 1112516664597741638) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490593) (lf 129755660517446) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808625)) (node (node (lf 8265006124671624773784) (lf 9150620980841263448104) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620096901280) (lf 7674584201973245181964) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 66528037642281) (lf 9445732885811436437596) (lf 66528037642281) (lf 66528037642281)) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 1026930677746794540) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200129735) (lf 8560136003903971360780) (lf 126458200129735) (lf 126458200129735)) (lf 7449976939)) (node (node (lf 81605370723245044522893318) (lf 3539315) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812884133) (lf 9372062987713613070400) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 90170288537626) (lf 14295916691) (lf 14295916691)) (lf 1085498367919587536)) (node (node (lf 828750302635278472) (lf 8855446045267516456984) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 891811141905858572) (lf 4362543145) (lf 4362543145)) (node (lf 16980353181) (lf 7231970443788607258660) (lf 16980353181) (lf 16980353181)) (lf 17114816699)) (node (node (lf 105014166282395) (lf 8412724189696705167388) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 103363220307976) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108474425541) (lf 130857722298476) (lf 128108474425541) (lf 128108474425541)) (lf 141304358969537))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 9372062976718496792620) (lf 11342766243) (lf 11342766243)) (node (lf 1044945627757707400) (lf 8707800028486463782924) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13429788191944845590572)) (node (node (lf 114358739894408) (lf 1080958476085649452) (lf 114358739894408) (lf 114358739894408)) (node (lf 104465350049934) (lf 1080989268317175908) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 8560226083593100328986) (lf 1761367) (lf 1761367)) (lf 1859763)) (node (node (lf 2214830107) (lf 9150341751067296202780) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 13154803780) (lf 1531963) (lf 1531963)) (node (lf 139653010940118) (lf 936856480001851434) (lf 139653010940118) (lf 139653010940118)) (lf 141304224653501)) (node (node (lf 1318945) (lf 900814494077648926) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 6051171644292049518604) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 9445669822222513602628) (lf 1892455) (lf 1892455)) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3293521) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 1080973873812209716) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1810573) (lf 8117288046444081840142) (lf 1810573) (lf 1810573)) (lf 110621361578709332567638062)) (node (node (lf 10182981046451145162756) (lf 900812294651707416) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4094074917) (lf 9298167936022699835476) (lf 4094074917) (lf 4094074917)) (node (lf 6510272537) (lf 114359947362336) (lf 6510272537) (lf 6510272537)) (lf 16980549861)) (node (node (lf 4093878285) (lf 900818891990007836) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 15839158380) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 108864805060676) (lf 6510321745) (lf 6510321745)) (lf 141304358887615)) (node (node (lf 12953329823) (lf 1035937876733116456) (lf 12953329823) (lf 12953329823)) (node (lf 11806492703664705568800) (lf 8191048000041778364428) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 8560289158177139441734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211535))) (node (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1117002671636545600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 184724396580942) (lf 7305757407988951777294) (lf 184724396580942) (lf 184724396580942)) (lf 62129856913489)) (node (node (lf 14429642887) (lf 8265006119719660945432) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 9298276037806919712880) (lf 1515687) (lf 1515687)) (node (lf 68725987057755) (lf 9445669802431304302624) (lf 68725987057755) (lf 68725987057755)) (lf 8121131113)) (node (node (lf 990895282651873420) (lf 9150449837458353291292) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570745373) (lf 6051162634893771505672) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397716005126304) (lf 122059750096976) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023743041)) (node (node (lf 15235063971) (lf 900818893063749676) (lf 15235063971) (lf 15235063971)) (node (lf 811075) (lf 990868890009813004) (lf 811075) (lf 811075)) (lf 136904835916005) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p31814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11142a4847908c613f464c8c87190a31f43ae856d0536150c62e81830342315c0a6808d0fa222b43f8812b0682319a64ccf0908d2152464c85430eba35aa64ccdc71e063c2478e8449088a060c0d481b10ada33d464c8ced029a0a6c04687d1115a1fc4095834119a5371e784846908d615246e3845708be2f0c616875d0a8606a42b68be89b8f3c2423585491e52116c6e38f050eba150c0d4855f1e6315b46794f2988d211ac2a48f290abe312c2b6875d17da3cbe0d485429e5b1d742a14f298abe2f1a78ecf0908d211ac2a4855f1e3a321c2b68f2918e11cee01e807c8e6b1cd439d86c29e57015421684229e531d7429f84570e8231741f581770f623af42904f27857e19ca78ec5491e12157c78e875d0a8606a42b68cdb08ae3382792c90f09d22b42791c6911e43173c3354f1d88d2157c78e8f1f88ae363a78ec4691ad5321e643845719253c6e12482c09e1f3c4c0454f099e1e3c2278cc72d0536059431e8e1301193c5e1f283ed06293c5616c82d700453c4e709863c9e23157c2b68d009e1f119c786c4570abe3622785c5cf0856108a784c4671ac93c1e3db86670f613c0e23384591aca3c0c22e845908d615246e3868d0eba150c33780a51e0b157c6414f0388ba11642af856b1b91371e234855f1b8d3c060d485409dff218443a847f088a143277ecefb1dfa154c2af8df69dfb3bec6f5854b1bdd3bee2aa856b0ac2379277cce0f08453bde03f802d02a6022277ac1a3034e0c526ffc23b1bfd3bce2b384869de300b40478e130c75224643c88909ddf010c2084eed81f2133a410c6f7079220823b4c6f70ed13bae19c82749dd30b4c19682ee869b0b541a647dd80ca1f7445687c89dcf2f940a78ce09dcb0c0417e81bc9dc7022c770c7d3115e1f2c032485590aa113276fc3f9006211fc2028edd9072216276dc0311db3022c76bc47f1dab1f6c4148860869b0f1c1a647118dea1c42769c16119553b46607814719551f3645087cc8e2b1bd438a4ecf915e222a716c6f51c593b3619d8e2c9d970f0c3d083f49d9303c408d434382b632aa166c2cd06853b1e17e811a9cf339e41ec4ec58dea0ce43874ec389f6064c0944ec183d20fca75fceaf011520e645788389d7b1b6c72d4ebb9c2e1f4275cc3f91d6300c475880889d6f03f475ac49d09a13ace1fc808b1d631014757c7db10522102756c84711421f82755c877115a215a419c833106a22d240dc8a710353aa61e582be9d4f09142ee4ea5905a0f5a74fc3bf1d3d16762ce86c29cef1bd419c8e769d471bd4307870e9d431bd473b4e9f84820afa74ec6b90e953a6e1e6866c9d330cc474bc3c307e1389612d82f91c4a202240fc16317b91f163e2881e91370b4c1ca83290dc60bba406c89b10193a56324874c9d2720bc452c8a7114939fe16a8e7e9d23203444d88a89d1f0b4c19482ee9d1b20644514e8b82962f42744c1d10fa622bc3fe4e878d6e1d1a742c6e30e953a0e3e288329d03331c62381411a0539fe1de834c9cfb1bd436e832f0e1d39ee2c385dc9cf320b440cc8b31031208638f87688f8f1f1c41082f88bbf092433285de9cef1b5c3874e758d760c52739c1010629383616a8e0c9ce30b5437b871f0d850bb616982ec85e30b4c1784e6f9cda34d414c8bf89cdb0a2c1468c149cd70a6c6934e0d8e3e3832734cd1b17e6399e1498d0a916f081c12d4881910222dc4044e658526189431e42c58e361d9a161c2c306160b12731c3371cbd398647684e311cd397e07a811c849b07f41264e5d907a1fb644b87ec9cb7127425c4751833e066c09c82d5069e1acc18a42eb85a60baa3a6c7510d561d3272cc2d50e3a0d4a72bc6fb01ea12742674e558dea1b6448c4e4985aa0d3257fc6f515fd20ae1ef82f91c4a20aa580c6f51c910fde37c82470b12176a090c6ab0d7212da08cc121060204621f9c3f705fa0fca57fc3390db61c4a577ca9515de1e3c5794a97952e2bfc3ba8b009ca70cdc13a48879c8216442fcc83f0bf21f063e088869ca338fc720888d911a20ee450883a9c9f0cc413a8e4d86160fc2490c3350e29219e41c88af10cd12f637a83390e2912d625a86af0979246e35586b9096509de16c80f71c1d09ce13982ff04ed246619c8712922f246448b891b09ae2482725c33b0e29392619d87129233244448c84d91225244626e84e31221391e12485870bb5391636c870c9c8703f429e83cf099e1ae43b44281810a0a02408c8ad102139061fc85910056101a3dec08b0faa1ef441d84069c7f164431d4e3d8fae38ee44b88729c730fe42cc84069c6f0fe42cc8037080d38d6014825700cd20563e088149c6700dc1fc8407042238c641f880590f22012409c8af1025385670a8812811701fc0454e2f8092019a716c6d70e2138ae040809a9c530ccc1fa4e2791662272421c8ad1085389645b88209c47007c710c5cf0845387e026809a9c3b1f4470dc8ad0fb9386608983149c2f22b43f84e15915e1f7a709c89110f21f62708c5930c75383e37c8245062938361e483548a3f0e3c28f8180844b085c112802295fb0edc0e583de93f31bdc33482490bc127de4fc8afd0be627da4fcc5e50bd227e2705c5e515953826122860b08361772703c1e50301381618c82cb04160db41704e0381ea133a700c31906b20f626ffc5850b9137f6109821f0045) (ReplayFast.packedGroup 6 0x2227dbc843106d3ed62ca8406840f081c2034fb38e022b727d8c6e10e953ebe41d8f9a9f5b20541404fab8eba14fa07dc0cb029604a207bc0f701f6008a7d4c4490fc602627d3c6e509753e960fd82809f47173c20f4fa18a9614327cfc05500453e7672b84209f3700d47c64f9990da14327cbc14f011916860ff85a09f2b1bf408184ee9f270ad41404f91897e10627c7c0311f1b12a420245b583fa008a2d2c5a50b6a1b0a7c5c4b108113e263ae87b29f0f16ac32e4f819c2e13e47c081289f0b05840464f839c2e13e40968f818026208a7bfc4ab0a253df627c80cb02593dee2e184169ef3011c0324f77804a02227b7c4ad08093da601884049eab13046ff4f458b9e19b279dc047013116862d085cb8b96162a782c0471c553bc602d80a69ddb01e42104ecd8fa63b0e016808a9d731c7c1e4834e9d63064c44e8ea780160262705c4ad113d380602d8f0a9bff013420a49119c56003600682808bf30fe42fc48bb8d663d52459c07f1d6122c603f8ef0915f11947b448ad88ca1202453c07f1e7522861fc8f44913f01fc75c47bd87f21ef244ec0831d85225e3788dfe912b13a4488427f810a09fa142c0850509171e37885c68b931bc42e4440587f21012141c085050510261fc840888070fe4201440787f2101a261c6f309851c1637687048eaf1bbc3ab441987f61062096c0830259105e1fd841690ff179c7054129810604a204ec08101390b8616582e0813f020404f40998102026220ac3fb082920d61d98e00811301fc044408d80fe0232047c07f011d20a616a8f04904f20d4413480f906a203a17cc8a705f11f0e41487c2900f20a440347f790521fda3f7c8290fdd1f9641487e4909722bc4254015915e0052401c8af100521e6459889c90ef22cc458486b916621fa434c8791175218e44b886a90a7228443448479142211a24dc8ad0935208e45688228f7322b43dc4851915a2252427c8ad10ed1a9e44f86a68937218c24d444d90a21132426c84f0899212e426844c904b214c22648239096113217cc82505f11eee41182f8802b1eec00a47c38f8600523dfc7bf00291ee63dc80149c3f11c40408e1e9d471bd47664e998df23a9a73dc4a11dd90b1637b82c49cab0ce475145df8df2177a725c6f91cf51e863d08e989c871bdc7214e478dea392a722c6f51c89248637a892092331bd448c4e098df2391a1aac2d506a90d4e16a83528ed71bdc3b547678dee1d9a389c6f50e251c3e37a870e8e1b1bd438640d385b2034a177c2d305dd177637c85dc8bc31be42f04e058daa38122edc6f90bb5080616b82009c071bec7044c578df6380a266c6fb0999135637d84d4899f1bec26744d38df6134a35ac6b518ad183e3078e549e030fe408684ad00ca101444cc8390f9516ae43c88988b3f167c2d586c28cbf1d5432f40eb8ae63c0204dc04d01020fec3e587df108a019403380990136105407583b904723dba3dec031053216643de4f7380a23dca7bac5bf0c313da603f8f689ee7014c18a4f718c3e197a7b7c46300ca38961918e249edb15cc2a04f67804e3d9a440c88104b53da60128f689ed7043443080650f9f20a43e74f6981121f6e3ed882910c212027b3c10d00c93d96396850e9ec701242314e2780923d5a11bc2f90d4e389c411422f84d20c5200dc237003608ba7b0c1ad062909b613683148fe722bc3f94f5f807609ac11b4c97992e2f9c5ea81451839325e64b814102b632d264bccef029e325a7aec7cb0fa722bc3e94cc58092009c7ab487390e6225c41e4bdf998a31140a88bde998b05340b28cc49eb71cb431e4f598ebe0af43374f5187823d440dd435185aa0f1c1a84f57822201925e8cbd102b2050c0ae8bdc97a33d5c0b2815117a13d5e5f6814d1935223e22384450e5a223a7aac6b70bba19ca268c6fb0d5e13427a9c2d506a13d4618083ee9e9f057c0b18c389e9b1a447a6488f911e18f27a6c70b0f5d227644e86a69e9700ec0624f49803e08c243ec01f04591fee43e87fa9e8f163431d4f45806216443de4f43895614327a0c5630a193cfe2868f3d90de2162445c88b115e2162779c7db1052218477947e9915e1fa279dc4a91d713ce618683ee9d6f1bec75b4f378216037a79ac7b30f5a0cd41f747eb91421faa478c8f106ca23ea799c24105813cb60868069804e01a21a7c2d5069d3ca619d8314900320a44004eb58df63ad278fc1a91e3b15dc7964f0f8eca150a784c75d0cdd3c1638e834e9e070ccc1f74dc78a9e143a682c33107e133d641487da8fff225c3ff486f915e21ba676c6fb09a133562b68486911f223c71d850e99a7029c02780c499331d742b88542990f15bc2434c818ad6121a63ec7db105221842434c67804a022a62fc4471e1d317637d86f70a8d316637d86f70a7d315e18386bf0bb517e62fc84068fe3192c32383ae82571fc42af812b0ad61fd622b8d908fe315ac0958d6c8e131c243614463804a019a224c8970fe904ae2b684631e12371c78e8f0308d204ac2af8f1e8257115c23585490eba150c224855f0fe2053409547f18fe2317c0d88c9a8fe306a40d08c588893157c64081a919dd04ae22284490a921d742a1818308ae11ac2af8c57053602343e888ad0fe204ac1a0845719aa115c0d48c7098af34140d48c9088c73c246e38f1d010e3c0c234846b0892)) (q (ReplayFast.packedGroup 6 0x2b5c2728ae6912b139c44a84e115a944a67b9807ca24f449c8948abf0bea2b2a894c5f30bee2b02893c9e113c617c44ee512589823042891c4ab2229448630f84691045447e42c9094a23b060c25f8536a14b4294241511b82b6227a88cc1830a81445e0a784f9025144560b084af222738f42865111a20e42527d7c50d1f5e21c2887c4a90a15443602a8420a21713cc233884aa0eb021483a4f4189f205147a05109a206441e42c88391f3544160268416a207157c23f51018062430287fce3b0a253c4e789808ea1fb05ac09a50fb834215027becf7d01ca0d9428840fb89f203ea87cc4ab1f4143de43985108fef1fdc43a50f5895243ce20288730a1943c676a8482a1df1894142462388fe188642c87d3095f00b40b08088882b012420a44a780560fe427c808310b2215c42d88391096386c3e684050c42188c04c806500ce12bc2538879031e064419182390f7543b62af84a908fe43ae76e8404a1d3053c873c0310111439631582a6a1c719942edc2490bb5438600b801f04692bfe21880551c41183e3078aff0821437e3da87b30dae2462847c02f0b26423a86ec3b707b5436e1d08ee8a1b31b8c77450d7a1ae278c4ef85e713b9435e86b85f50bde2af286bcac70bd22b02720ce411ca220ec223885b090143562358481214e38aa869c71b0ed1371e2798dc689f702040c984fb21020262868c02f0532022a867c4690cfe1202866cf7b0cfe432e42388aca193056c84d909490d71594340847c90170b8412d880d1039166e12d859b10d6202a863c5711f55400e80188589eaf15b485c8f56a18b33d477f50c3804a43060ad8088a15b009485650bf804e42f6232856d2177389c85cd09708fd42de3e68f66824f204c3e9807f0c4a0a4c425808d0116049c0038284a16b1bd430b50b383f20052858c89b003542be20a905509be037a856c08b21531f4c854885908fd42a602487d10faa210c3e690a89ed7009c7b550ab821a037a854c06509be1052851c46b214611fa853c7e510c142964118856a147215c70d8f3a900f0a3440350958ace11fa403c6850c4a164c31d9095100e224a84fc685213d428642b847ca13f00a480588ad212f1f3c4304e2f8c4a1a140248465115a216442b885b1d9e210c3e6863b1c5e105a457c465212e22ba84ec829027508363ec87d1100a210c20b85ed0bca083284ac1fb04193fde2328025211a3fdc84a4847908e216a84dced50111425602487cb108a425284ccf3d0a25425e02480890fa21f5442187cd212b105c2f68f62a12718ec44588aca1231894767863aa11f18ec709808aa11b0094845c8ad21133b54045508789f2212a800c02720013b362408ecd10b138be2f48e2ea10b386c83d5083803a01f27c6c02b1f193c060158f00a1031f9442a4f6f80563dba83bc6e720ed3e1e7c388249c6338c4106507f89523d0443984049fdf11bc7f7507d8c4a208a83dc04d08e2026243dc557031a11d402684c10a6621ec83cc7e5203141de11482eca0eb189442550738eba19aa140c6250501403609c900d026941c62588f9b20df21cc7de506d8e4e15a4289506b863a1c12834c2b51c3d419e18882c0a0cb060c094506381963972830c83d10821fb43e7905f81be002c0324e5d806a3972817c0cb205d417638f83c90ecd226602380351eae22647cd505b90ee1cba82cc49d096d1f8e0c685510fc5415e25f875d0a8d415626b8414a0a716bc1194f4189523d02828c2470b120802827c0fd09a5413608d807c90cf101443384ec84db09941364f999c2e3e62825c4731045412625186c29cbb12b480f8e5d08093fe67fc808ea08f1fbc43a5045878a0d3a821c1531f91410615e80a7079e19ca81fc15b1fa940f615d82bd062940ee26d81d0a07306cc81bc1b5062940d62508ceca06712947dec5511f7940c626384a2a00b13142514827804a401471346a78436008a166c2cd104e1a9a817c18709f604a2816c627050140ae02b805906293dee2378f7a9ec306bc7b050299d7204ea7d4c4f9030a3ea40944fd587f63f52813c01f046540963ae85829e6f12ac79b50238992128a810c18d0aae1f8e80c81d10ffe1f8a80fc4ad1e6d407602f8314a03311d480c501b8196037a80cc18d0131405e4e585f7144540561e3834ea027025c0605011813238740444fc987f63f22807c1531c1540361e38828a017095c717500980621644803cff9011140163e590038fa63bda800c7cd1ead1efe40a87be9fff3abc7c54ffd81123fee3f687d69fcf1b747f34fcd80623f3404543518e3a0d427fcceaf080d3fde3e9808a9feb0084063822d05b6038a7f9c417055a16fc3364ff1898210527c9c62703f63e4a7f7c62710953fb638087949fd7093c0334fd787f23f5a7f4c68b1e893f9e19787109fcb00841184fe3865e0bba7f0c4171d5a387a231cc671eba118a7efc8391edd3f76143808a9fb706740534883910621ac2cd4fd9878a20a2770c049004a05840868ee101113f5e0b08fd5896222ca7e9c0311f9d3f4639c86c292231f643e888151c3624427e7c08f1f9b1f5441d8f6e9f970cac1774fc9895a22ca7e3c7d1011d1dae0ea80a68b4f0f2438f876a8b3b169c2ce4fc5812e02fa7e1c7970e953f0624e84ce9f7f1ba47744fbd89e6143270cc1151c313eee26581009f4313cc7d04fb999ea) (ReplayFast.packedGroup 6 0x496e235856b1dbd49662b68f3a8a6713cc2995257830604ea7c7c8371f1d3a6e74d866aa4ab00c4929c46b21d93ffe0188fff095d38e63428e38a4a316bc777524f8d0a12023e1c46b07f2020416882cf008e00ac24087c310c145260249148a49b11948ce507182ae41c2925c169068a067c0995249834205a409a524789e6445243ac87519ea12ba3fec00b0ffa1fa406f52459f163abc7c2524386761c42920d1e91daa47e291fc859247548f68df8314a47711ac8815239806243b291bc56d23bd48d6233854d08fd48ce2528eb2a2bb119c8ae523182b6229a831c13f20c548be23f921da43a2162817c13f205d48b601590eca457111423f52298ace00ac258810702ae489e77f87cf0fde417a80dc13f2035201e0148806a44b20943e4522388d219ec24050ad88ca42b2236c3fb09e611b4411480784ae201a910c0491fe1217628684671c762172862c55f095e058425590c4a43f095c01491c8a43b20e47b74e319c62101a90dc46b212948660238f00a42f1274266520d8d0a22b21c6c38d1fb1145628a840b09693a369068e8d116916d602f85b49fe311b47f845bb8b7611642dc4c9781ea046a398c7190e612f465e88c96a42b1b242fa9213864a1c120dec0fd037948467358d58a41f0f1415f48338472096a1edc3210d8e0d7c38c83db10661cba906c6cd05c10bb637182eca4171b5c38647578e2e1d5a904c3c506a9481e1e2866e8507204470b828304fe112c008812c9d773b74241412989f204a475d808c865f1b741978712904b11c4412520585f2205c15c52038dd23a3a900c293011d3a5e19a879f1d2d47fe36d8b00a3fb092416351fb8ec206ac2a151f982b602328fbc03b05c6099c11651f58abe120a8f9c2630ba609328f8c565236947be02d8022a3db0b8c134822ca3d7057c04750b7a16e1f820c9c475032547a62b38482a3cf216c66a51e5866e09ba8e3c049238e22b28f1c32d05d547868018482a3bf042c0e851dd8402008a330c05b10be19842d5844b0cb5476e0268f7a9f07020c1a086271f05476608184ab09d9475e79e850ea3ab400c24351d390a6216a025c04b0312026206ac27901aa005253fc78114fd3d2600b8f48a3a3007c1fb8422a01700a480551cf885e473602a8422a397009c8e4c46b008e12048e3d09700cd471645690971ec5470e4569001a002216a8e0c34102a204b28dfc0cd033604d28dec32b05d5388602d8e20a37709840fe822c8253053c09451b99c7a02328dbc5b10b461b0a8dad0f1095d198642f88570b56213c29a8531030612fc0538427055a16fc33051b383c2029a8d8c54d227504ae240812b090d46be01e8410a35b1cb430f8f12a3570e643a651a988d219ec2414dff88e237fa8d3c56d022245c27f9c469090138e689b9006904b013470d88431fe638aa226c231003607fc17486c28893020c3128291068211344128449102a04b400890ee9c6700dc71c883f102a22442cc81fb051a189471990ef0c7e0b6c19f8723075941e67aa804d20f221228d2c4f9028a04a28d1c15d0aa213cc7b251a18906222c31d519f8056101288cc56b08fd37fe4218e1b009a37fc04c84bf223146760248416a3371014439850aa33316a432a4e098bfa38228cbc1fb050146562878fb99f7221d28c9c4c523230344251518f8dc212da8bbc56d022245dc243518d90e2462e41d8402a3131cfc32a5113a226023280ec05d2039461e01680891daa22b28c2ceb10fa1460e0d8813aa3031a2424344858ad612128bfc14d1d6145f64b7897b06b22582515ca3309ce28aa42ec85d08fd3f763e98fdc9daf3b5c044517b9ece425c2425179808e3d9a8bbd09700d145d602d8420a2e70c3417e811ea2e3011c23590b9a17201928b7c017204d45b623c80c4a2d7011c771c0251dc545a620b9167908e12028b2c4ad0ada3b7a80ac139202a04d28b1c46522c315b423f515f804208ca8aec55b08fd456e2388dfe9e7711ac23f419383263cea8acc15f0111455e28b86e10e8d1bb6376832701d20be28aac4cf112944ce1b9837906ce29324fdc9fb13fa25041ac894493fb27ec1ae836313f9278e89989e30bd6277a8a9ca21143e17c4511515188ce281e2a9847e86fb0b4c1be9151140e0dac4a04a098b9e19b415f805b099e109a4fdc94313f60dbc504515186fa0d941b18952941f0b7c59a437d85aa0b4c50789fb06fa250a8a7c28f1cd634d28a0c2d505a64502892d125181545360bb83aaa297452c50c8a0706b2283a8a5d14b14120d944fe514b86be0dc44fd4e6b852639aa079c0f301de008a8a4c02b00c9451e018808aa28b11ac71547dd808e1f74715514382ee1d04290514182ee0fac3a083a89d63385c70d84751d61401e2c88406955f00c48034aab809a4352485c0f900450bc637482f0920b2414555890709ba242a555c4e109be2ada482caab120a13a4557409181220aac01d80bea27f11ac04e409f809a11c404f4a7386fa0d8c539513d8aa644ee2338484a27311ac24051379dba120289ac035080941ae240803521d522d6366906a8f8b1f1445a49af8bde26ba899c5f70bda2b1a759c0311d6544c62358c6ca25f1be437b866aa25b011c033512b829a0232573c05d08452b5e02390d495ab0fe40af88b2922f31d45e088a118d5225648b889515aa137c26d8adc95ab))) (q (q (ReplayFast.packedGroup 6 0x544287513d8952157c1fc913d10b220e498384050006442a8f3c19d21f914867df82ef0dc61482830c3bf07e140de057847a940f4aec8a8447ba3ce11ec50393029edf18946964a0799be2e9422f88811af92236203888d0c7d220601581071f3612c40ab906088f7479c98192ed08f6281c234888119d2117c7b74a07a5da11ec5034f6fa452363a6bdd1070901281e44092df19d219ec9894881975e14ee234867b25ad11ee992847b0a76338c2a98467245d14ee976932508f64c04977853b19c633445038625010a0fe442c910b08be338229dd2ef0cae22048b0802b1c72216441c8e370a763442440c6570406117c9778881212a225e8ae8d8891034bbc0158e3907f2216429d8d731a5635c427990748a7700ac42c8839080e216c3e68857108601248ce914900ce043e44b823b021e220223dd32500564bb420090371af6016c23d8ccf1c6e20fc41e881510c638ec9678ef10362325499084bf0a7614f422f8ce10952157c98e84f909d6142c33a86870dfa1c8c3d68cea88f7016c2009321097e11ea66ac11110cd11ee7b7883b10b6458423d8cd49c4f0ab43384d7b9af6337466784651c6e20dc41d884310b6105425f8465115a11fc34385491f5633aa6bdce27265a38dc420883b0f9e216c994916108ca35ec64c81b125ed4cb685d8d109c4f1a1c2b7848710b2389c41c8e371a2140de992802b25da100401f932d00b64a7c0da8f1526024c8425f84cb08be33847c684a90abe20f44318e3b09d61bf42af84a921da4c7422286750d0a1a1c2858ce519d61c8c396822f0eba1ebc66c83e9206d4cb6992932d19ba4cbe0248f00a65b117c9968465245235c2996c02b21764cae8768d70a65348a408391491ae14c965ca93252603016c200930126414c969928b94a64f12fc97f50ff9f3612c40ab90ff10794c969728ba2a5db2eb467392ed1b3e11a42b6922ea5db2eb46738401022215b485d8d7700b64c8425f92eca64712a46c653218842109c2e78442a17715b4015846521754c7e2ec8426a63b12a42af8edca33f216441c919f10b61f3442b884308ca105426d9148a637216441c8f8ca63300ac98bc46521d94c560868866a62748742404e2790b61f340158e26a00b4014361531183fe162a825c08520954c3e780800b1cb94bf604192fca61b157c243530b902a3e9223dc47b25fd4c2630f863ca60f112c41c886f080618c428553058ec61c82441c0210469035e06b87b88b93161444185c8a607479c0625301897e15b497f51e7a3ce02a460652ff82164bb281bd03d014e093481b51e78152479a97ec4f922414b3e15692cea0cf0c3483352fb907649ca97cc37106394bde8318ca6a5eb204c14052f3819a008a748ce910e094bc616982d704654bbe23284671ae50bae10e832b073a0baa976c035095a219a975c03721d94ba616982d70d621afc2db8232a5cf0c4417f811aa5cb119496f52e3887201f2970c26704c20c528f3d1e7181611945f292df8ada4aec23f52dd8c4a2fe296dd15d18214b660788314a5af4aec24052d59c6e119489b52d38ea63dc2968c035080d4b3e66892cd8c4a0a347d251e78152479a224c4f902a21122965c6850cf6366a6cec6850d0e3672964d2bb22794b1e2ad8f10a3cf30545f291e7182e19ec234856d257611f28f3cbe5182a2bfc6098685006a401c41d91e6a58b0f1416052c3895a3b72960c021045906d60da92bf857a3bc295ec0351c714aee42c92b9907249ca95bc4f9028a1432050c01d02de028409a52b5857a06d405352b3810613e48f4912110ad08be131822ea56347a47c08856a55f033409d424d8ba20932956c04f00763c5264dc14702a6058464d46a784561a9a7f2c0191fc94aae16982d704694aa6018814f254a4a9e71e808ea54b13e40a7850ea54706c4053801d02754a8637b86fb0352151a94fc6f90df6016c213529d833a04da94dc16102be33ba7d7c4b11f5d1216234868109093f3e0af8fce9d5f023c7578404a11342242404d098a9a15946844e318b2a07ec7184d0382c2340a94cc6f9084d40b60fd902ca52f056c7de529588d219fc23e504b89e6189c825529385a60b541d6529185b20b5409c4df78ab615bc6fb528f89523aca89dc55b22753b762028edd090d4a3642c91b0a51711a491c52898e0213c2943c6e305dd4a168788088a507110c2115281811611a43ed527f827a0eba93ec2e3003549ee0b48354a4f31bec07e8314a4ef0e9c09783aea4eb1cfc86950b58df242d2428c85110ad197e239865ea4e712b489a527180624974456526f82b62aba8d6c4071dba48d2718c0371c613e0e0a88f82a2670a6c8d644fb88ea13ea7d4c1451f513e060418f808253053c09443db8f0e0f6a83cc47120f127f689989fca11f119484a48af804a22ba80fc299211d3fbe0428fee90d711a44354f19806a407a746c07f1e310c7618e8e8ca38313e48e051fb8aee47ea7aac4711ea944ae14d912aa29f0d5c8a7526d806e3ed27ddc0291f69017602e8fba89370ff424d4f8b806a3e2a8ddc03b237544162389104a28715e48a1526b83423c7244bc5e9112d49a60da83cd014d0bc619682f0a1b71b8c86d526781ea3ad273dc6fb1cf5395636c8e54a4cb189c14252638d860ba411a5261a4ba120292fc2ef0035456601888590fa6456292ecedd080d) (ReplayFast.packedGroup 6 0xb640608b17018a013c9e08b3f255a008c59a8073097612c47ff8a650412279a9fdc47908be0304062804f27822cfc9fcc45d01d50a8e0bc874505464a4a9fbc0930301470670b91c0a3bb016c8ba84231cf6174c8ee5359a1a2384c9ac53cf84ae01a2958c14525613e0e2c684a5082104b670b8291025a3e0a0aec15d279d4fd639a93f38f6e1ecc385876106294c2614d9308a7e312dc7774def9bd615446f753ef90b2493a9f6ce3d0a254fae1478e6ca7d30a6494053e78526022a946d10b2519470e33d804923854f969bf84048a430cb429053e38362029a9ddd3bb0fa93b8e024810d1dc54f860d88540a7bf159c8da538385264a02445c86b11164e0a9eec04927b73d9c84b9222a7b342a4045446f805e11bc33d829921114f5e2b78681090d4f560d881348c731c9c31c53d3864a096a9e8c163279f1cb428953cd8e5a43fa9e5c35507554f260008ff0a3430a348d053c79dee1f4c42c9162a34318942c9868523414f1677b87d310b245729e1c1611f0a4ef69de87d6a78300f478a53a39daa433a932cf8110d928c69d1808a939f28044e7820914613aae07a84d28a6f3aac29b4d3b83f64992686cd3b052a0a3c6864d3b9a3e0a2c69d53a38fa64e8a8b0d00322c14efe4459358a77b38ec87c5137a26e38da993c431264e45d294ac56d25294eee41d8408a52b4aec94a4cb5828e32d29dcc3af24ee05ea081c10309d93a763578e9ca5f74bec04453b79f4a111c9c65101a202423a552caa51212139c56553b5827604d40b4834ea69b11a48b24df7a69a1f526f2c5671bed15a62b48de4a76725ec4d28775134d39d63598e74a68343c404549e193c62b2c56285ef13c14a262b592888713006c7f28388a34b067c1a293409d4f061475391a4a7630e0c09d4adb95ba1e0c56d53af841227fa9d6c46508fd4eae08684ad12054ea60108134a74f0594453412d868204b2953c37112bd1d463a88134825b1114223812d00220a126e3c03102ca4a9c3958dc6a6d710ec30e50a988ca42a27bac58d1ee94d4e018936a8c4f189c9a953a5956a1e2c53d53a390b245829d0c43108414e7e2638540a73b215c88c539b831a41ea9ccc33b0235389e2df8e26a72f0f0c33744d789ae456a9a9c03126a5461e0a99186a72b0d541d3539385a60b5c1164d259fae3492880ced52201196670f865922094e4609c80d10d854cb6169932c849b0164126519fa33e22b29c7d00324454e362b68edaa16f42dc7824fdf9fbe120265ec165029a32f29c5d28f1bf14c263949308a7134c4c2d5885f24454e1e2cc888c890b4aec2424ea590323a929c2c47510454e0e3939308a703060c09b537f907a1fb4073537d91224d72373c6e71dd14dee35c8746a6f31b7c3a35377a03a132c213537592fa1e1c4d946398c3e19e431c537382be36aa9b8c4f30a153f7e7ef885887130e2409c536f895a496a9b6c68726c14dae045846b009a1f4476d8eb310864152984c67926114da695d91389ebb3d747bc5367883622529b2c6f50dee1ed29b1d28f1bcd4d862359088a48b00c4922535f8c4a38fa9aec61f0cf618f29acc61f0cf618ea9a9c47726930ad4488c9110115479e25290eba1d612027e7c0311f9d44ce4148eb90f65027e0c1809e97774a3c5dd4e6d806239b27e3c58d111939b625481651d5d22ce0b291328ddf119c2a68eda85070d040a682831f8d047617f811c8cb71bbc378865a81d703ac04388b323ce346c7369348a3cf22cc6c180eb00624d2414384ad24e620f442087ed19ea1f3c77b8ce7015e2eb4086889f218a01a40a38d8d049e32c47fa91e6916703ac4598e671f9922ce9a980eb00620fe49ac9349050e0a4c0578b9d021a49cc25690c5116620f44208d2f028e1fb43e78ca100d2479c1278ff580323fd29adc68719014d660758fcd052649cc4208cf51dee334289bc67b08d244da9abc14121354d569778edaa50319ec940535381d64d469a18fcca69f16fc30d534d907638da81dc4d720754d2e1208eeaa6933f34075534788ce154c76d534584ce383a97dd2fb0fa9401e0189006a6870a4c696534182d604da99fc3eb02d207da99ec1610e4e3c4a1ccc39903ed035e06b8064a67707fc01149ab8bea26aa99cc2931a614cde171833ca62711a49895335852634da999c0311c714cc61498b9c9cdb39b469a532d86520c52733c2991ccd4ca6302869e9bf7119c6fd5271852634aa7eec2931a6511ee0189271115a163442c8fdd046103ae23d80ab01d63032992c10d0296037a98dc2a9144116b636185ad0e1148be0d480a68fef199c334861681f748bc3fb80faa627187c32e40eb88f602ac075530788d243b2439cf9b10e648ba981c4bf030614ca980c85723614bf698d9234a45f13e4258814b0a1948766768546a2cf157c97e90a18cf611a48505037911611f27c3c6fb0dee15127b8c6271f0d03ae23d8c15206e2e0c01580eb08d2119c60b8c1103523dc4607931d0d0e3c7460c4f71970600ac97b8c190d0e4b0a075c47b182a40dc5c180eb245e3042075c02b01d643b460740eb835203ac2b984bf0a861d4c90e8c170cf6459c20a8c0b1de20ab424088511ee1459e33d9166a43b4bdc60c86870ad6487423e507d810a41f297bc1a919314bb683a8bf8a58715ac9614709862a08bc3848616a45f154c91752cf8e5a)) (q (ReplayFast.packedGroup 6 0x1794203541f8062422a7cec42d00aa09ac2d7873b1f3a46ba9a4c001283d489e01290a88b1707fc2ea858aa12f120484b8f78a1730094844420780561f3441d820722593f0623290b89ebb009c2af810d244d382635e85b895cf3a6c15f4ae58d7a1ab425b4ae39eba12ba570c6651c112a2e149934895132b9c7e04a87950e2a24545878b15c92a263b8877f15112a1e5708a870eea2b8aa1fc293278550f63808aca9d5b3ab48ad52d1908a20e4968543b8ea614c2a1cc667079a1d9a922c599248950de25684ab184950d65818a97160b2c0c58247778eee2a5c58194348eef1ddc3bf877115392c163c58b0496071e3c3bd8b02a86b1ddc3b78a9896071e1c58154338ede1de4549543186121b04267542f86624182a16c7770efe285a9ddc0312776023a9dec2991a1d477e2ab91de8fc7055c3f15221895e05849de48498092488442487cf1ecd50ae2799122a85313cc2a99122a2f3216c3e69178a84f154c23f88471ea947068e0886c81af009c06b54258ce619b43ae86a4a84703ac05f54218002055ca0fc00b1e6d50760c08136a44f12ac913541b80620fe403f84f9283519663ef884510b21962a0dc8230fa2503232cc659227150660d885429f1315dc7c45417809e029a2c4c2470b121772a0ac18520f54be636d9058992f17dc45a49fd8f0e4be24fdc1f30666325a4b4c9fb13fa25a44ad835b12b925a61b6836112d1504ea0989608efb50543be8a910efe2bca693c2950516349a8b2cd51180e35348b28cd88efb1df43c98a9ea82b1e3c3c6877715292f5660e814b17a9504e1b0837912dd0476188811ca5eb4bd43ef54118526189a75bcfab1d6e3262681d4111a062fbaa08c15702a6311a813c03b204e01f2a07c03b04620cac9708f7325e550360a78088a817128407c80d2a8131b6c38850cba1964932093c7d327ce002409354078d0a00bc14c901f088e4222a02c05b08453c162358f049d4f0b5416c8ea6a8072d7c2308b1708ba43145a7540187d60e9a9ffc7110c2d4ff612b8b0aa7f702ac5945247a14e41a2914c0ab00d547be1478b38a10b0b5c16c91eea0a705ac948502f816a01aa800c2d505b2059c099420d841a422a7cfc47908b602fa79ec30705f609d479e4f5f808202fa79ec2d705a616cc1194ed781562c5a753c1a102752d9659a828b16712cae2a6924694ab22b459549c188f20302480c29f074d23ee16a82d3023e257247ccf3d212923de2b38035222212c447ac44521e5232e14f85a91ebd07262329110838b07140e481c112f5071647f81c511951efe3df90ee8083010478a48f1804a1a1484448db85260a02151c2a310ae486a3e5c03900e512ce437846b0102159c0a284f923d2212c317850e86c7215c92c42a39c36385c75341cd851e189a0ddd0850fa1061e16b82d30b6608d20bcc02b24a505be16b82d320a5045e12b8f2c814311a496f406f805a3b5a035cb3300d62d5c08b80a100de02a458540a1966601bc585803900e62d0c0358b57060a0c2416a82d9165206ec0c6907b0fbe1fcc817813b165d01ce16b82d91f3d01be0358b5700e61524599806f167e028408bd3c5162d0286083802705ae0b640208023008a01943e587c90f9a1fcc70d885b205e406491a8b2f165202845a7406f88ce41c423f8b4f10b21f4c3f98ef7205e2c5c597816f252101ae599806b169e01bc5858117168605c623280492002425208bc06f022e016c5948b331616009c8d34117966601bc585806b169e3c549148b3f0082431458b406f80d62d3c59986b105f61b0418484b7023612ac085806f120501d602793c080d701cc599830505f615c41fa8b6500ea042c035807316660bec184811b022d047e4c0836512d1045e2a482d505a6045c59d811f075205e40b88b17165e47548318687167e11645af411f8a364a44597813f00de233203ac2fb00e615c45b2830507ea01ac59983091616047c088811700ea2cea08bc2d505a60f5447888fb12020d8c28d88ca80eb11e406280c3054603ac532406b80e611e403a806b0b06117c062406b80de01d418282fb07ea2ccc169811700d6295208bcb3308f2030458b804f2782403c59f406b96ca0b5c16982d9007202a40118b2900d623cc16b82d90072008c235804507aa2cec0e681c70132386c42b82d32436257c0bc8b4e80eb01cc23c80751382045c5858b5716660c1418482d327f615f408884b3165e06e40c388da822f27045858479018601d4599811727f62d5c35882fb0d820c2416984cf022223dc47a84c109b22d0c47c805b0e26181c21353fb85f60c2408f411796162ccc17d830905a6045c08388f2938301d45ab8467166611e403793fb167e270478a803922ca2c5a4e0cb5716660c1418482d3009e2ca40dd818d138112ce28c929080eb01cc23c857100ea12cc9fdd3c1009e23f622d80c0896701cc2a4847905ae0b6406180c516160104011804500b62d0c2328f6b08fd01d65a78b330d620bec360830905a62cfc25984a914b601bc585811f022223d2037c06f00ea3c52477d291165d09ee1498b3880e72ccc23c82fb05ae0c2416a82d927f62d3c2b3807327fa030c585811702ae48a40838b3f11fa23440208093004623ac05188ef04f62ce29fec0a9165211ac5a7911114cb116c59f4073a7f62d3c599856708f21ac416b86c105a6) (ReplayFast.packedGroup 6 0x187c54549df983e05846d5496d929225b41b4899893bb0cb40f7811a936316a430e49af936e1e344d24503930a263c28189868683327466b8bef19e20d041478942933b263c4b58369128d17ae4ce89af127617ac49e49af8bee26ba4cec93f136617b44d8499b8a8a14a46aa49318dee0f0c996492d877e1be4124932c887f10fc227844090ff21fc56385f11589207e0af8149103d24ae5608abd0bd62afa2f2c9b10bd224fa297c9ef13ee2bec4f88af88a5714ac29785ed157914be4ee852b8bca17cc4ef45298a5214ac4cd852f134d14ae296852b133914a6496892b0a5224c26a9c0251db135366b5867b1ac1090e39681630962266211fc243047d336601384ab2649328e0b088ae98d322b4423915a980f13cc2a6918c913b13e444e854d1f312e7e0178ed88c432e7c6ad8c07016e35440548c6908d602d466c8ca31aa618848888d4ca04300dc9294f7ba4a6000480c4d5b9946354c3108d4d173e356c6a880bb246233626abc5671a9f056c47a4621973e328c6a98d5710b21f4c31080b5095e301a310cd4f0c4223f26a7cb9f016e02ec6a78c069aaf18846348b9f1aae336405d8d51194648ec6a94d579ef6355c6034f7b8c4231a46518d53173e02dc90d8d509aaf06fc6a7c621010e113c0604621973e328c6a980af016233646a885671aae353c232847f173e328c6a980a90c42301a6abcb9f0152301c0578cd91946354c6ab88590fa647e422c914e9aaf2e7c05780a91946354c0588d5119b2159c6038d57088a448a6abcb9f016235440578cd91946354c8f48f7b1aae1a1422c8d589ef72bfc22c915c973f05e45cf8d51180e356e6519460973f2e7c2278d4c973f2e7c0bc9165180d05e65cf845b1a9a05e4a2e8d5099ab1994778417988b63534a2c8d4f173e33546518d5302f23dec66c4cd599aa116c6a64cd5973e328c6a9840100563e34254883b10b651746a8843b2206157c929846918d2356c055805b2642336425f8cd482f3328c6a980ab02f231a2651cca308be301a651d45b08ae328a3fec18d20421ff48ef545b88a2021c22b8d4d08ba508a8b2d165201e33628b2c0b328b5328e2288d4d1aa2518c0438a0724e612b48b28d551076227c76f80af10b6051c2b58c692272328c6ae81a108ba3c748ae546388f211ac9fc8c68a8c343146a9545fa8ae3da27bdc02b0222158c7c684a91082219c3e784bf1ef245d46344881809a3dec33f8880a8bb02b4a2dd21918d151669978b9ea2bb45746ac4fa99d36434a259c46b030a3ea404c80130fbe386c42b84b2a8af11ac41b883b1c36210c42d9455a0f6456c295847e87c308741f0423f847e008aa29c6c90be21c129ddd04f1cf604ea47ac4a911ea43b29c3c59927754d661fc904aa31b12c488a50a1806205947fc50998b324d627dbc567213242527abc7610796150a737c6cd116a416c4514d919a2a362c12b8ba69b0f29ac1ac8a9295ef0cd438949f58952463428949f3806e4e1a4f8c5ed13e527be4f78af713e2179c4fa4af78bea17bc57b49ef8bee17ac2f889ee9adb39ec011841d01fe134a151c46b0545129e023846b0902129c86a4ceba0f6429c9d64c7b834a06ac9704bb1801e3d5a571d121214127f67db8f689103211c89c47f5910235b43fa8ae313fa2ec405d8d86976339bca294ae395c633ac6c84ae3976227f45718d8722e231ec86280ab18312b8e4fe8ae301723062571cbb1021a009c4fe80b315c631eaa22c0cb09f2009ca22544f8cea209282fd0c30faa1fac3e6810702a612ac82f53bfa77e46a2675c88108ae35b24fec8811ada1fd4a2789fd1b0e33aca288bb10152514e8628c18a8a3055c7ae4fc180923f02a27c8811ada27f447e4e6f9102116c6b649fd9102113c6b6488193fa2ec4440921918f522064408d9127f239bc0598cea9cdf22046c881bf08be39ba4fec9fd1cde33aca278d8724e615b441d885b015251424fec0b5183222046c88fcd08ba27f26d0c46b006a022444f8da100dd513e05b80bb1cdd2206a27888128a602e46c354538abe3e6c41d885b110202aca28cf3b18f5220667588811f3620ec42d94511b0e486c0548c7aa8a302dc440cceb11022ec29ddc2992775513e7eb8c189cdf30648078cea9b43510c3e84d39857a029a529c7cd0fd6417a4fecda1052634e245bc5f5041227f2415c239116d0f8619582ec87bb1bc418f823b10550de6169832b06290bce1f082f307b90d9e1b3836106f60de44ba436786ce256c1bf8a5286cf0da41b38966949b0dec1b48a4c9cd339bc7344b0386b60dd41b68a5295371df454bc777152e2c0c54d515d8cf6356a80cd15d214e4062a26c05b286748bc0625211807a10b402a807ca29f453c90847778ea61dda79ec77b2865098e0218f3c849b098c12652c7837e4b1a684c5671a112b5e3428ad687b70ecc1ed4fef87f63fbaa25c5a30b1505be021816e830f010c0c3503581f240d25bed40316f9026e238809a9df3407477c466188e6198282fc02720bd1136978844ca74b4e9455c54498cc614fa889c5632225511e08584f0a88b12ac7a1904726493d0e2af8f429d133a247bb5171804e157c0869170a15300948548f76a887210c26b5259a57649627f0c04d0eba19bc33582ad0b7e3f82a13c46b284d4c4e33d9312a47f1f4c91f54418fa21f54421883b220a)))) (q (q (q (ReplayFast.packedGroup 6 0x1041438b65030e2cfc01886750076473c9c992ab02ea093c2c685f884f70974020827b16bd09762f1825d05120104143830705f62c5c59a849504ea140605b92c28513118458b425d89f618aca01828904ba2d1a144c04116760a2459c425d962e02e417d84fb0d360c14020828705aa0b4c1fa83a70c86178c27d868f0d6a0bec183820304e21ac434d870f04b913ee5af804109770a3459c44958d7e1ac416b82d3045a006c02185b686fb016c941429d8aa214ca12ec49521ad090e2288b4e82f31b1c12e876f101e22ac909417596c6170c5a14093807e0a74955404189222d1c33a80410126500c315869f26521834309817504860c1c17d826f00d6093c1848179007e4aac1be84bb0156018225dc2d91bf90df6a028f15008a2c2c013806723921f34596885b1fe505e60bc940506fa2c248e58b1286fb00b476187d50f9a500c9408b11225a2cb20bcd40316ce05e401a941f25022de2121c30701260bec02094030c561a7c306861302ea09bc35886c108ae4fc20bccb09163e009c8e341758d621b040ba8457096e46ba0bad40304d62d8c8178b35162e426459f412d80764bc2049c67500822d1ca01862b0d421a7c0bc835716c61aec35886c105a6024c0968b4f0e9e1cb40b18967141e05bc59f84bb048504b6a01861f08be04b20b3d40302de13ec7e38b3e825b4a44597814906ae500c3158b17005a3c4c39182a906f9024e33a8041168e500c31586a102f20d5c5b1861f00d61ac417d82d505a604f40968b4f0af2414c0ba8093165e2c5c06588b1005a1634789808f24be1c8c3ea8b35141e452c3f589cf01ca1eac2718a04825b04f4a01806b0e5a4d744448893102233d47c28b1702ce2cbc0968b3882f32d1c035862122820fac5a78179027a05cc0b48b17165e13e47c287d71c763d0a0bccb63168e500c03582d505a60ea41d2872326ba22244498891102233d442f8179162e01fc045808d23520024280912082f32d8c14e8b39166a3e4c9fd4093968e500c315806b02ea0aa2020c0410c561a3c52a404196be01045ae8093163a0104403867502870bec183827516162d1c03580ab1652487c2358b35090213ec42c8b390b1a4242049cb1d0082201c33a869516fa02e424a82fb060a0fd4358870f060e09d435d82d705aa0b4c16c87f51666221c01f822d01260a7409c81790e922cbc0a183d511f5221e58582fb060e09d435f86b10b722cd486b845b27fa16fc4438b3e96fb01045ae4b1d900e02dc9618806961f049c9f74a659c2a4512403cb1d100e19d45328b4716522c3c58b4a65963a29945be8807008219d4710cb4716522d7458b846b26662cfc710931f1685388601e8072963b01043478b1716ba2d7c016808b0faa20ec803844f167d2c3602192f0900f010433a830705f60b5c16988070d1e2d7c5ae8b171672189480f8b3501622c2c13a80251ca2022c59f87d9008622447a38232900f29943498a6516fa010433a8b4716162d7458b8b3901d642344038b3f210a010c59a4a658c562956a018b468d2703ac03a8b3e89f700fc97840418cea1a2c349869114aa2c345be8b1d24520104253cb29161629940358ea7165e2c1c16484a708be2d3a020c04107f20b5416c87f516522c2c59c8b57008e18942ac84fb21462db692b8b2e80830c1c1848b3f0082018421594311f452c763498b46961b2c3405f4b0f961611ac85c4b0d96fa03ac5878e2108562c3458e8b6b16da4d6c76a8c66961f4c845918b6f1dc62c3a990d08d162d4c7e016908aa11b2d0c8468b0a96cf2c3458e8b6b211a2d9a52ac69314aa4b0e8178b46a48b189459c4a5595fe1a4c33a8b47162e01ac0578ec30fa6216489c8a54a3d315ac3fa51658a7a0f3c07e87690d721352415c02b008e11ac31b848121aa331c8e4885704720c8c70d91651055477e023846b1c6e101c31b848121aa331c8e3885704720c8c70d825b22cb026440487c7877203a43e3515d806a4b0a888cba702c22e0a207c40f096924ce4c689330bee262a553cce3154e338275fcd2905263022204c0311d7e102255ec147195926be55e89a3135e268255ecabd136e1e244d94abd8f1a2af284bc3bf07e93fee6078d15051634ba7ccc3c30ed1306601a8f8b09624dfa09fcc9b1d162f7409f8bec97af2f5c0a58c2493ef30643938c148a0b00ec4fb45038a0a140a788c0b101d53a2e0ab8e8a9d03052c5e94cf382c2054c6794d5b81d603024b9c02d12e533c614c924499af11ac95e4cc788d6425a65ac0eb1ad132761498d2e93ef09844fb4be19d0232d45f0815b193932d67408145029e2fba60fcb831826095c5f949a98296051c626499d80624c724b9c161095e3fec073493b826e502a3c2c99d0c4117963c285e513591e163c289390bce24ea3c2c5ef0bea26a2365c9930d96268a1b4c973136e0da44a8425d864a08e412e47738f0a1dcc4dc4aa78aa2153466f499f8bc6177486b492b9346267c2fa893690ff21fc49545098aa63c42282caa70a0a142455c4aa79546141c5534bdf82be18825eac62102ca05445e94afb97be355257ccd5d1aaa15646a84283851e0a0a3bcc77913752b1e4d189a50ede269a560c05f263d2af63c289b4935f1e0c4d74a8b97c2307c0a88c4693ef07f4118481f903e27dc0b08cb493ef207c5ea49f1829a059466349ef88ee) (ReplayFast.packedGroup 6 0x221e4438147828e3b4a444caf315ea1e1c54a4887828e221c7e684571949221e0a3845d19420a4c658485d8e7e1a5c32a485590aa28643b78a1690ab1dec3ba8a3c900f290450d8787147d2016194833104651f86312828d0c751f2e01592608f570004866474f819613e42588f9b106e20f470b87ed1c763df23a4c30b05fa09d236ec46b0132429c90d450b907a20ec71d885b2456142a360c54d09e6429235fc02921791ad6015804900ce17b4926469b8ade159467746998a9a13cc42e42818c3e11ac14982b51222001c0008a6505011a4e2a691b48a6b14d415687530cdd1a3e02a843100f919e683d90a7241909be198824104dd184e02185a524c517e641b883b1bfe216c2a493ac8b7b131421345b98b7226e43c089a28b731dec3c889a6840f011c10387e1228916de02f85d9084503ce079811a852318941488f5a8a03011c9ed44ff8092489403344fb8aca460225dc031029e13e487944a78e6e1b0a24ac29319a111b62be8583060f1a34784430581024e1216bc79721a507760ee8ec885ab0cd438742c987964b62152c6d106e20b82144c6db248509ee1d08e8484bb1e6c1ca83f084871b747f140ff81fe242a108c0f313b9064e396935c82e7112c2a5910e82df11ac2348bcc82cf187c23b885482870a2c718409b85aa0b648c14075804a01c6a0687d50fd601860658cd8807f05cc5a3806b007e2ca476b8075166a05cc5a394030c5600fc59480eb167e010c0388b0b02862d0c024830705f605bc5ae82751fee0a1c24a403f82e62d1c0a18b4308ca01c4585940300ea2cd458382c900c200fc0218b17167e024e999809a80c3050c038809702e62d1c5858b430092500c3158075166a2c1c02082c900c22cfc049802b0bc6026c58b8193167219ec3128b63104a1f2441b912d080e477c127863502cd026e0159353013620e48ef406182860c1c1848071012e01840b98f5e828708440a18b28842305cc5a394030c5601d459a80eb210a010c59f4143828605cc0388fc482df0b5c169816f0b5e093c11a828708c5050e0a18b5d02e62d1ca018075166a01041838305007e3c548428045057e064c33d8f4516c5064e0b98b47165211ac0388b0b280601ac2408857094e386c5ab819301322cbc0c19000828701c40b98b47280618ac03a8b35060e0bec2f1868504ea1254143814302e62d1ca01862b0bc601d459a82fb060e01c413a8495050e1a145858b17004a39049b08b3f1652010c842407182e62d1ca01824300e21f2c8e68b17167210c4216829316ba228459f407182e62d1ca018075166a09745ae868500e22cfc9e082110b1a01b4586421196860a2403a8b3500760b5c169821104f60a1c116428982e62d1c922940284f705cc5a3825d16ba500c3429092842301d459a8173168e500c12e8b5d0d0a01c41088b3e80e300ec31580410d7e1ac420085910b6e4ba455f80711e29097603a8b3500760b5c169826b025a05bc116858d167e0a1c01a8407108233d4280825c848705cc5a394030c561a4c5948075166a1afc18385bf04862d0c2ee826b025a05bc2c68b3f25a24412121c24302e62d1ca01862b0d261f2c2e78b1716722d7414986851c41090e03a8b3500761afc18380730bc105ce1218455162e113c7eb8b3e81270c1c17d827525d101d613d8093050e0a2458b802f02e601d401e8b29054a2d1c05d8b33278201cc0228b4308da1f7c3e9808f027a0504477446d88e20b5416c8099282a2db2152c2890126080c872940282e70a2458b802f01260a1c59f8173168e09746fb9402851309ec14480b7168d0a26817827b81260a1c1018b0b005205cc5a3806b280618ac13d8b1708b62cfc1fc80eb0b3238dc594883b010211ac42d924508fe1204446884d0f1213fc3fa82a522822d3a13dc173168e500c31580930406021c153425d81162c5a0c3c777286a2a820b9c093040605ca0bac6790fe905ce22a8453054d024e10186bf0d620c1c17d809316ba09c40b98b5f0b72164c0ba93fd097627420bac09316ba05cc5af859304061ac435f85b9060e061c05b8175162e177414c842f143d061e0498b5d02e62d7c2c982030d621afc2dc8041168e1a1425d8a3882eb1ac417d809304060c1c13886bf02e616e45ae80410e2614ba049c09302e718aca018453168d024e0b9809308b62c5a049c17316be024c5a382d3053200bc0ba808b0fb222444028815030e4ebc5af8093168e0a64017808b0fb222444028815030e1f440b9817500fe080c18382fb04ba4d745b18b390c4a4b3473282ad0d0e1fd413d826f139509ee020845715fe2d3c5a1866f08da1d745ab425d80820c1c17d863513a609bc108c06d2781061e0358b3903f6189410890ef0c7e18ec0c386870fe9061e16a82d30e460d94a00862082eb2d1c215843516864f64585417381262d1c5af82030d7e1ac42de8b3f167205cc3de8b1682e7166414682d314060b54506806b0c4a0a344f983650c4205cc71940938126115458b4093889e2d7c3de8b3e8083061c5af817516ba0104143825d166a2ce41498291162e188401f80930c1a4e4a12ec4fb030f05d45ae862b0d3229520bac041050e09ec12e8b6523de18aca0185e3060e0c1417d82d505a62d1c310869b02ea09d400d8643074e4a4c0f483f482eb178c13d862b28062d1c34786b504ba)) (q (ReplayFast.packedGroup 6 0x4772596d1b5088a4452594cd6501d631ca073c4ab095a358a070c0e7000a038258fd09b27ad2c7666980c0962f18247624247848e092c01145ff8bfe392a589c46522d12c368938e4b13c10d0e586814106852c367738c94809711c4025907b1c3e062c90248ef91de1eda076c6850cf231a455580ed16191eae58986770c3e407c68987ab25012c4e68d8d83005e19fc8454b11885a45d2586c3b924092c2e1b8872e96130fac3db439783d20e5a27fc02509fd05660ac829b01192c1e4199312908f11949d68847082d0e5e1cb93f6960b09043364afd9a062abc6238bef11ee30f257ac3011e712bce03d82748f8b34945fb472f8da20a943e2872e95c309b430e4ad380ee4792568cea51c091b2638d86d71f85179e36485e70e092b269658d988b8736046b785c31b092b0e0758c78956307cc7144aa981d63022550c67b182d2a560188ff8950703ac6a68d6894eb31bc15a8d2c93cb0c04188827486130c244f2425d87860972526c375149927163bf89c494e3052ca224a658062101a531c33b1cbd077619981dc849b0aec126405f80be47ca1dac6d707692956169940e948f4d949f94a4188e23f8251fc67b256528f601a93e4947300b499e49e586024dda4e2c675160926460ab8f3692eb15c475b48f782ae23da487c02f27d10ef61de832907020fc245bc38b1d7122d60f88582915734a41468d0e87ab0f5431048a9877e4e5a451c1ef00f921de1df82be90eb3afc6b44147828e2f5a426d1b3017d20d60a08ca4906735ac63582b51a5120bea018b6a905b07ac1d7481d85fe3932152c3190549206e3d082f1103307a41d6480f9a1a30223eec0250fb9202641b8e1b20d10c4e2a48dfe861f1be418783130dee3c9a3e3c67525ad096e3e3880904b520362fc92728e9f38746334149829200d43a742278432089c011480b80aa4e823b3d06917fd1b7e15a8bfe8baf2f6c0a58c3887931a1c3408d9e823f047c1ac837112e90c860f883210356150c2a083c92816079409b432188b2316416c801d022a00f405d8e19101607940ed81ef0a8240d4a0584a1084616dc2e981370bae1a7c38f8e710ece0c8420891ff0dc21eda190c3210dbe1eda405c1db0a851e9e27c814b1e851cc641d885b27591bd625a84a28dab05a4366c1a1026d1b1e2c390148bdf16a460945bb805646b22c3c2d901a246da28ec19b255d146ea09894a8a0f25a431042eb8d121fd211cc13d201a207a0aac2eb02aa08e2271ca031c9619aa26ecc3d1bce3ffc6dd43e18df21bd44f043d990ea14421ebd0f71f150ed63d382d4873f0c2c2ee8e9a8723015412585dc86ef119427691d308fd0c8636c859f0e250c7e2158fa285e7051c7408c0e85e30cc476542ed83de3c0a175d29b0472058c5f642e19cc213942748a2c858333842af8cde84bf055c60742398472054c0ab8c1c84734a6c5f342099d22097a028c05125e5073e8c5884c81e303d40788546825f0ccc1df82c9062a03d42a340f395a22a0c190812f14c603cc454880d04720cb40e78a2704120d5c83b8ac305822b4c1bb835f132229d477482eb23c61aac4f282030bea20cc8228a4685830cb41ab907715860c8486d839105da26444f2820306ba17d44054209839e289c0978a6304722b4455d82c1073e3efc10442c1839e289c568812f14c603cc451887715062aec3c88ad30f621b1c6ae8385073a29d44c885070e61073e11c8ad1025e298c07988ab1d062a0c55d879106420b0417087b11aba073c4c8838714ea0ecc1ec42e18582436c17942c186ea0dcc56990db132108e67928aba81e72aec18f8a8315761e442718aa9065a0bc411c89e5242a2b0c10d822b09ba03cc55881db0da908e626e8239156104be5688abb025e08262718aa8825f2b4455d8a830f2204bc26e8ab109d2243c160820913ca08e603b8e6284132b4445a85e30d9a0b6c1908209192e17bc5618acf15921b942c38ae1148e08e4417881b05c2080c2dd412f95a22a0c55d82c10f2222ac741812f05e726440e7c1cf05e504be4558e8315a213a448782c10f220c8411c8afd05e60f6441a8a47138a06fc1d88a7501e204bc05281b685830dbc1b8899115a6138c55484dd0a3a1b841604391873e0f82192c21d23790c7e274890e85ef0cc41f7420b8be2082c18e42c1896e12745584239876a0f62102c5f7040a0c72104ca6315a208e417b820884730d5c104cad10bea298c104831d0f1e2b3c18f8ac9064a1b24170881d101a20cc52386650492206441693d304be08e403181bf0222243c8b982c085ef22dc56982090bea0c941b7835906da264453a8a27071a291c419880f115648543b687910f1e2aec567851b1d290bd6194839107dd08e611c8a4705ea0bdc45b83d715a60d641b68a75071a289a1efc32107be3a4ca29480b906629d41c68a468dab150c72b431f863e08ec10486d510151f6e3ed808c943f40742134a1b9242241250cc88717b9285e81580a6941f07bc7144095812a192c1544a0d86520e441f84a058df2092418a4a038cd6092433749fd94fa2b341af8a7093e7162401149d38d1619aa4e8c2b51a6921561b28940900f215440349cf9cf622524e5c9fd1ea926e60d481f6921711ac9a048fb95d62bb43c38a8e91df198c3d848b187d63e22449c7d310b24542446c2931941107e37d86f9083d) (ReplayFast.packedGroup 6 0x724642458f88b6205c29d8461015211e40758171176d14ee2308d8c863b03ac6e242b381860c7415989c1102e116c3f7853b1b1e1724697453b8a760724635453b990614ec64942b3863a163c378845918aa31241598bca8de30c742c788170de21d9c51f8bf9248e423a51fc1c918591d9e0e48bc28de3205c6258767178d163e22d858f0de1204e0e48d688b1f205c0e488330b1e31aa378c8170ada325c6b1431d81860fec40b831d0de228fc2b38bbf102605c460b91a910b2215c4378c11209630042d78b81086a2dfa409c62b0ace11941fd8479102603ac61384f32352216483a8bfa977f0c7437887c3102e28fc18e86f1179230242328bbe979307246134bbfa11e215c42193c921d928fe18e86f1181d212614f885c8fdf080c255815c8de3116c3f788170de205c440b46f183921bc23f7c4f101522e9a278c8491b110c7618e8c13102e1fbc2b384f101860c7423283fb1712010c2d78c170cf628fc8d4885f0b56470c5c18bd3086a013c13581b1235e01f4a0b92670a8e0ab49694b898c5622ae23c8aa89027159c1018c2d211e3c4442c885710b62e2441c88430f9a019a3f7c31d181d13c618e84f10f87116460a465b89ee2c2a278c31d1812205c18e81c9181d0c7632d845b063a18ac23c80eb0de10c7640b817108b6205c85d8d6282bb15b4232847f10b221bc0ae885b10a6055c085906d01c20c74278465b990e1f0c230845b0cb51f0e85f8816898315b42608bc88b2f115c60440c38186115c40b859725ca3022260c4c102160dda378c0a91741196e0548bb68c53187c232867b2446217c2d5865b226e00ac3e18e048b2f117c06143d5806e49748b1428587aa1fd2061ccef018612cc142458f8de2387a259c09713810b365eb8546856748ec42b8e1b20d2300a142ccef0186304c67780c3050a2f020c9cecf0326204c1468fef1a7640b49df84f709ea0acc2c7859705990a163f788ab086a205c3148567096633bc061846508f2425442c8813177e2fcc5fc8e69054e07ec31292cd143a0a14156857d067e4a8a5dfc465212a21641fd8bd309f24bb25bfd1af02ae40ca455c629096633bc061881711562efc2cc8bc2915711e467780c315511fbe40b8cef01862dfa314ccef0186303a259ccef018630521b1c0ff0a8d030e22d87ef102e0d8c0618d0d1a46408425988ab0c521882455c16d115634a40fd923b1a83216442b88131c3643bc83d833f270112ce40b8d0d009a12cc65248f991f2468a686cd23015231ac2ccc5991a19348e0e48d0e8fdf116c3f7462982ae18a23f7c81706c61fbc40890211ad120460e48d228fdf030c0548c768c530b7c0704363902e18a422d8d8d1a2a1fbc33a86870cf6350414686251b1e38441b190791b810d8e6e4875d10220d8a708c04d15ae40646c44d41809a350456b90191a8d1fbe96a8d628c53030c0548c70818718a423c809701851afe040846507f613cc840939a81c3159c255810b1dfe1fbc0704629902e1afc0b88e110c51064e14b81929c23205c2328b99223e2e74409846507f602140fd828d0c4a4b34877808322160ab419f8b8d17224a8c5d44629902e1afc0b88bac821f18a44254067809200ac7e0924d00ce043c2034e05809a488c33d885721aa386c12d907a9bef00648414d258392205a686d08f006e49723b3d16310ae386c3b34d0788b23022681c0a918d51afe40b8d150d7e2e9a677c459190e11846044cd989ee39ba5bfcb7f0d7e2e0a5bfd0bf16fd32c622c8d629943116c6b14c97a5764eb2643d2e5102d2ce642d87cd080201240158feb1671020e0419086983b11ac7664bff88d646d240bc81719b92fbe42c8ecf1cc90836017846503f60a2c106808a97cf154c76c4bdd88ca022c76c83130fa12e7e3438b9e97af1d742c18dfe973f15949424b7d8abe2e7a5aec66f014a150a40bc81716ba115c31e4b6d8eba15f240bc81716ba2db466d4b7980d611e481c8cd296db1254315847901d64d4c62d4b6b8d0e45724eec31113ba46ea5b3d3b102692d966848d0696c70a7c8cc4b5f819e46da40bc81719ce11743674b5d902e2f925abc035262d2d3e23292ea968f1a1470848119022210c7d28e2722092d0e2c18540967f1624339481788be205a2e4d069214e488a202c4050b92101a56bc5f91c6d290642c886f0f4d205e22d8ce108f233742328cdb220e0b0423f46f19c36215c91d46ed895243aa2e5c68d1481143e279854d0a1d0ee67d489d28573167c2e540eda04a151a034cad70cf20ee486585c500924334456885b0f9a217c3e086f101da0ae412c881700d21bb42fd425ba19608f48e38cc70646096a59dd039142d2ce6015806308f2216442b88391086101c926843b1ee921e601382ae8f77498487585c98da61722367cbe50c7b4314670463b804e12662af810d1f810ff60b28f6484a71cb431e888f206d0946023846b010200a48e48cc709024354128825310b2215c76788131c36026407483b90f760be440b82b903f60a3431290ef0c7a18ec38c86cf0b1e21e41fe8015093241d259ac7331fa10abe023846b10ae216c70d87cd1c5602648968f7905620abc0748e24966707fc11a42d18462006c0ff86e90d850b3e16782d10f710b161e686690589180612286011c9507163448c86838707140e581c703862342597d4050b9a))) (q (q (ReplayFast.packedGroup 6 0x12fca1d40d781ae115c0e4825588ba35a20e4c0d70392115c9de94271a1e35940178bdc84a3458440b420fa78e205a0e4c0d70066165a0b8c28b08b234d206bc1711b1605c406b8d63009a119422c8d8d1a2a0a6401790d10fa2386c4218e2b20f60ab40c1942726da36243fa86910eba19c42df8f910a8d06561458d2882e3431406bc0d7009a00cc2328413018600fc6048c13181e2c6c22c8c15284e30442af923b10be215c4348e1b1c5641ec15681831e3a27dc3fa8687020a07c46ff4105908644142df915b097e10d422c88250ce61d4c3b1879509c237fc0829157121904269a78418820b10d48d7859f0c1a37dc25140d788f200cc7e240d5901a3652019c45f0065026618e8c9080d311646c64033806601a429d4033810e119420980d500664af403340338c5611e406a80eb00d231c405a80d500d200cc01a8465257a0134040840116fe080c1fd8413174e0acc6c78d8b169a2d4412d86750d0e1fd459c926b08fe3624a2b9135080e18b426b884b0a4e1494756809881ab3284034c413170201a422d810880d301a422d80870826035440b8067241a216441c86291a06483442b88431c361a142f1862b08f2025c9cd8aab220a0ab42df8833284a359206ac0b500d3116c2098069102e23dc601406981aa01a422d80ab08c2321498c8b8e81ab1184034845b08ca44248b88bb680d3116c0438465082601a440b858f02e24af45d0406988b611940df8a41020a048c0558069257a31aa034d20d10b61f3442c868508ca0fec040804d21aa31a437992bd1a522e8459e802700d2019406a80d6820b116c01980ab020a31ac98c8b8c820b080c91d885910723e6c5d08b41167a21e469440d7804e0134040846507f612045558b13238e331c42b885b056208f412c81051c361f3417c80990ff2065434c86c104fa035a034c6852196009c8e38e2f0bd2319459b806881c71d94337404b89e615348eb91b0806700cc0258c710152012c5d3804b01c6104c0198c710156205c2f18d9108c21bc48bb40e38066021c2098067015631c4025c45b0066104c07181c9009602d440b80a908ca425442c883924da31aa025c1c908ca104c02580ab102e425442c885b10721f3493688468097083c02541c988ca104c0e480b5102e425442c883901523e6c63141c988263184055881702e207245cd420f88ca18ac95e881281c7038c61680870826019c055845b0066012c23c862b18d64b547cd91370d0e20ec56187f510b649ac91a8b2881c7021c2098067015600cc630404b88c231da019c0870826012c033803308b6205c071820f0fde358a107c4130096205c04380670066116c68a80e388ca425442c883901c649b4084c4611ad1038e23088108067021c209804b00ce205c0268465241a1a14866885910be215c6348b131d9e1fa440187c10b8a116c0718033257a3482071c56708ca038c2cc91a11a51038e23292bd1a1d012e071804b021245c42808d8e821330b4071804b0cae45c45a88b4d1a2a094434387f524d613c2071c45b0096038c05a8b9881c7038c05a8ba081c702d451f404b88b62b5c02684611e0235a2019c6f31c36013404083fb0066164c16787e10096042416e8255041e17ec00884d901c50a36312828d168d320e63280eb1a5130b622f8b7e984f32d463b4b7f88b62dfc6b18a4196fe290422d8ca4980705c45d04c0182c63d725fdc6850cfe367a5ebc567102d29062328a4122052f26520848096ff2f245bf80870826019c23280351c7214ea5e4c413170334945bfcb57170218ac23c80eb16fe31c25dfc0e721d52dfe2008b7f01ce17e489a4b898cf63f7a5c0d32f15ad135e42284d695af02d456b4b7f96ae2de65038d8895af11845d64a3f9c6e515c56b8ba8901320247cd48139026343a423cd0f20162e82409cba1213e35a23f7d26d28ae49b42fc8d888de31a146c646298b223e2a0aec62b08f203ac0ae44b38eca06ac2a34405971a03ac5d0425b80560124232848121aa43ac12d8857288633aa159c6291ac505768818c7080cf030c40b82b300ce10142c784b3182616bc21a91af094a1164101815d182912ce2c78817080a030c15980670966072461444b38966119484a86f117122f02378c7ef0bde1bc23f7cbcb1e2230aa378c6f10d1609ac23287ef053e232c5b1872307420e2474580e71f6d1fbe2b384790302055425a857d286e264a378cbc104d61a2c85a85a100d60934378829f11962d8c7f282e905c61cdc3618b79207a131c37a46f190ae210c135856708ca11e40c081550de216fc20b8001262e3022378c68b0c2e274c74b875d0b061afe142897a8b1f030c159806722d9101606182b3181e019e2c78817080a019c378923b10ae386c83d818310b2210c42f886910de189435f856708b6456c25f81c91aca151c0ab87530eba1fd4343872720da13643ca46f188b61bc23b3c6690f5d1bc60e48d2880cf116c2c7881700ce072468140678b1e205c232909510b61f342b384050c56195c1018067198a2e82033c85b0f9a215c4218859107211e407580671719163e40b858f08b6013480c8d63101a36222c7c45b080a358c315847901d631c2202c45b102e163c20284611025101622d84610cae080c2b6804d1b8a3cec423885910ae20e470d8e1f047a00d4202458f88b6163c40b853b08c2) (ReplayFast.packedGroup 6 0x62442c8567164a2c9c04083fb021e3012106c0e1009a104c08281bf00ce00cc23c83772032101c6248c45241a0b3442b410f821e41d427a820d0a4d101e08281bf01c2119484a8857009a00cc80c8479059a30421bbc033080e303a070c413020a06fc033803308ca0ddc5e3909510b21fa40708597179903860198377178e03845e5810508ca4254430880110b6214c42c886f0ada00cc0ab810b095648dc83684ed0982060c82b8bce81c3041420981bf00ce00cc1bb8bc70c56119484a88611002216c429885910de15b4061820302ae042c25580e11e86074c7db92890cb50dde0198377181d1056346866a86ef0ddc0828413037e019c232909510b21fa40198c1704be4d248664377880e041420981bf00ce119484a88611002216c429885910de159c019847906ee15f40ab810b0956149c91b90f92512074c7db86fd030631441e987231e0e334a1bbc10508ca4254430880110b221bc2b38033182a097c08584ab246e41b41bb818320ae1fd2203c459020a23dc20a42dd8ec622ea093c29f08dd041601982dd020a049c209881708ca509c608857304fa37fc9ce87f485bb0b740198479080e18ac5548bc0880f041423c803305ba117420342dd88ae04160198c0f05ba48ec42c8839020a49cc20a42dd8066041416e8c0f0066041498c8c0885bb00cc209881708ca17242af847f10b220e4939858f1709041608280330c76303a082c0c305ba16bc09380330bf217ec315803f1636303c5c1855f247609ac21a91af284e217c42b8c1110d2386c42188251c3e441433a8691055a16fc3fa89f70c360a2408242dd8c1a1164024803305ba304c7b5920c8c1b00cc2fc8c0f0066049c20985fb0c56304c90686790d0a31a42af885f030612fc89288690a8e1d4c3ae87f513ee3fb22fdc0330f8517e6209881700662f040578b828bd315349b84407880e30aa2e4cbc7015e2e1a2cfc4f9259d049e0198c17024e104c40b859f00660b745e085c917f1167e057803305ba4f745c1459982d20d2409b41278b321174093441580663022093c12708b200cc20a8c0f181220245fc4127824e012401984591e0230222cdc01922bd16660198c16824f104c40b80af00662e0a061c0c3024e00cc5f9453b8d123202293c4ab288d083638186ff046d043e27b810e8187030c293855f0a76049c0198c0908b208322cbd4212199163e0578bc28a771cc49364527841a049c019852588ba303a20ac03317810c7633f8c1685bb00cc60a427d9932431c0c184bf1d5a41ea106c127018600cc60a8685241a164c42c8ecf0fc22fe2093c0c3024e328c106827d063a049a166c84322b612fc70d907b03060b32167c4650fbe211442c9454824f4314106812704fb117468a4127859e0834061803308ca09f47348d1b0d0a483484487db10b2001c09e81271a82327a167c20d08ca104c1678b9884fb342c106c413041a030c232825720161f248e287cd10b611fc23c80630bc611044218415233a16fc2f1827313c614ac36c8b0109be237a106d0c504fa030c5d382dd18e201341068d2e85bb00bc0198413015e205c7fd82dc84fb117406194071b1a149c34487f504fa31dc026820d1a6909f60178033082609f440b8e6905b909f606194070a4a367c017803325ee39a413e8d948a4f119401780331cd24222292c0c3006611e473487aa8a0311bca2b858d14c911be34691888833363c8808d6a87ab0f3c69c42599c3239ca11dc4650fa21f5442187cd107646747b191491ed2299411d83230b0a1b4c2cd420f8826083a0c9c8872509030e01980c303262fcc12c8b4f181d09660198bf308ba00cc23c8c1501d638dc5e094570bf230420c9c2590326030c018846508ba43b468a42598326030c23c8d1b01d6318473393528327030c20c81930062119422e82590062119487690ad174d064e061841907aa4d4c018846521da11740c943d58832030c2098501102e440422e85250fea362c209881708ca15b476d83d5050e0a542c6846e8a4b104c40b845d220200cc232856f1ff63b6a280c419018600c4232845d09e302bc24cd0ed18e112062548c708833030c3de8401006611e46138e6926a5101e0758bca84b343b40c9c0331ff5030e0618259080e00cc22b8c0f16322c545f98c1707f6116460a855f22ce488c42c819317f1101e0618419080e43146c7446f90ba188220cc4070832431468a4419880e11bc017825908b200cc2328d8d0abe39a476c440788ae096216ec46514610b3e1588c6084b3030c6b580331812119412c8d630abe188a12cc0331812343c487825482e320cc71540d78e661eba061c4650826030c06b81711a1e00bc12c8d6308ba35a49de82cf08310966687802f0abe09620b8c4650826101c0b882b10832117401982dd17591066017846508260a64856908b04fa3b643438ba90ada1fd497b881682e3101c232841302e200bc0578459102e15b476c847f053221646c687d3218105c6017846502e22e9c2af8ed9053211645d64171a15a0a640b84407a18a115c68a431d80660b7673490ac81af030c06b846518d6318401782dd1db2157c17cc45718e10b7614c845918ed0b3e76c856d056702bc40b42b1815e094213ec46517cd030e06b80331812104c061803317822fcc0578b830052126412dc457181d09660ca8ed88393)) (q (ReplayFast.packedGroup 6 0x14322e0c29f24f9143e71e850e8b73427432a459782a22f6a2c7c7590f59147e3c6897e8a0300b48f5406788ba019a27fc1ab1e1d13c609a813b0302147c1c5865489db11646b044df8a9e310a033c067002a35f2033c45900cd135e9108d7e89830a3c69f44999d7219ba237c28b1a59019e237806688f702bc66f446f802a3f5c6b0441982b6444a202cbbb17690e664a381e914210c4e08f897f1cfa25720d7c1ad035e14147b092e124f90b3e1d1839885671c6c3cc874a85631e64869427d95ce19b213cc2f507de0cd411dc2330b1214ba092c93d127217c449f409381262e92061c75d0aea150a049cd8104ae344a033c461002a114c60640338616392c74d40158126019c00a8033024a030c64e8c6682bb2fec6cc4033824a00cc22c82cc8187019c91380148127115c01940158066005423280930fa6216423f855f0133115c5d340938126019c76180152662019a049c015175a1164019c03300ce489c04c40338066019c04c80c301263afc63340938186095404940c3a65e026623c8099012e00cc00a80be8133005404c84790809026622e8093813208ec0ae8d6300ce09e4061820308ca2d446c68b4d012509e613c8067233e0c4c6d080c31b1e057c4408d8b0d02188442487f484f3019c8cf8313018600cc6d08bdf0cea368409e829f0caa13fc12783891da10576033815d047708ec00a8ba6847700545ab8ba082bb058415840998132358c0338161056209f404cc15d01322f7c033415d80ce119487387d310b2057403390e7002a030c1018b5704762e9a04cc0670132358c0b08067013242a413e4099813218ac033846508f200c4075849881330acc04c82791ac50266159813d2806019c061847908262d5c04c829f059e467c33a83130caa1cfc20b8c7116a6054c4438817071246fc94e8345045d105e3fa86891b150c4e03380c30b1a16a453288371082210c3e786b51b150b3e00a803322210ace167827d056342a4033427d802a2e8211dc8af0475083e06786a683130a1c91940d99ace03ac63a4015802a019c20980d90312115c016816102a6205c0578d2f193a31c414093e72116363ca2787d083130364033846508ae062401680890fa2083ca13806f06263622107c067005a48fc044418981b2115c0338189041d042625f92f902110366033841304fa0ac406c8161110e057c0a98d630c42205ca138d652492068481a8f6c81b30ac4026827d027a0054061803b00ce1194018933326a60a1c1498d3304d6221c06c863714ca20dc41e883b1c36210c3f6885b20f6456c9d684ad0306137c7fa8134856309f40338413056231ac0a982b285630054315806708f23f341498c8284fb0ac40338da108ca00b413e42b180ce119420982cf056231aa167ce0b00cd005620b82cf002a11e422b8d69184e4ae432c4417859e019c8628d8c86ef059431042cf88ba0b3a107c20f00cd0b3e22c82cf002a019c0af816106ee358c00a80c31b1616a4310829f10ba12143fa43778826019c4408153102e05840578c70859f1164033841306ee205c167802d01121f4470d80151a5241a41064377859e358c033802d08ca4322167c06701ce227a092d0c500cd005600a845900ce04940b082cc84f305840334125824a005422c8279059b115c6c6427980ce119403784af0a9215343e88dff1b29049600a845918ee104c0578125102d08f60b09372831302bc8628c70824b4f1c03340d58b7225ea00ac0d5002a35a2082c1bf0181035600a8105284e0352082c479184e005622e80151ac604141bb8c6a820b019c2328413015e205c01690c8802b09e403380310186041413585e3007601fc101846507f616a40c4804d1b424d4c09e82871fca08c40fc80151c36210c3dc8e1f20f64414156823d030604942df87bb0cea04d43368cb2802b019c6d0804d006201fc1fd883710ae3da49d6801509ad062603382cd020a019c01884650826062431082cf09e2205a167c06708ca4404697828f27190626061826b0b521a2c0338413053e232c5b1885d07421fd41c48189102e02bc087418980ce00cc23281bf0ade0d0c0374105831235a422e810484fb01bc04485490fa21f4c6ff82cf1ac90626082845d1b3204140c4845d00ce36842098d9f082e205c13e815f1ab109f65b080671b4204f40269403018600ec44391a5237e4b8406c86890fea09f48a18d95094a517a06cc067006201fc061846507f622b4875847b10b20364859441782a63682203c621051e34ca0c4c10508f211746134105831204146b1837780ce11940b084af00de1f442a4854d1bfe35920c4c105031209e60338fd71b190626033827903120b367eb8d8e84f3019c7eb8d8a83132d5c69780670062062434494410fea451c2e58287051e362428086208313019c6d08031009a01fc23283fb115a2aaca0f90eb10b209e400ac0d9002904162098105102e0624106c0af18d506260578067021f3f5c6384105820a359c03391011b1504160338419020a019c232810f0cea1a242b68d630fea11fc86488570002210c20b8ff10b7e41cc6b2410fa30e019a082c06708ca15b40738ede81c306fc4e0406780ce04140df803308f2115c060803311561174033c413020a06fc03380e1009a00cc1bb820d219a31543428b130b8a17042328c4b212a216c42986dd0316) (q (ReplayFast.packedGroup 6 0x58c626453586ea26621b0c4ed2296293452c836114dd14c62988aaf1b9a50a46e4453198a230bc62685bb17150dee4c7894706ea25da0c3c777030e2a5c4e28783153d0db629a837b14d60db4549450b8a62142c6228aaf1b810dee1bd837514ad14d65008a3506e2284a298c5590a9a37245578c4c8a1715946288fff1b9913de4af837b131d13d6806865489db0f4c581914a89d7264c4d184e711a1130e93c901d084111ee6f28b6488df05540c089ae8053118401444058fea1c046c543438bd248d216fceb9240e0d3a145c68d1eb23cd2137c1ab0eca151212bc4430841081e0da929f0bb2199459d41fb8cca0df20e2c27d0622133c56040c99b16058c3104029805203220ccc3cf21a503260648d1282874e9c6a840c98052303422c802901921174237802f080a022c3ea883b1afa3e346b0414180b63f6c0624117821a45aa014c45d0052345401490c517e500a60648199174e00a408b8467033200bc2a98ffb1db1045e01481990282045c0238143243e38d43e48e1b1e0a0ab46c4830705d5050e6588d8b1fd20ab40e24117822e095c01481991a5e050c6584117819205040148199022e36240cc814123d21d7420a85cf1b15045e0fd8c71289a0ab408b8d2e83f737d47f482ad022e351a0e4c8b70275071678282070e9d06668628028822f00bc0fd828b18ce3b641a187d88053303c01484f30a9a119c16f8141038a016c064923510ae213c08b85cf0392274a08bd23510b61f3460f8f2c8053157c22c8141038a0b7c064802908f6016c08b8c1f182230242e78f1f1f1a4c7425484270fea20f428584bf10c61e0c27541178282071408b862b28060b7c064802908f606fc94f805b012e019c32b8c131fd21a2c2e782bb057a274c2138c1103520c243b18539098a40f42ce826f137a27ac30b89e9066a0cec2c289d911c2171c1db80e9110a1fec0cc426f95a609bc0fb813d11ea302223dc0c90189045e16f847b022e48d20e4c1c9084d12c625f853088f7071416f8d071f7620ec42d84fb1f7621043e793cf18221fd478f811117c90d0e2238fac85bf03245c141c5819202fa08bc85b0f9a045a0cac46b1c36213c29a913e828305040338d708283188c7eb86fe81930654054845d068603240e28aff0282360436c8d12819305043158067038a0b7c1a18bf715fe30f461c859502ae3e2c258883d1c763ef40644343828213b216fc14108f606520e2c6b5028306540548141032a2fcc057845d08b2333c68a87951a1d05060ca80a9098613dc39882df038a2bfc01783430b2a32bc0a0856d11ea11746c54343837e2abc22e8342838b1cc416f84f70986116457f8d67005e1ee422e84591ac643043e98859038a1fd427a83068f7311646b28ca526ae4542398c4f715fe130c3988d0708ba303c01b81bf0ace1ee4936883d1c763d045e947b997c223d23d5c0c700451cc60ca80af17c913de261819500ce13dc37f862327f2205c01b8d7106861cc237fc0670a4f11646af44f7815e0652261c19500ce02bc22e82df098600dc27b81b119a60ab437f8aff0f56149c7fd91470fb21f5440a883b1f6a4edc6a447ab88ba23dc60746ff88ba00dc6b88d57181513de261803705be117427b86ff15fe304c6ab8d8a8e63159c47a46ff806e3ed4420883b19ea216c44b90c125b513de22e84f70985149e2b380371a9d13de03380371ae24bbc87644c385be065422e80af098606c422c8cd309eb0ab46b18c091a52056c017828b011243243ec84472615130e16f845908ba35946b1873118110b7e0ca845d015e1b3a064d26d107a218c3f6803720fe13d427b85630b2a27d408580c905be3062064c5631e324bfc29380c909861c0437f905b10c91e6616f84ab021625ca14ec7d71c761ffc3e8884f02b6063423a829d252d002e00590108f2b00c46ab4731805e119c86446f38a863ae4a0e46bf838e232207dc18501f5065623081948b030fcc2c086be832b0654060429da0760a720cac0b503291b4e6d18d3d1b5e172c65c46899bce37c46e38dec832b11740ca86890da630343e28aff1b021b669368d7d108233d4696828b1f091b4e276819588ba116436981950db11b76279918c8db331c47eb8c6a832b1b6436986890dba0652378ccaf1b26053c8c290e88dbb2bfc92a8d8b0062345423585951f6a498441d82eb10b617148a88d888cf32b0418a41958da611646b18679032a343a33cc6791a1d1b6636984590de21b6408786dc8db31b64018888725f51b6640786d88de31a2436986dd021e11ac57f86f324aa1bc48a387d310b21c0c88c8df88e0700c417593608de749ac92a86f108d63b6c2a98d888de3349c68a46dd8da611644078c6b0db3358c91f808b011a00bc0b28d1e8da711646048bf317824084607468988ba1a2435ac0671add1a2603384590d121ad46af46c1980e378235ac0671ae2019c92a8c6c8d132f146108c3320422fd233cc46b16f9196e2a9890a8cb3392c3384271a42209c418084ce8c7715342798f3f236118de5e08c1117a6032c44e462d965635ca311c0671815172e06585ca8c37119c2358c8a8c1b0a7c093868d0e7e138c1d783a70eb249ea2fdc54f09e63eba2f4c85910de17a207bc0f7062917e67b980cf0045172e8e087a68b930fac2bd45c58d1a1cfc458409f855a027c2a2450da15e) (ReplayFast.packedGroup 6 0x3041ad8243043a0494272858308dd0d6e37f83f3005200ec02a8f1510020d6c3b946ff87964afa0fdc029023e00ec02a8f1510021bfc0c0817f03d207540f587b70f66090c3af8eb90eb24ed428e81fa8dff00a432a811f0076015478a86ff0e320f940fa81df07da3c7439882430f9e480c4e7473183be02bc02a8731101e21266fe807b28161082407c055007601f42cd85b50fc11cc68df81350e62166a38cc6ff0052195408f803b00aa3c54400845902aa030457a8f5907de4b8417a833500fa0d6c09286fd0ea60a2c3ae83650a1233f465f90631b750d964d2896112de0d9431046ff8052195408f84590dfe02bc7c48719048608743d787b71d72078409b881f024a1bc238cc11f0dfe00a401d80551e2a1c643c1c81f0ee7211c3a9ceb9240e392238ccf8900aa20048df87190f661d7c75c92e10b3604e238cd1bf03c204dc09a8e7b05be166c560834b04ce39d237fc65500aa00a401d815501821bfc121821d0f6e1bf403e46ff9eb21db401486550076015478a8801040618ac1ad8e491082354437f86fd05161d7428489a512f625844b7871916151bfe02a902722ea502c6fe46fd8afa11b43ae80a50b8d0d6e0d68eb90cde19ac05281350b3603349a241ad826e04e40d681fba5c2166a08fc459023d069e6298df9218a37c208fc0c5017e047c346805b03f60d6c29b81a686b70ca40ef90611de1069e12180c5017e047c344868d03ee060c0d481a7033a207c1a6864b0fea17943b4835b0d563f2a2f2c77327650d6e3fa867500b61d4c33184270bca12fc1ad880f1b0107ee06280bf023e016c29b80c5017e047c34486fd03be07ec77846fd83ee067440f834d108d1a2602d91b30b0b1994a02814d88b2110a08fc029017e4a7c02d80c52896195422c8287023e0b4c1218227043a05342c286fd02fe3b043b580cd0262034481e82e70d861c8498286690a5e1394344869991f61a64578878f15251a2657c880f0d111bf6121837d135e207c0ce929d077a07da2c2c2430f6e1eb40f481df1d7224ec12b414d80b607ac0fa81e1236605341be81871d7219a409b940b084d0df66ae8585024a13920a6c05b23660df43d7411f88b202fc02d80c51096047c76081d503d61dac0a6934b0fea0df454d46998f161e243c18a90829b016c69c817f027a195414384590052166c09d93b51d721aac33594190e1a0532272cdcf2716314a189ca5d14b61394479414d84ae106c8938efd0d32241c06d8a5c823f212c22c8029017e03140a6811f03be393c778859b055a418409a8335103e04944d78282823f02fc06281bf0c5607dc0ce881f069a1bfc37e87f50c42047c18989630f16259a0a6c84b0caa00a405f805b018a06fc31581f503c246cc69c88491bfa4d2c4328e49281605342138669030d219622c929d1d72061c6ae8585088621764c792a712ed21262cd8848909700a405f805b018a3d64425817f03d207540f5876b0f6e44cc9a5859b0275212e06280bf1e3e3d6422c86550052016c425885d1bfa279410f82d90a7a1cc477587b690bb00a405f84591eb2031478f884b10ba077c2cd8135103e3924221886110c7263c4b5836512bd21862218d511aaa154c4c34149a80620bc5988d5102922dea42ec0bf1eb203140fb9133033a215640f8846909702fc06281f503c2110c8ba8e7b109304d440f8e49108f1884420c11f12b6259c1af895c907b02fc0ed92be904b28d45198787142514de0fd876a86ff01541bf4179926e26944d189a7125605e44ac437f8cc6390c213437386fe0dcc540435b904a0d6c2cb853715f520966a88d550a6f121c233853690273bf41b847f990121fe2408c0311d5d1de656387738ee61de44db480f8ab215946c4480d80ba15ea404c8891e7a2bc43ba8a9090072a1454884e711fd200637d92988ff30db46ae40d581aa35423f7d29f061d1fb66c58c13251e359a3f4c0d71fa21eba2b5c56b0abe37e23f0c055225e09f420d825886e30dc46c38a7886e31f841b8836514d91f86528835f14ad1a6634c8dbb26c630f23efc34b05bd1f3e11386548e572adc55184e7120d14f617f81fd02a208ca141c2831ab90df6334837c882f0bac20b8283195e304c6b3872b0aca4aa2141cccd1a962ef46e78c5300560a0a0ded279037a14f450147c594060afc3374689987a1a246dd47c38f6e1d647e847c1951627c465b814f1b551eee34c8c3d113e36ea34cc7bb113e372c34c8dc28f77313c34c8c468de3362c6098d670de231d22cbc5971aa11ee61ad86208f2b0c543bbc4430b6d05464f2815104e91b661f29061272d05366ae814d0db11d3e1e587650b8d0f2e1e783cb0cdd1cc68978d0507da3c5c0a8ce0f160905360a68151189905360b2814d19911bfe3db89af1aba1b6608f896512ba259c1ed895a898336dc2608db90e56153c51a46b5988637ac7ff8dbe8b2f32f42cb8c3888072abc2018c39187641bc5f544df9872137c61d44c18982308a1b3c36712a621544a146238eba15dc3da45fb92d2357422185f28bef313c62385fb185117ce4c589770f1e26322f4c77d15de2bac3bd8a8e82a305445f14125824a17a42fb89aa8bd326cc2f989ac86b725bc4a5835b12f503566aa8d5d0ab203522ecd12f0042193498290048b8f19ac20d85468b3b231c49484e7125d16561bd858582be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116414381490076015403b807900e616dc21088b503f6076c08a80af1c32391c78791271cf61d4437841fb80f2381c1f981551c8e0aca0a4c655050e116407c80c91c0e031405f81f103b63bc415d8e531c8e110c1be9127135e08f44ef40f9819200a4346812d01f21ce4774814900ee0d320a4c0f90052031405f81db1de20aec729834c81f31a348978029029200ec02a807300f247342db842101ea03e408f4149818a02fc0f881db00b63bc43d987b70cd2298c21341418d1a00a4a2580c500760d02096c2ed03de3d64060411f8f661edc3af8f2881f303d434681f113f64e643b3846c8193047c32380c902fe06040ea811f005204b401d80af01f2194c1339287046a00842da40f9805205fc07c92870ca60bf47f285b8825b44bc064818103aa05fc08f8029017e050437f82bb105204b44f283790ca616e400c8882825b00a43298fe5027503e61a6802881ab18ac1319403105e2c8c7eb8b7a8193047c323812d023e00a40fd8e770292099c03d80d50182032436c83f0819300a4133928701f218840648f4e847b08f40b18c4681930dbc06440f9805200ec13392871cee194c95587191cb225a42f98d5c81ab015403d8421239a00a4133928704c24ab405786ff1c1e49e41f981551052132c07c880d1dfa434c6fe851b01a9052608f812d03f639dc31580c5017e1d247278829080e207c32984590292054419585fa880f1d24414929c86e725f44b8835912c50dbe1758a5f06de29f2159c5f3131626244c685f109c907ee096811f0052512c39c873303f600ec02a826700f6098494391cd08420d0440f940b06e6030415986c9076a1e943378ea903ed0ace399802900760b7c02a842104c21ce43b6912f289601cc6fe86c309923c5c4b482b286e7099c89792ad0dfe1b0c2648e0e868301cc14141fb823e1db40968029289618ac06280bf0e9220a40fd881f0ca611640a4815106560cc44b4833908860ace4af898b128e2624105898c83f70a0c0ce82d9026504b608f8647023e04b4905812d0052047c0fd803b08b2015403e84b505664a1c74282ff05fa1c6c337866b057e106c057858311290ace0148459023e0f4440f8373003504b6014811f03f60f4439c840704864a1c44d82ff05fa04b405786231dca0afc0fb82b30cdd04b601481fb08b2015401d807d023e04b41e8881f080e090c092928705fa0c0444d912f0e72512c39986c31cb212d406086531fca0d0425186fd038613140dc859c880f00a41a6811e87a3194c7f284f4869b194c00d4283a25e1ce439982df272107ee08f8029018a02fc37f8829253a207c22c86530036090c44d812503f63a1438d866f055a0294141834d0b8e17dc20383bd929e50b44aa434d903e0494103c5f3050507ee092862301ce1eea08fc029023e015440081fb0d1a081c0c0817f1d8207540f5834d04ce01ec8e686650cc6192c2a183bd0e2a0d921dec03b042a2954011813107a10d9677e87f8869b00a41a6824306b50d360bf868d0052192c7f2813b1d72150c192cefd10121fd2103c1fb0d1a047c02a80290076018c101820704860c9440f837f00fa0d341f981f503be0ca41f89061078619cc1b2817886ff015401d821500f610841bad40b00450d3640f8459096a18841a680e70a6a25e21b9c287069b12d407387ed132a265c2fa8934864b081c0fd868d064a0ef41f94325840e090c0fd868d023e0d34192807b239a198c1bf880706ea0dcc310437589ee18841ba89b70ef626ea27bc98313021dbc4bf437f8b2a35721a6c207048607ec346811f0fea0d341bf81f702aa2c7433385e486ff0dfc40485e51dfa06840aa434d8d1a00a42c181e1026a192c7f2420783f61a3408f80550052081c3ef881f069a07d40ef84f700f61e8473f8421281637f42a1836715f2261a27bc02906b607ea1b2cefd083615121a6c7df103e047c103802903f61a34020805510020d94133807b04c2473421086650cc6502c1a681f7101a4b841e883530d562c5c3fa8dfd0c4213dc403434d83c20d3426188410356357457c93b28fbf047c103802903f6010402a880106ca099c03d8261101e1f7a423c5650ab231146478df50e0637021b5c86314e6293c1b58a60901f067c26147df8076192c9d482348d370dc431042078052047c0fd868d00820fcc0aa80c10fbe0d94133807b239a19943318207163a15fc1a688411aa2357434d93b28fbf03040208055100200a41b2826700f609847b08cd523990d96014835b8c96006a0fdc11f00aa00a401d84590caa3c5414381fb06b602bc1b2817f1d8207540f585b50fbe090c10e807d101e1a6477e8541083614bc2b585611bcd203e25a84e526ce14ba3efc17f019a0154400859b00f64b84210878d9e1e39ea3b9c78d0f262a722dac5b502763ae416f866f06960afa1b2c35b03f600a432a8287023e015401d845906ca090c3e7821d00fa1dcc40f81250fd91dce12180d10e620ef60ef83bd026d1cc68df873103ee04dc2bd8eb90b8d1cc625a81e1034245521b2c11f06b602bc01486550076015478a8719109200a408f803b00aa3c541ad80af0e321d4c40f81fb00fa166c2da827d0836211c0fa81df0a823bf41b2471980aa200401d91bf0932166c97083cb0fbe04da24cc135027216d4754849886b707ec32a8287023e00a422c81550302) (ReplayFast.packedGroup 6 0xa7c18986f70cc620841d5834b04421d2413a8a1f047e502c0b480c486973d24941431382821a342bd8312864b492c91e431382821a340eb82fb9cfa0c92177c9a9110e2f8a176c3c7257d0b4e77d880883af05043228459005201cc14f801b03ae0cc43bb827483af11840eb80c4845b1d244f282751c1e090433941d780e600a414f83af02821914870845908c214dc05f414780520a7c1d783a70036279419b81690e920d5435c9154828311640148073053e44bc32a814105a60b8c10d822b028e0e041c988a9203a008c0eb822907ea095ca0581df026d075e8978a030e422d7c18a4147805201cc14f8655028208ac10d82e305a61634897845908c2051c0eb82298eb21d7c8db901d0046033c250867883af01cc014829f08c2116432a858d02820b8c0a388211cfa0eac09e857b0b1a0d6c77e8698828f44bc501866f018a051c19787ae828f0b4c73e818703ae04f44d483ab0d6a0f1418a91bf028e28645c985bb199508161ad8147135228647ff8be2828300a4039829f0caa163422c846101aa050416c874902a20ebc1d38339027a075c410827703d61eda0ebc7af03ad078e9638aa682831184062802900e60a7c1a0846101aa19542d8845906ae05041f183e707d61c3c0f188211031078e8978a03062a08140f18ab110190816221901d084212d477e8e5f0626276c55d8a1d156e2ad455c8771040905060398029053e0ebc0b483a7028238340f587b2828301cc014846108b205020ebc18706b5050614f83af03d60a7c1d7813d0caa16340a0414d94f62ae452e93a50e5d050677e8e450d320d6a039c46100e5034e1b08620819328444ff8359141501ce064864501a600a406485b115ee00a4064814d0b62034c74788a905da050405781df03ae207c0fa81e900e6194432682b306ce26bc6ae4073805203240a680d311520bb40a085b11d1e02bc0ef83ed00e60984579803f080d01ce02a803b00fa01cc32891bb06821f820ebc03b00e61944203807b0695050606988a905da00a406485b11d1e053402a803b0b661634a25818107e62bd41f780c10ca20bec1338335045a01f420781411c9217642be81b91de2075c3cd93670cd5075e0c0815506ce1eb433485eb15fa36920a0c0290182015440081410d8e1bf42c740d3829a03240eb84990c8a00a4111805500761b9c03e840f0b620bbc18082431002034c0bf81eb0d4e1934068858702624c148aa40d38052088c02a803b0dce01f420785b105de0bf4180822904860b4c40085b30d4e137426f881f01a61ae43a58f530985137e01485b301a21cc226ec0290b660bf4180944b0982207c06986b91ea61934261c62101ce25b2260c0d10b0e1d643f444998192191406481d70486137c26141d7819219140a68055100200a406485b10982075c7038b0100ee01e40f881db0b6e108424c8651007e0d043268e19026a3c3c3a983d08933188c3da94310ebe38620ebc14d098202bc02a8029007603240eb817f03aa07ac0398651069601ec11284210f1a101a1a5c3410b69075e01480551002194401f849904ce01ec11291cd0842101c25081d7281646dc1a58136893300a401d83410c9a12643c144c1829a00a406485b10b6616340aa818101824ab437f84c1080e2c0403b893309ba137c2c1856b130d137e3268276898303242608e450987160c326846f0fe91306064864d029a0324207807b01821bfc01492ad0302055401d85b12896194411686fd22661ee41b085d90a123542203c055100200ec03e8421042e03fc97043d1902618821bec9691aa109de3db8b6d0f5d0536064864504ee0db40a6436f899204021b6c1e901890d6e29886b485673ae43e2414d856609dc09e912f005203242d9858d018a02fc0f5805b0ed60aec0bf864d029a090c35381490262161c982862106b61ad434c84c1155e137a1adc50b0d3214c20a6c0c9017e00a489780d504ee05fc32686ff00b603143b581eb03aa0acc310836d029a3ae489985431df905361b682bb02761474276914b068240f45268339029a2a643b987f48683006496042d98e920cc40a84277856600a406485b3018a02fc02d82d9068209dc35343418052032415980c5017e0b6440f8753068219340fa80290b6216cc1b3835b1aba0b544d7435b83ea3c7c43043418052032415980c5017e0b643a9850685b316c40ce929d0c9a46fc09a8eb9040e0064010834104863a3c16c4341845a0ce419882d9830e1ebc3fa42b38ca2032213bd40b04ad098e7a78d50847b1924858420785be1c7c1a58a031ce907ee8628c1283af0f2c13b414d9dd605263db87ad03ae3ae409d92af05b23c5a07cc5b70985032601480c90292053403b80f90c92436400d40f9819203e40a4814d00aa01e421088b5239a198c014807703f6076c08a835b05de1abc2a18c5683f7032407c8149029a01e472388b5239a198c703815507e617943fa414d818a02fc0ed85851de1052607c80c91c0e00a40a4814d08b201dc03c83d1103e3a8c10381ef022a4a1c0fd42078192053403b80290292381c01d92f107a2207c07c805500f2108475180f50b6e116489783f301821bfc18a832d03f7006c14382b2829b052407c80c91c0e031405f883d03de076c4148ef1055a0aec729929d1c8e207c092814d08b2081a0a4d12f01f2032470380290caa)) (q (ReplayFast.packedGroup 6 0xa406a803b00aa20040578073053e02d407492ab0a0a049c22c801b1fca39f42bd8efd096a06dc1f183810726386409c84eb038e0bba0f3ca2b11d5071e25a86f101ce3eca0dbc02901d201cc14f8fe50b82035401d92ab0a0a015440081b702d20c920dbc02901aa11640748073007612d4093829f003639f41748fe500aa200405780b52556512c0db81c70e6e191c3618e9b0946106c89386f0838f00a422c80e900e6049c77e857b053e006c73e81bf0c56079c41083ab03ca071a0f3c57b05f506de01480d501d201cc057829f0a0a0afc0db864724ea19ba0dbc0d5005200ec039829f01d24aac02a8801015e141415f8e19024e3bf42bd801b1cfa170405a81bf08b218ac0db8821038f12d440180e715be2b741ed8a76836f0154014803b1002141495580f71dfa15ec7f2806304060b4c33982ef083605e40ea8258825f0d64189834b0ad233ea08dc57f0236225207bc055100216dc70c807c81d300a42d880d500aa200401d80730c8a193478a80e901ee071c23685830eba280c0db871304ee22a409784070b8e40e475441b781d2035407b802900e61914326803b00aa3c540e385830eba0a7c18082fd05c60fa413b833b080e171c37e81b6838f16c414f944b0b8a39140a081f5038e088c41641c780aa200401d81eb03e207841d783ab00fa171c3538e710e9e14e406786788283099c17183e7022a0cf207bc0d501d200a403980f70282071a0ecc4cb019e1bd20e3c0290076015478a88010c8a118401480c116ba1d8c8db84c5158240e42a04141805201cc06a80e901ee00ec02a8f150c9a191423085b108b20a7ca2582fd04ce47dc1718341028203040a68b5d0ec60d5425a85d8829b06c45b34141875e0e9c25a93b902f6150c8c98e7081ef00ec02a8f151002171427f835b1c8a1d8c8db84c51582150470c80f7034a4b8418a83e7067903a603980e9028217242be4141805216c40e380d50e26191407488a90076015478a864d100211640a683f50f5a08a43ac8140829b00a42d881c700e61c4c32280e90c9a11641f58efd07d605320e3c0e908b201cc19a83e907ce3bf42bf864d0c8a05363fa811f896a039c56d8ade81d300a406a803b00aa3c5432686450b62200422c80e90e26047c2bd87af04521d643af8141896a00840fe91b720460c5208fc0290b6203a438986450c9a1edc77e86990fe903a6326802900e60a7c17183af01d207ac2be40e980520354039864d053e0b8c1d7813d074e099c17e82ff060200ec02a8f150c8a11842c6880108b205043b687b3023e1c7c1aa816924ee07640608ef1096a19a407480e708063582074c509029a03a20a0c02901aa01cc14f864d05c60e9c133864506ae080c31588211dfa391419e8079028103a654789c714d227b448f8ae9076e03a40e382cb07b907662c685ef15fa370c9108dca829b05342f689d711c2036c4f3414d923a2b6406d8a6682830534079871715710356014807303b2049c1378141093203520a0c02900e60764093826f03ce03562c18029289601cc14f81d908c203540a0826f047e095c34480be84af44bc32a8743094d08fe14f84c5158209d411f41e7805201cc0ec812704de160c014807305c6079c3f881eb04dd079e0ec802900e60a7c17190e10606118406a84590282512c32a87430e6e1b0c262825683b300a42d9826f02821184322864d01aa44bc0ec88a908f6079c221447b80e609bc1f383e90b050766322912f0052118406a864d0b6609bc0a081d903ce1074221d01d04ad10761e587650a8d079e89780290b6614e4262847b0cde46dc1e2930483b3118406280730c9a00a414f82e3075e0e9c32285b10b6609bc0a0944b0b8a05a40f381d91c8a110c19e84b5083a151c2108e71003a128a20ec539281619ac20e822489330cc42e0436f82f60eaa0dbd277036d09be23080c508c20504137836f017d11ee2658794881f39f425e801a86df3cbc333944c84df00a4039836f08c203540a08c5908b20a7ca2586550e861cdc36184c51582150413781a5062a0b8c870825686df11841b780c481ef0b8c10d822b01ed0dbe014807308c203540a08c5906b61d943b191b7098a2b042a081a5062a0f9c03980290282118406a835b0eca31643b191b7098a2b042a081a5062a0b8c87d864d053e4e521b3c7890ee50d6e3228a030a8619bc7978ea886b311ec6f78cfe869715742a78cf8862715bc68485591a01075e1a58312828300a4039829f02821cdc32686470e7e075c1ca8f990036280c198827483af01cc0a0873f0c8e11840eb90d30dfe02fa1a5c34b13661e444be434b8f26147a189c9a313421e3c4bd41d7828201cc39f857b03ad08fe7f28f490946145421041d788c2075c06242219cfa3b1400d41d780e60504323873f03ae3a8477e820b8bd21fd20ebc1410c9a00a4039829f05c643843238a030b82394c39f8e7728961184335866f08b20d5c05f80a503ee04f477e85e906b6075c701825683af297455b8a1d04162ad20a0c459005201cc14f814100821a3432281d705c608843f7823f0cc60f0c7cc834b143e1ae44f284ce847f0504014807303ae08841c087ef0d1a0b8c17486450082118414f944b045a1c847f28f490d86010406283e3141e02fc0ef8ef106de40f2110c1410d1a075c039802905c61914020845908c2) (ReplayFast.packedGroup 6 0x12641168f49014e177c86b8dd5186a376c6ef8c071b65051e01484590452047c230805d00ce051c0ea8287053e08fc0f0821d04b2435c331912684b330d46ed8ddf1b66371c6d441e188c200a414f88210596192c31089fd06ce1a620eac14710421bdc014811f08c202fc062822900ba1954331866703aa034c12c87490656285c0f0916503b6241212ccf4921ae3f6c3b587c10f09075648082e3075607543b58a170e923d220a3c11f08c202fc062822900ba019c0a382d305aa0964143823f0af606d216ac32b0459096632a802908b2118402e806704b10b4e0a38029023e118405f80c508b208a402e8067053e0b8c32a822d04b33d2412c82b19bae377461b86c11b6909660da8efb2366177c86b8c351bb6377c36e8db2828f00a408f8461018a08a402e8067028e096414381d9047e0ac40da423f9bae377461b8de31bc23574175823e85970314158c1eb04eb0dac3104259828e08a42bd8364828f00a408f8461018a08a402e8067053e0ebc32a801b027a07ac33a822d028e06d42528dd71bba18ec6f0422980ba1104490811f045200a412c805d0c9609d435586ad073e1da213ac02904b2118405f864b050e39f4410890108b201740338ec50e1e166c17f82fd0ed21adc2ee866d055a0294310813b04df27f429584171ba9096673e822100361aac3a48768847f059423387da845300a408f840f1cfa0a7c02e81d90c9608160148461017e280c3378eeb014a166c09d817f10a9076632586550cd6280c14f85dd0d6e0b7a08fc461023d06d607981411e7a29fa08fc645023d050655d8ab90ede2ada09bcb2116d22dc45b9811b16e9047e033805d0052050401984e310421da435c8651023e04da0d5cdd51772376c6ef85bb1b65047e2d9843d017e1634062836d03ea4a747d382050a06047c2aa8dd8826f017401984e30ed21ae44108067005216cc0a085b1087a02fc2c680c5034e086c11581ab026e27f40a181b51dd207160f58904836b4a741bd859705d61f020d5c3ab1f4e07940f584cd1129069e1d38361026d050632284610ca200a42d882d51cfa01742d9858d00ce138c410814082f339f416a814182820e9c09b414381fe13520a0ce7d05aa0d8209bcd511836369c6aa8da3023700c48d6405d8052017408d803f0b9e274c38d868b1d3644bc2d4944b026e0c243ae822f0c2e3f9c36b916f0b7a1b0a09bc68b0b9e3a6c4e9912f0b523fa4a2590d305620b5c3cd87f70f8609a411784c9143d046e02e868b0052118422c862b16c6117408d9403105e2c8c0a18b7a8237017434580290b52173c4e98e9b225e118457f944b02360c243ae8763045e185c7f3916f084e1314384824d017d046e02e868b005216a48cc85cf13a63a6c897846115fe512c08d8759017e173c02d824d084e39ec6fe86170e161c1c18a84c90d85046e2e78e9b0ed21ae435581c50b9e3a6c02d824d084e282473d83011bfa4ffa074c2a1018103562a98d6480e722a43e2405d88ba00a403980d501d2049c09b811b0b06017424c83f507860f042a1405d8052049c2c1803b053e4aac02a8801289601743b2822902821b0c262853e82830a7c1748743074e0f1c2a1405d8052049c2c1805d04ce00ec14f92ab0a0a0154400845928960c54265830902821d0c39b81d90d850506a24865480bb00a401d829f255614142e08fe508c2015440080c1036a40e418a805d09963bb208dc02900e603a408d84610932049c09b812f0afe03540319097028206ac1e08b1c82831264093829f0406006c7f28e7d11360e041c984610caa04e4765813f02f1046e03980e9026e03540d3811b00f647340a086470dfe06de23080c0828300a414f86550cca00a401d829f25560154400846101822c740d782ed06dd046e0148073034e03a417e830d0282049c09b80d508b206dc25a811a836f00a401d82fd061a015482680550836118482080c0834f01cc074813701aa069c0d5c02900760a7c955805510024b84133944b00f6473421080f90992095c33284611639069e0148073053e0354074850500aa200401d92ab0b820c540d380f51dd9069e01480d508b203a4039803b053e4aac25a850500aa20042e083150282049c09b857f112a03a40148073053e006c0a08127026e04bc2bf80d500764aac02a8801289603f42648257089a1cdc2308b1d0cce0b4c39081a7070e0d2409f892a828300a4039829f01d2049c20741378052035401d8073053e03a4955812700aa200422c944b026e12d42078141033606dc3b281ab04521b0c262854684531cdc1a39304836f00ec14f92ab0a0a01544008e19062a0694265805d084201ec7f24137826e06dc01480d50076015440080e900e60a7c22c850504ce4aac1f181271dfa15ec49081c79c322bcc25a872a826f00a403980e9024e15ec09b419b85d21d0c3754137805201cc06a8055100203a40db8137024e3bf40e34137853e05a40cd821514aa0d140cf8136833705a401d829f255608d41d28021068a04d40cd92e0838f00a40748073024e1fd40db802901aa0dfc0e341bd879606f425141c781aa00a4039829f01d200ec02a8801036e08a413381bf25560d5ca25807b239a108411f87430e6e1b0c2648ef90762071a11fc6550cc62022114c029036e01cc07481270979071e5598a5d14f60c645688a1c836f))) (q (q (ReplayFast.packedGroup 6 0x13c014803b00a6069c22e811b015e017414f86210b3627cc20a93f71d720daa074c11b062603a4014431380ba014c3468459068a10e41894347a67641221a2c2fd0ebe0e7c3d786ad0e250c4e033805d0052046c1508287053e014c34681a708b21884897845d035600ec159831304260874970805102fe207c4204313868a090c18943458f6e449c2a48dd5186a36cc30d8eda8627409c0f2836a86170c2c1e183bf0cb104b6346805d00ce04b41f08b76825b0fb41f2802900761a34096912885af15240a541ab8052046c14f82a100a61a340d58749043a0b640a8862106721ebc3db8eb90497031402e8459087a07ac1b541ab8052017408d829f0542014c03381ab034e116421e8621017e031434688a9225e11741f681e903be07d450b903d237e39241b592030486140c8938dda835700a408d82a1018a019c02e80530d1a00a408d82a1034e116421e845d050e06ac1978229a24e088661a8ddb251e36ca0d5c02900ba1a3422c843d053e0a840d587af0f6e3ae416541ab805245bc033805d05420a7c34684590c4210f405f845d03563ae43ce89fd06e20dac3b586690a5637546ed854d1bbd06ae02e8029053e076410241a78ca2046e029868d00ba00a4033845d0caa11642c68461028e44bc0198759236e069c10b81ab02361e7c11483ef05fe392c11042298b6202bc747822a823700a4029868d0caa44bc02e8033028e1d648db81a7042e116411481ab0052014c3468655225e017401981470eb246dc0d3821708c2163422c845d00ce02bc08d822b04861edc21c803b161a07c417f9128845746ec16b41ab8052014c3468655225e017401981470eb246dc0d3821708c2163422c845d00ce06ac3cf83e9087200ec894811b13ba2c3208dcdd5186a376c6ef811b1b65085e01d8267042e17e497041ab80ba11640d58229887200a40d3803b00a61a3432a846108ba0304027807d04ee00a42d88b00835700a40d3803b00a61a34897865500ba051c3ac803308c2163422c80670c1a086c1718f730046161c0d5813d279506ae6058aaf1abd069e02e80530d1a19540a384610b1a116422e8067087a06ac11481a70f3e0b6417790171441069e114805d00a61a3432a858d08ba00a422c814708c2069c11180c50452019c02e80530d1a19542c6845d08b206ac21e814708c208ac3db8b0d13c2092c334884c845719542c684590486069e02e80671d72069a114c05308c208a41f580c484531184062805d00a61a3432a8029006608a4111860c8453014c34683450052019c02e86550b1a117422c81ab087a051c3ac8033225e11842d18229161a2784115824b048e19a42608312868b014c02e868d0caa051c3ac803308c208a401482e30caa08ac89791b700ba083c33685ff0496091c2c3831386aa0eac3b580be841f02fc051820f207908a6014805d0d1a1954019860c844305540c085eb03a9014e22e805282f335bc2ac8d72812b39f421c84bd1c8e409a029c46108b2014c04a8179015e04bc033805d050e052a0bcc05308b205e2099c59b0265071660583771ae105e6033805d00520a7c14387f5064a052e6b78c0b26aa357a07fcc2102ca36ba029c09501fe013c0298029015e052c1f98499212e0fd41e080a68297019c02e805308b203fc04a80af0fea04bc2bf8029009e195433a814b0dee208433380a7079e1da43558221104a0bbc1d581af02f5052e3fa812f0afe202473e814b02f249fc177414b946e284c3ba8a348283221c619814b17b103fe02984590caa00a404a803b00ba019c06081410dee20843319311038a07d40f783c3045201ec40d92e1042a03fc50d422980763d2497141c581820ac401d831300da0d1473e8215004608a40e282ef064a15ec41241c580ee01ec0e283aa868b0d844808da31aa2306c63f8da905de1c0a189c2b10a0a006c73e831305de096421c899e864b211c57c8c311ba636b46e38dd086270ac432a8675075604f477d8178847f35bc605862d1ae105e66b78c0b1abe4bbc01892848283019c014805d012a014c22c80c10562141401d817903ea08fc03d83031cfa0502181c2351d3e2cfa11fcfe51e9227cc43b867282f3014c0bc823e85df0ba4310423f8af63bf44044179881e00a2029c651047e208401485b10b66168c2c6809500760174033817900a6013c057857f025e1fd4322839f0d320fd4507826725c5014e014805d0b6608fc41086f7012a030402981e9078607bc17782fb88720bb216bce4b05ad0bbe11183ad1a090bb601d912900fa0ca443e4053805201742d9843900a50ba6605828f1a55014e014806700ba16cc2c6823f104202542d88179034e088c06080290b66168c2c6803b00ba019c322805300fa07c477e86990459014e029839105af191413e42d380ba10e211fc05d028d08b66ee8c371ffe36d2114c4a10285075661a8ddb1ffe36ca0a3c64509c5025622e805d08820252099c133103d047e6ea85651bb502560a3802908b208a408f846100ba019c05f80c503be07541e181e1050e0a7c04a8d05047e449c12c41e187861bdc32a8667014e285c1988f4883ab051c0148461018a07d4114805d00ce0754143829f047e050677e814083ab051c014811f08c203140ef80bf045219540ea8e4f00363d241948d3907e1075606281df017e00a422c805d00ce) (ReplayFast.packedGroup 6 0x1c6c2ee866a833305e4033805d0c560114019873704f615ec05f80c11cee0ac477e85e9033201dc0fb41a7846a162413e41798c56019c02e80450066191c0a5862b00ce017402280330052118422c8179034e06d40ea81d9140619ac2ee86ad0d6e11743a541d9a1a60f3c1e68cd283ab118414f845d0e6e006c3fa857f04f60e2409f81d6836b00a4230862b00ce017402280331cfa3a842cd916f05fa434c3358f4b13e5069e2308459036905e60a5806700ba05e40da80af087a069a0dac14b00ba00a403380bf03360a1c04a87f4833700ec7f28f490a0a27cc13e41798c56019c02e8045241600ca0a5c62b00ce0174022864d0065032617780c90c4101f6079807d0bd1047e10b91b6812b05e40a5407d8efa1e0453e40538aca15646ec4045a8062dba019c05d0052014c01980450d1a1d7445484e3140619ac230845d024e19542c485dd0d6e1f141a78f1f05ee0bd411981810076110413a4045808a00cc029802900fa025402780af256a034e1f9849907e9025622c805d08721184060807d008a00a402e8053006600ec04a864b1242117422c811f01a5051e23586ec823f077c0fa8c5d0a8613fc33187630f420754988819b0d85034e01d8f49114502564548655141a0a7c682831280fb116401480450066014c02e81470ca21bdc3b28763236e085c03e822b015e0fd419982fa80fb085c01d821b04220bea022c0290066014c2308045023601f432580c5035207840fa8f2e80fb011402e84410066248403382d9034d011623080c5023600a4029805d028e1d8c37b91b70066191416c876508822484033804505fe2c346ba40458352285c0fa939f207900ce029805d005200cc346875d0f661ebc2718a030cd615c419781270bba116435686b708722c0448c82df204e0812019c029008a01f4130826700a6076422e80af0b06013c95a811f0066017422c8c59012a199c59d40958b0610e43fa8095036901f602981d908ba01140578583009e4ad4014811f006600ec02e806708b2192c62c8439012a141400d807d01a60cb459d41d9808a076403d802908b20764033805d0066118408f804500a6192c207820f03fe0302116cb6916e63f5c590422383aa1b0a0ffc64b081e117422c8461061e0bbc63d819b03fe3c3c2599035007601b40f587f1042a008a0ffc30f18f60984133803b057e0c540ea82dd03fe1b0a107ca251422288c3c38222833712d40cd41ffa62207fc331836283b31164169802900ba01140198461023e116404a805300760c3c033864b0a0a3f947a480d3018227cc03e86730eca386208fc02900661184022803b00a60174033912f0caa116422e829f023e013c95a81d904264b84028807b0ea606aa0ecc05d0066011422c84390052116402e806703b1047e033805d005200cc23084590caa014c022912f08ba0a7c08f87651d7210e410742239bae378c6468db50e0630da107c03b03b2084c97080510355076604a81a7a24e35d208fc05d140619ac3e285dd061a107435e8cec8067017401485b3087219140298033008a013c95a845d015e00a401d805d00ce44bc27187630fea46dc10b807d25ce39142c18b0d023e1a62019c64508c203040148053225e01742718763236e00cc02281d5016a069a0eac26704c24b8463d8f731c32131c0678100834f019c02e80450052014c328912f09c61d8c8db80330b661634115845d1cfa069c17f8b0d03a9069e01d8f7322521a9c0f881db09421502022c05d0882118402280c48147205c67b40458236028c02281a70c96014c0d489e50e924a840ec82d50656199c50b41d9835200a4230805d21c248bc3338f2f0a8e04b40f584a10d7204d43f883530595069e02980450236028c32581a6835705fc074881f12d6263c1af8976834f00a4230805d00ce006c7a48e7d2866034e2ef90d71ae9011601480a308c2014c08d805d00ce1954143829f018a35d4069824f0e92279410e8151043e14f419c887f0bba1af435b834f025a19a49178045034e27f412582eb06e20d9c6eb41a79766118c60d412d83524872069c06700ba35d48938e7d00ce0174014845d08b2118432a80c503520a7c143859b22de4ad405382ad0c42034c3b18eb90cd24ed413740d380520a7c230805d1e5e076416540a38c8a00a4029811b08ba0174033912f09c600cc2308763236e031406986010cda088c72a81a90b1a116405182250942161c2a08355045a07ac480881f0be5034e08d802900a61184328912f00ba138c3b191b7006611740d480d31cfa0174019912f0b1a00a422c8067025a0bfc1718b0d01d20bbc61a8db32142376a096c20f142d034e1a093b506aa2404069411b88c202fa074cc1b1b4e3f5c6d1405380ba00a403380530d1a046c14382a1053e06ac01d81a708ba116407488a9025a02bc17b82791baa30d46ef8db30dde376a096c45900ba10e40964313a2de166c11989f303fa09f2096c0e900a61a34014811b034e22a414f82b305421884897845d035600ec0968213043a4b84028817f06d504b6014829f054204b417a8f03204d03a622c805d087203a2092c28727ee0554092822081d300a40d5805308ba046c07480af0d1a3d64150829f0c4244bc01d831304260874970805127ee05547248840862706ac07480530d1a117405782770052046c14f82430356)) (q (ReplayFast.packedGroup 6 0x1bd2092c2ef1816451c76d87d11ba6322465d85971d6103ce019868b005216a408d826b012a049c85a85a10c56019c02e80450e0e03cc30381990ebe1d6436181250cd906664e98032824b0afc18884d302f103ce033805d00661a2c0148461023609ac2d48095024e18ac02290b50e1618642e881250ebe0c3426980f30b421c1c39986c302f3090c25a859b094503fe6d68daf1842368c6d880ff0a1e0232092c26b007644a470c80c081e700cc34580290b520254093811b0e1603cc383806700ba1184177826b216a168431580450f8a1ecc390830d0afa1b0c2698d5f03e2302c6fb923309450256033805d08c20254092414b9bba30dc9478db4824b0bbc6af8fcd1815025601980290b52046c135868b024a185c2e8806700ba118485a803b00c6178c315804504060a7c5b188cb0e861cdc2e0844d07423f947a484b5071206f41a381410296025418a8f0f0a9205460a08d5f1c1630cc4398bd882973bf42bd8eab11a21b2c49b89a303ae0c8c1044125806600a42d4868b023609ac85a803b08c218ac033805d008a050c09286c91d723f9c11981fd04fa181c81380c103e2386427f83d0824b00a4019811b0b521a2c09286d704d63f9c3888ea305fe0bf481382bf0c0e19c2092c05d00661a2c501866f0f8a483c09280290066050c7f38efd0af61a6a0a1c5a90d160a7c03d8b62826f306c6d1928f1b4d049617e830d083a1344388411fa3221b0a079c2b30ea60c341034095819e40c203dcfe71c5a09a400d406d8d160ee2019c45900ce0174036868d0c560114019807b012a03263cd8072812b01b4315806700ba0114019807b0f361cfc34680291eb2138c3358589012a00ec057880507dd025602e806d0c56019c022803300f61e6c34684e308c20ed439e843d012a36cc6ed8fd7186901ee22c802900f618ac033805d008a0324036868d015e00cc39f814b01e61ccc16f846105de047c39e84390442454c10e80e903020554092407b88b201b43468461023e04b4033805d0c560114019806d0e7a1a340a584610e7e0bbc391862100f6047c21c865322a5047e079862b00ce0174022803300da1ce448c40c988b203cc315806700ba0114036868d0066118408f80c90c460312064c05d087a03cc3a4862b00ce0114036868d02a20cdc19580330e7e00a40a584610e660b7c08f873d0e461884064821f042601ec177843d10fe3a6435e8143087a0b5c482412593120dcc2f8898c823f1d244f2879706723bac70782410ce103ce0a580f3023e04dc22c802900da1a34315806700ba0114019873f08c20bbc39e8221015e00ec2978589024a08c209bc45900ce01743158045006601b439f868d0296118417780f30e7a10f4114411f826e116408f413780da1a340798461025b188c060411f8c56019c02e8045006601b4346814b08c203cc39f873d0e46188403d8439224d03ce315806700ba0114019806d0052052c39f8243069901ee6ea8ddf1b6630d46ed84f3006215340b2919480db118422c845d005218ac033805d008a00cc036807b0c9a03cc32380d3915202bc06940f380ba18ac03380450066193403683b5087a35d4323809585b2449a03dc06d0c56019c02e8045006600a403d80bf0076193404a8261023e1924096839506061bdc07982f0825b1924a1787a111763a1418140f380761d0c39b839507c62ccc11140958c9a191c0cc407b8c56019c02e8045006600a403680bf007602540798261023e1924060807b03ea0ac409682ef064a2872096c067005201743158045006601b405f80f301820ed41f1822d03ea09841988efd038d047e198811f053e50bc68283c302f219c208fc1a7072a22a41f840f3812a00a4033805d0c560114019806d017e1fd411e803b076a066c143829f103a0964297823b0bba1adc742409580ce00a402e862b008a00cc03680bf0b1a190c1858137012a0cc408f873707e10256315806700ba0114019864300da0c2c2c681370c9e00a405f8439141e0bb2036c46108b2117404a814b0c56019c02e8045006600a4096803b00da03cc6ba81b50c8e0984133804f256a03cc01d912f25c240e459d807b10fe16243348362836b191c29785890ca608c2036c62b00ce017402280330c8e04b4315806700ba01140198029036a0984036829f04fa05e674c86ad0d6e1d2a036c05d0872052c014805d025a06d4130803b034e18ac0338045006602540bc8029042a44bc033805d007618ac02280c100da31ec01190350966150452a81eb03ab05042f987f4836b00a4315806700ba0114019814b025a0666329819a82f33a8473b82fd0b821b243e2412d8c56019c02e8045006610f405f8d750c8e00a4315806700ba0114019814b012a03cc897912710fe27943a482451d320de435e86ad0d6e1d2c14f90e1018a48bc334812c81e739f473b834c812b118422c806700ba03cc315804500661d1417787f500ce017404a40f38c56019c02e80450066194c0cc81b501e602bc2bf40f3833206d40bc862b00ce017402280330fea02bc09781d90c56019c02e8045006639dc03d80f2836b18ac033805d008a00cc3fa81791cee1d24869857b087a3bec0794199833218ac033805d008a191c01940f3956e29ec3bd80f2833305e40a5862b00ce01740228033005202fc01d8261034e0664371874b0d6e) (ReplayFast.packedGroup 6 0x1cc06483ef06620ca41a640c980ba18ac033804500da01cc39980330d16014489780290b421ce436184610b52049c177805307a6117422c824d015e3c5c067843b0ca608e41cc4073806600a402e862b00ce011402884610b5201b4093868b00a622a4897845d233201cc1f78af505ee0bd419a916f0afa0a2c75c87f7014e03140dc8397035901ce019868b005216a4036805d0c56019c0228051024e014c454912f08b2093405783ed1e2e3bd402b81e903ea029c8df8e4900e63a5c334843b0c2901ce0288057006600a42d4805d0c56019c0228461024e0bbc2d0868b225e117422c87ad0e4210ec09b870706d61b0c06787ce80db00cc345805100a622a4014805d08b216a4069806d07e20cc419a816680db01743158067008a00cc01485a900a6014434588a9225e117422c824d08c22d8c24c839b07ea0c548df8efd02a1014e03986530066014402e862b00ce0114345912f08ba00a403985a900a6049c2d0845900da013c13580c90d921fdc053904f0e721ccc3618fe50de90326019805100ba18ac03380450d1644bc22e802900da09ac02985a9015e15f401d80730e721ccc09382df1eb2093423084150cde1ed43858607225228141648eab01de3ba47038239133645f429485091ba501b602e862b00ce0114039805300661a2c028912f00521ccc2d4812705be3d6422e845908c201b432982ef018a1b2412685a1019209a41178ef500ae029c21d89f90c2903260df86c91fca3d243fb876b047225444a28943129e25341d9811a80db01cc329806c80fb08bc02b8dfc80db00cc014805d00ce11842d48053024e0bbc34580730e660b7c22e845900da1ed4062843b026e284450581eb06ba251a036c0330d1601443378053082a00a402e806708c216a409382ef00e61e943038a1d144e02944df852d1ae5014e039803300a20174033845d0052118402980af025e028c2bf81d900da06040aa858080db1a2c0a1820a80a701cc028803300520174033845d08b211842d480e900da0bbc06480530e36434c74283d50ca64382029c0730ca600cc345846100ba019c062845d00a617a40f582ef038a0ef2036c0e900e60144019806d00520174033868b08ba116423085a9053e1cdc079843b0af601f43fa40f383b2434c1ea801d1e924384925860b04f60752074c073006601b402e80670d16117422c84610c0e03a417786c90192194c5108a270efe2842074c03300e600a42d4829f00f501ce01480330b42014402e862b00ce0114345912f08ba116412684610b5246645b180731eb203cc02780af04d609dc2be870b0e0e1ecc89983150eb21b0c06782270202409c303866d014a0604099884101d10406755817881e700cc34580730052017422c81010f6e10ec4d8826901e50406019868b00a201cc7ac802923320a1c5b185a100ba18ac0338045225e117422c824d08c216a43858707087604dc18a805701e61ecc89987590d86033c1138dfd06d6186406286690ed503ce028805d0c56019c02280330d1644bc0398f590052093418a8b6308ba1164230857d03d646fc04ace49035501ce014805100661a2c5b1809523320a1c02e806708ba11642308073009e02bc09780a30afe0a141ea87690d721aac48d814b099a2a1454686990e220cec26d88fe80e700a4019868b23320a1c02e806708ba116423080730191014e0298dd10a9e374a039c43b00e503266eb8c371b6a37743778de0812b00a4019868b23320a1c02e806708ba11642308095030e052a04ac03313a6181c345802923320174033845d08b21184143814b00e73bf42bd93a480a3116422e80330d16014404a88a900521184033805d0c5601142d480730eba1d8c06482ef05663a5c1f983f106020cc4194833301e63ec474e81f519da2252079c3f303d207d407940c98eba1a2c89788a90b4216a414f8b630932095c0a483f50036438411784c7019e06942a081f302010146019868b012a01440648051012a00cc34580730786434a0b3c43b13610576965815c82930ca412e412d8b2220aa092c62b1cd1047e019942482371e3c1ef40ff8102059a06bc55f11e9014604a8029006616a4230868b00ce01745b1919900e622a48978e971d72035c3d180ff04d6185c2e8811b00a2166c09c813b02923d42028c03b0432014449840ff812a00a4019868b00e6019c02e862b008a11845b188a9225e3ae407f82f7045e147408dc11f1abd03fe014803300ba1a2c2d4809516c601cc74b936a81af3ae474b8287141a34141f9859b01ae3b04079c1df029604cc4d740d78a9207b409c819a812b116422e80330d16118404a80d70eba1f14096830701e61e947ab40f3806611843458f890181035e033805d005200cc08d84610b52025409382ef0d1609ac85a85a10c56011406b87591d7203cc391873901fe1b0c08f93bb0331047e0d382ef024a302c9478dd10aa63762079c0290066046c2d48095024e035c75c87590ebe09ac34580f30c2e174485a85a108c218ac033805d008a23bc13b85491c32066c9dd851d062a12d419e82e7023d066e0d381251abd035e033805d034e00cc01485a9023609ac34580f308c2025409382ef216a168431580450f5e035c3da87e90e4615242be80ff05be066c09280d1033e04ea0d3c61b1ba611d4644419b80661a2c3e2419981a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac90c8c6e82ab01dc3fa80ef181a05540acc15908ae35f20acc4f3181a152c891415587d635840758c6f02aa1d042bc8177228605043d986db02b205cc143914d02f20eba0b9d1431ac222846c08e5b101505668a184a5139635ba0aacd6101d631bc6be9343095213cc1fc914708121f443eb83051c7618c40b940778fea03bc0da8155034e01dc062862108ae00546048cdb1abe05643e988592276353434281bd95fe359a0a8c68515423804609407780ee05540d3845718122e84735815080ef055422b807681231be42124077815e302473581a7002a357c0aa862118d6066465280d50366359c57f84311a9a2884155809100ed06ce342802d1215069e0aa84571ac1055631081550366119c0f181a717ca23e460741a788ce188473581bd034e354c5d341bd8c4200540d38d7119c205643e98859227646a434281aa82ab06f40e181c7181e30240ea854d09e6188400a8c0b017e3804079815483ab15342798621002a302c7ce8aff02ab2fcc1558aa1182e0a5c0aa41c7837a071c7358621034e05445d341c7838606f473585e30c4200540d38d631ae206ac7ce80af0cf63454638802f0cb5070e0de86210386303c609872d0d0a058c02541c388ce188473581a71ac6362c34290b9174e18840d38d8b0d0a00546b88e6b085a4c6a0decc0d1cd618846be84f30a96050a0dcc677116506d60778a0701de508c0758c6f181a39ac8a387d1036a22846c08aff1b0a5044696407780ee059a0dac8431eaa35ba0d9c6211afa303466f84f31cd615440a141ad95fe304a0d3ce6b034d06ae6c58aff1b1d069e279854d028506966098aff1541068e00a86211ae20714396804a833f2314571419ba5c203da0ccd17f0fa244aa0bed1e7228505ae734890a80ef05ac2bc852103b601dc87e82a9068105e62d38aff065d059e135868e82ab22fc45e8ae282a3224c6334003800600249464137885a015401e8136829745d49818ef0829313845564147893a4432006c00d1ecd050e0b28142826f10847958e7b048e051c24e8137235d051e62b8270828746e41fe41418af21d0458441378d5e3822099c57d0aae2ad2080c3a506f903ce215841f0b5e3bbc08080f322e903c602a84350c12108a077cd7f01de36546c980f11652335c6b2412f88d64cca078c0f11afd049e1488d3081e3116c60890c501e1046e72b91ae81df35fc6ca80ef023602ac639845b1aca2d645aa85e3024e365c89b9223016a2ea401582af1a61049e22d8d65002a35cc57f8132823735fc0778d951822046c639846b024e35940978133a4322ea2097c031002a35cc57f8b891b2d049e6398c11017e00546b98aff1f3a365c68b867b053200bc786890a8237365404b8b29002a35cc215917500b63c2c6cb8b5b01e6243c68b41018856173c544831e81e750c42d78eef093a133c180830d0346419c50b40ef9afe03bc22f8d951b12040463980f322e22ea2079c0151ae610c457f8d970cf603ca080c09708b62ca2079c57d0a122ad2077cd7f0182338c00a8d731822365404b805b16523c2c6cb84690cf603bc078c4571b1103be99c924081d33bcc8fc40e39f3a2cba069cc7d23f1033e2cf90550a2103260fa818680fb016c3aa84670ab2215c03e8661109e0ab42df8ef1223a109a052c4452329028e6968d6126b23e3a03ec05b0d021564239875510be215c33085ab109e16fc32f8427089612c203dc0151abd00de01b814680e7303c179863680db494c6c7405d85c2079a028c05100ba3602033cacb159e1dbc566405d8cfa3612028c2eb0d02366a022c78b0fe900ce38681870fe900a6019868b00a2014c036875d00e62d743d48073005200cc2d080510d1601743158067008a014c03686530b52049c78f80a308c20bbc3ae8f0908ba03140528b5d04d606043d289b1050601e45e889450d7e2492039c06700ba00cc01485a90d1618ac022805100a601b478f80a308c2049c3ae84151e12033c897845d08b20a2c2a4807315ea24b417b859b014a151c25f84f125fe1b4c6d640738eba09347a687af062a182430380f1018a00ec894406d80a6014402e806708ba118403682ef00e6028c1f982850b0601ec03e809583621bca03ec17d17a2194c4a2407b80661a2c01485a900a201743158067008a1174039858300da028c14283f308c20bbc0298459018a052c237826b16ba033c897824d0b423f9c03d8079067618644fc8b3a80f709ac81386070cda0294379818117a2070c493407380e6194c039805100a602bc03680330d16033c014805d0c56019c022912f08ba1164230843b00f6341403e822f019a025203dc05d00ce00a401980510d16117422c8053015e16a421d81a908c201b417789b10c323f9c2cd916f245e19a4797813703ea07ac42e8135028101ce0288053015e00cc014805d00ce118403682ef0d16033c22e84590b52466403d843b1362288c510826907e228443c7814a80db00cc345805100a6033c02e862b00ce0114897845d005209342d085a9053e095c03680c900e5033e15e80e2819306cc2638b4280e716a418a822f0b8101b601480330b52168402e862b00ce0114345829f00a2095c5b18053225e116412680af035210ec03d89b10c2a09a403687650cd22cea036c66f0a8e0af42638a0480a700cc34580290b52014c454806d024e) (ReplayFast.packedGroup 6 0x15dc96581b926c2431487d8e6b01c6450c75e814083770654057926b15fe06e46358c75110e40220dcc46b005a221c04487d50fa620ec42c9273249e359a0cac015015e31b40ca8d79050234aa0cac195002a00b49358887194e02243eb8e3b0f4e068622b8d70832b00546af92711f990646255855f1659063e2e9826d1c3248420c6c46b10ea42220acd36527e905560d0933e82130ad45fc40f187ce0f8c18a400b829e04a4002800a81cb10848e8837480ef02d403b845d08b2033e6b080cf1af9028e218880b01464732067cfd71819028e26584c50b9a174c78b8b35148d01de02987f5181a15dc03b81611afa057c6a8914302821b6c22b8e5b21f6221a03bc0530fea30346c180770146033c8a18141094a1b6c22b8d61270e344c01d8e5b0972127c07280551016109c1fb802281cb3f246b740cf815e31bc6c284770c3e39ac0168d2d14ea2442051c0af18de36146c18b45169235f40518055019e12ac078842d01aa108465484bf019613e401684770c3e01fc25787d10faa1f5c70d8f811046126c3f58e3b0322063c1ff800f01ca037c2888e2b06361b4439282b7046d03c66be84ab015e31bc6c284770c3e358425a80f1283632a2078c169058629d44ab40cf9b06361430f8b4b007e3544735872d005a14040dc87d91b022244218880b0c7e4734265858d0ba647ec18a870b15c1028e6be80af18de361423b861f00fe15dc6b783fb009a028c01684ab019e358406a8ca909f2020c0658823108a1f9c436850c81ab15dc92481a1267e01e419040cf9faa35ba051c0af18de35bc0268d7d1b0a11dc30f807f1aa239ac3968e6d1ac200f40518ca9005a14040dc87d90fa236044488843086a18fc2c6841121f62b9408492f904ca178430a40a38e5a0fec27c80831046211443680ce80ef2d2c6068d83007e01dc57f80ff1b0240246b0407780ee35f464c8183181a360c0578c6f1ade25d48a18e6b01a901de9358ca9181a360c5a5803f09f201dc57f8d8101fe358405180f11cd61c8c45840ff8aee10b407f85b709fe386203bd26b195213e4606807707d63e2439184ab07b101de0578c6f1ade11c41fd926b1952360c03b8d5081ff2bfc3ae80550aee10b490884210b6e437c2658f1681e312a42c883d681df03c430740a38b222a52029c0b50096116402580530146305c2928c11181249cc41b935917f1036600a932a8147012c22e80a30096014c0ac8d971aca4a2c6c440a38096014c6c28d7f014611746be406d806201b463c40d583760232025c04b01de027422f80d519ce363422d8d83184e3dec6b440d588be360c6c680b5175a02ac8b88c76813b03bc0258d8308ce305404e916119cd027602587f501de02746c18c1501aa115c6b440d58aa6119c76f9347094a450c8a7409d8096360c0778d8d0a9a13cc8918c148103360c00a8d768097012c22d8081013a358c22f804a813b03bc0258081140e0552040c0d5009603bc04080eb1ac2119c66d84f301522e8488188571a5241f40048bb0810303bc06a80ff09fa15f4279809d0a9a073c06c8c6b010206f46b5818d0a9a13cc91d819510ad03667bd913d0cf61a1456180d915fe4bf45c641cf99b6316c1fc81e0813b337c6b08c6f11322e940c68475010212a41fc84f3013a361457f8d810b223dbc0e740ff81fe03ac0f6c07b1ac103fe27980ff102e00546af8f7b18d903fe66f8d6f10f631ba04ecc6f01fe1f9453a809c82e70ad469740d58096116c06a4133802a45c463640d581de012c099817303da03540558ba108ce31ac8bc847e83db281c09941e7a2e231aa0f0c081227a12a491a834310b218bc88541d9802a34420b9c0b5009504ce22d813282ab117c6be41339ac202d40b98ba480ef1124696404b81de055403b804b018a2f942ad8015181606946ad8c09007a115c2168c0f018215f42798b11280a230c0cf81b31ada305c7118c12809701dc077815500964f140994151975e38045d541338aa6119c5ca8025092a3b62071cd632666362a025c0ef02aa01dc02580c102a2115c216803d01c610b42a981330d0a50ac6c5413380fe15f4099855319c213cc0d98ce515fe33a40dec67b033d06ce3428ab482a3119c128404b8aa6119c00a80c101d6336c6af91e101d61a140de8a828007056c2ad846724824a140258633000501de0aa80ef08ce01dc0d981d90aa602fc0758c0908ae0544607847d09e621640f08b8302a245ea0f0c467001e4bb20ecc07701de055423381e1017e03ac22b8ba101aa07620f0c07702aa03bc2339429174e00942a98c9d1db1077e8a888590fa62e740edc62500064f9a0ecc02510ea3b620eacc9d11e106ce0aa81b500ee03bc0aa8467002a2e8c2a9802524e23b6203bc0ef02aa119c03b87f5036607540ec8457181e13cc2a680af1782020421681a511824b7485241d9836606949648c08834b1a140d241d581de1fd403b8155036606d600a8c0a836706d422b83eb0e8205048a181d5015e12940bb8ebd10160cbc1d782871d66245c06a81b31acd075600a8a071abd071e14c93c28387501c68841b582b202bc0d3922118e200b42a981b50bc63e740d58d150cf60a6448541b59b161a1464e890a834f00546b884ab047d056650392211ac5055607781551ab605646b04179a44235f20aac0ef02aa05645d28d6102e7)) (q (ReplayFast.packedGroup 6 0x108426591fb02d501de746844b028501b6396855f028100ee70d8843220a456c2df84bf013e047a00dc0af016a006c6b0803b007e302422e867501c500ee05a801b1ad200ec0368aff1ad63584635815d181101b60f6801b816a006a02fc4652261006e02f845d0076017c00d803f0d2e1fd401481250076017c00d803f0d2e47a433a803101ce3b7200dc05f08ba00ec00d805f1afa12a401f86970fea15840148d85181a12ec6548169058629d425a816112ad017e01f867500da05f402f806d003600ec01f867500ee2bfc35091430312057a03bc01526d231b202fc06d007e19d402f8bc102b2303a02fc06d007e19d402f899d18e1017e018806d00be00fa036cc0d26a2360a00dc03b007e03fc01486970fea01b4092807700da00fc01d80ff0d2e1fd401486210cea00c40b7801b002a0ba40d6416f807e00c43108675035a0a542428d1c80ef01b401f80ff005219d403b816f1af6303a03bc621007e19d403b828f133a34ba036cc0d01fe31bc310802900da361207fc03f0cea05dc07f817da6d22f0207fc03f0cea00c407f8c77229e4d8207fc0ff0c4101de018936118e2120403b41778c4230346c180ff9cd63f3a01dc03b01fe02d4604412f852234a207fc03b007e03fc0978029016a05bc3e3412f81fe00ec05a8bc11826335c60a410f99ae31c207fc03b01cb02d4606403b807e19d401d8d6118d6039422e80e281cb35842358d67010e35a492788590fa63afc761403b81ca03fc01d845d021e00fc22e803100bf19d42358bbe8077017c07280ff007e028c33a81770076309c1498c64807700c433a846b02fa19d401d40ff81fe11747eb8d7c81ff00c401f86751b0634b4312829327ce384c71f40e59b0231d423580ff08ba039207fcd81007e19d407f8d9880bf017c3108031007e19d4097819b005206b41478c6522b244e20d6d361211206962348c788337453c0bbc03126c22284613412f80be1884018803f0cea31d4699828f26c1017e6c08c6f0c4200fc33a8d2d051e189c8a38d850fb200a4448935f1b0500ee018846b025e4c8c875401b807600fc0208aff02ce10c400d82c303e207bc02f91cd0df2180c0bb8e18803710c4135803b02ce07c40f291cd0bfa02d4290801b08ba0aa20bbc17708ba1a820bbc74122861ec440587611cad05ae02a88010076066a0afc579086205dc8a183eb0e82202c8e6849d229a0ebc30185cd0dd239c43d8415988d635ea067c2a91291028e35280290d4500fe05184590146117401f406d839a34b201fc0b5014600fc01480cf00da3024092c485182d01b606780a3007e02bc014806d019e038c01f80af019e267463880e724b501b6340806c81c706446b140a381c6115c0af80a31b06038c01f876d02d60564092416b807e028c6c18d8d0aca038c0af80af18ee02d460a8d1b005e049457f83c902d50496216876d1b320494175943c82bf028c0404125885a057a051c0b501c6115c01f876d014647a434380e3024a056400a81ad0e4e10146b8842d034a2ad20d6c0a3007e1db48f4868701c604940ac81b9085a06b490581bb287a304a0ddc687287a06446c541ad885a015457681f1035906e600a8687181635d429d8bef1a5506b690880ef0359028e01f876d01c604940ac8c0d1afa360439385610d061c040b080a324162bac0f589b282bf391c0af41ad8eda15ec06485390841069656581f102bf03bc9084159886a09ac2d792510c3a3f9c1449026824b02d4092414184a6223c22591d708f904960718457007e05043b6815923d2057c60780af178211ac5f986870906216476781250e4e1a1c4458641182e164c0d6415f828200fc3b691e9015e1a1c0af8d1517fe31820afc0af0d0e0a64017890b18e21c9c017829921a2317c8784159828206d40a081d9028200fc3b691e90d0e0a64017890b002a02bc636414181c6115c6068d131afa00fc2b0872721a21f5c71d81611efd03be01e80ee81c702d4071803f028230546b4936f184d0506071814102b105761408d2882b300fc343820d18123afc60e414181c62dac01f40ff825e00c47ee936081c702d46068d83268635847e68c0c814726d40f58aec807f02d401f405387d6188201fc7f5007e1164029407782ca2042029c077007e18aca01802900a602bc07180a301fe05bc6048c13063a4b5a07fc45d00da11a407290cf10b21f4c41c80e71ed212bc6b140e59ace48e46c5406d80da35aa071c01518da302c6af846b0062117406c40a380aa20042bb80a2807f01dc02980af0fea00fc0718c7716c200546bb805501ca35a42168f2b01fe10846cf91fb099647f40c7815d13a22912072c0151aee02bc63b846b182a00b45b08577007e12b47e690eb113e057c4438d5924d60b0c73491fb02aa057402f8e1881c701dc02987f50aee00fc057801501c62c6c5e08c0b034a11ac02a92d7181210b4795842123f6132c0c78c130366157c12d40e3807e1fd4057819500aa2004071842d1e5603fc21091fb0996063c96580e503220be2072c195007e015440080e301fe10b421084cb1e5647ec0c792cb007a00b49b080e501aa39aa071c0af0376038c6358c79005a12b433d846921d5038e0dd819500aa20042bb803f01c610c440591cd099613142e985cd1e2e291c0ac87231cd63b0c7e687d926fa35aa071c02d08d6) (ReplayFast.packedGroup 6 0x64c241800910b21f4c437808281932eb45d480f91d624c0201fc03f01032e0c23c8029175a195c00a8ba300be054201fcb8308f200a45d68b8d08d600545d18081007e2e5406480e38cea1a1c34287f517561d7479040c9a662490201fc47900522e0c0408bad09fa49ac88887f5005a00fa040cbad175203e40ef4073801e2e8422d800f00df13f42af8b83175e11a4888806e801f003c04080c9015601ca064c015218a302a040c133001f003c04080c90156514466d40c9801e43146044081801e079a036ce1b02e1003e071845b22da02ac0368e01001e07ec04087f524d604da040c4fb10b6214c040400f80da11e401480c910b2215c42d87d30f9a12bc60a8c1117f23d9c23384f3001d0326986923501de365203bcc1700fa3042036c45b08f2031403b842b22ea12fca0285bf00b613f422d80f708b20494234806d245e0ab407f910280db13f403682ad019203fe17980fe80db3bc40c180c910ae213c7ae806d157a304207fc85910be1f4c2d58f77182e4c4c60a40f7885650142e9917500b606747ed8c010c4205a407f92c50da90326072930c813b13f423c80f680ef116c8b680ab09fa049c23c80770c561a7c02d84fd033a3f6c04e81fb1802188436a8599023e4b1417f811d049204543fa905d0e2a50642979379019102760ce805b1fb611e4315869f259613f404e876d0aca1c9c0a0874d02d2044c2ed86ad1d0d05063b6857b15d904de27e812785e63d72092ca711965047e3a48f3280ef116460a8d9f00ee366208ac57702a9044e02d842701ff39ec09a40f988f219d4343804a81ef159c16040e388b6038a077c4790cea1a1c04e40e588f219d41e4809c81c743148b88bc081ab11ac0d240a58c6a144a007c00f20f9027e8d888590fa6076a041d2a51f2e18cc0414081895604349444077a74612ba039d451102d01b6233854d0a65017e3428190807f159439380a5173d00ee95b90472035002e00d8457000b002c03680b5000a06d46064005815e002c036800500761fd4026800b00da017c01f867523e100ee002801b001600ec03684590101001600d800b000a00ec057806d08b200fc33a8d6f1b0635f463781611a5a0fec2388625052600b40478a390fa21fd483e80d509f232a2026c0151ae100ee026803b0016006c21a9251094a01b405a80ee809b02d4606801b08b235f46c18d7f287e34b201dc00b00da02d40d380b5181a006c22c8d831a2635f40e38d7e801703fc00d8459007e19d400d8005016a002c0268073015e028c06a807700821a7c04f803a80ef00546198bc517b211ac5e44073809a002c00d8005016a00fc02080e5015e116409b869f00ee303c2558072809b00fc00d80e3009903be00a823e81c7002c01f80a30036001402086750052038c22b80f7015e027c03b80f918ee11ac07740f9832231c46558d8b1a5e11ac58740f7807e028c014800b01ca02060ca808081df36343498d9481cb006c22b800b016a069a03bc42d00aa108473d803d023e01da071c01b000a00fc05180290076002c00a8d75038635da01dc055100200ea005c0b50016303201dcf2b0baa198c216805508420fac01e8041026e15dc26285430e6a13fc07c88ef067203da005c0af007e006c026801b007e028c01d8d6f08ae35f4020800b013e135a005c03b1ade006c795803f0cc600a46c18d8118de028c33a8d13026e0a642bb926b08ae150c80f8ca91afa060c223800a80ef492c07b403b816a3034057807f07f6104c01f801b0cea00ec6378ca908e2115c6be84f900ee36142e18a751ee234b203bc01b08ae35f40148d8308e20fec0a784f9005a34b483e87d1240100ee01d803f0146001400d80d51afd00ee00d845702f10016057800500da03fc01d406d8036116457f80e28077006c01f803b009b116434f403b807e028c00d8005016a1884020867500523cac331803b01de027c036804d17a6303c2e58bf880db10b402a84211cf616dc08f9211022a07943a8404d8c4201346388d8d195606646c4404da29e18845ea808d0fb21f4c44888592362049c6ca403b8052006c002842d016a188401e803f0cea35f46c18c0d0e5a39ac0b2802d0a023c4c3ec87d70896224471d86411f061442002c01b08ae02d43108005007600fc00d84590cea020400a8d710abe013201dcd7d1b0a039400d84591b06187c01f86751d19001600d8457005200fc00286910fea00ec8f480b5007e19d404080151ae20136310801500ee302a01dcd7d016a15846c18621007e19d403b8c0c800b02d401f80a30052188433a8081022649ac002805f0076303c5e991f50e5a2f542af84f923ad00ee73580150c4235c40e2806c800b00fc051802902261d749358577010218846378d7d1ade098c6068ca9009a1cb42388e6b09f200ec3e8886d011e1444952800520aa21142a187f320c9044e040803f0cea049401f8675002a044a092c6211afa360c6bf8c0d0a9601de73580768227068c6b940e3803610b401e803f00821a7c35080e32422044c79586f90bfa063c208880b23f6395a08fc267085a01542108e7b100216dc01e880f044a10440a38121099e0c349da40ef9e560154400842d084216dc57f80b5007a04dc155857724d6132c2a1817f23f63c5c07b837901de25a41a888ee81ff115c00d40e38c0a3caa04fc42d00aa))) (q (q (ReplayFast.packedGroup 6 0x24039800515fe01f433a86851b3a3464784829921a20ab43ec8d33102a465a03ec00900e6001457f807b00a6017c73380e880bf11e4004800b00be3392029c07d08f200240058073000a01ec22b865719c202340d5403d885a00f4307805280fb115c23c8009001615b4670407b801201cc03780a900f62fcc23c800b17ca00140358457181e159c57f8c131e561754216808110ae216c427885300fa30442be84670366438c0a5407d80aa10b421084bf001e4ad426592e123b2484203dc009000a01cc57f806f0152304c23c800b17ca115c607856701022164767828d17f101ce00480d3086a11e4005881700f6159c27e807300fa0054636804f000a00a401e80990cea03e434387f50eba49c48fc87d90fa21f5c40a8e171c76035c928826b094a1cec95b926700fe329a06bcd2b1a224b3415680a727c619c40c18ca720a21eac88b409980f601f400a84790012002c04c881681a701ec03e801508f2002400588171aea1a1404cd27101d1023634291d480ff06c407693e080fb116c0da407b802a0682039c09700df002423c800b11f9014e19d9210800b115c002404b88d24782002c015000900fe0548008800b00fc6b88015000a00fc6bc4005802a00fc00480050802012c234847900162f5c8da404b8cf6149c6bb4005807e001400480a91815001601f804b000a205a025c45b01c100fe22c8005007e012c6c6403f88b201cc22c856700de021c0028053009600fc07291b480ef19fc6724073800a012c6734053800a012c22c8d8d08b200140258ce7000a012c22c8d9f000a012c035845b08b201bc234805327be19fc564405388d2159c004842d00aa108425f8f2b007a01dc2d7826b00a60a1c92091f90cea1f54429807280ef002402a90511cd2008c8fc80c70faa346c3f5802f132101be22c800508b6012c60a4005801211e40024053885a015421084c5001e00f48d7812105a1012e22d89c10c5600242168055001e11e405494050b7e01bc072807b00a6078c241804b00ee01f46cb8d8f000633a203ec00908f2078c24188590fa6434403f862b00961db42bf885f0b563b3c035861f00fa4c2432e819f19c6362468b8621055a13e48fc86391de232b4143858d035d01be00480a9013211142348c171b1e33a499a80090152305c2b6815b085a501402a803d011a106406987d9094a4b2c40a925100dd026600480a90132035c670938f181d038e80191a881af19ec30f8009085a50142df80a900aa02748d4885910be215c3e985ab0cba0ab4a0b93e30306035c64d808d1f02223206bcbe525622f4a04cc0090152305c6c78ce9266a00240548c170ada2c4425f842d280a015401e924123f219d496587d90faa2054429806f00e710b401e826b0b5e49440b3861d094a3e52037cd371a3a41449668023055a031ca0b93e3030604a46594053801210b4a028b1100aa11e434f93290bfa046c39d400da4d23c6a004c05308be00345d3800908f201cc075800d171a11ac0374073801a2e9c006847900522ebc234806fa2120022029c00908f2508c22e800d174e11e4014806e801b003422f84790012508c22e800d801a0024015847900a603ac0398ce1234e31c2039c47901d600ac929806880a711e401480531b1e11a40068ce125be0022029c00d00a60022034c8f718b5014e015847900524c1c47b8ce8801b014c03480ab001a31c2029c0530012035c015840100e643b2029c00901ae00ac04c922d08f203ac200844508d6309c240855f263a466c33a86870e461cb43fa80531f11026623c80eb0056026206bc06908f200a4004802b0156026606a90ec80d311e403480c480e711e42358467165101a603487f5001211e40398c0f1f1a20ec42d923b10d62f0460b802901d501ce03487f5001200ac23c8fd7169a2d4403980eb1b1a31c4343846b26da04b43e5407380d21fd40048479005212146c7406980e600240348479005201ec9168b7880f711a42338d9680d311e40398029001200ac0348099181d01a603980690e7e0fac2bb847900520024200807b1b1e11a4073889f20d60bcc33a90fb022a298c3db407b9fae0022034c62108f201cc0148009005601ec0348099a60e305a03dc6210012100460780e715a901ce0048479284501a60b280d6801b4864004c00d1742002404c400d801a00246b1845f001a11e403480291ad2302403d80091ac6038c635887518ce1f4c42c935b22a21fd46b28c9925ee060c0d88cdb106a01ca071c479005235a407180ef0d0e1fd407986851acd03ce3ae8f2281c73024012818c80d300340048d6304aa00346b58c09004a4e0c694400d88b6115c7cf800908f2303c00a8d7100d200a47008d8d1b1600346c4846703a900360048c0f1f3e00546b8806908f200a46c68025289a0ab46978c9d0c4a4f9c3ec87d5102a1f340064069801201a40048d8f08d2303c07180091b1e03dc00a8d711f3e10aca0285bf01fe002400a8d711f3e11e407980c481ff19ec00480151ae23e7c23c944d055a4c4c428812a81ef00246c78d1500d200244878c0e81c707546c540c985361402048d2f51c55020e565814912110206342848680e704442b68e88807f11a46fd400f8df60242004c00f1742116c0078073174202045c1803f1722053c23c8029175a2e3400a8ba30192038c2358b910abe) (ReplayFast.packedGroup 6 0x187c23b8657012e035c2b1812502ae01fc093862102da0b0c08189568003025c00084fd002a054c00384ad000e000404b84fd113e0052000c0bf000e100400d8097096a039c08f8015182a158c0858001182202440848a49092e15d40ba8a4a8123195c0488913092e15d40ba8914823f001c08f80070802039c88d40bf817e001e003812d0256011c05b8ba0800f04b4229812b1ad230240958006825b04ac07040018956055c08587e3000204b2095c45b025504b608587fc8257113c00d901281234b9c163830d1d8d001e0038d28808f4864023406d812e02f2023c0970122011c23b86571ece01b43e4409188b6018c04b801b0179001e23b82b513de0a4c0038001012104a6466849311a1049e2b193cc824b05140c29265256d04867dc8fa0822f002c0074115822e2e8205fc115001100f62558061208e144a00dc03d017202fc90c801a8237058c08e401b8036003a05fc03d017200f405ac45b01c100f605a80bf012e3f5c01e40bf812e00f405f801b0235047e6c694111a5d0456071941100f102d604b803d017e045400dc097016a006a08ec0272155021604287be8237045408d921908a22e9a08dc1152432003a08acba108ee195c4198114807b02fc01e801b817e02ec00d40bf889e02fa06fc561101102fe00580be802743e4436887120961fac00980de822b04343ee411388a600a2082c45f002b0054607410186120c5200ac451020a0052001c0030201043e00182628127000c0494103800629d207fc0030bad03e60018d5081ef000c62040f3800630fa077c00317b503b60018bfc81d3000c62140e5800637ca071c0031b0503860018d6081b3000c6c240d7800635f206ac0031871034e0018de6819f000c6f540a1800636f204fc0031bd102760018d7e8133000c67f408d80063302040c003198501fe0018ca880fb000c6c0407b800637c203cc0031a5901ce0018d4480df000c6a14069800630c202fc0031ba101560018dd680a7000c5cb404d800631ba01cc0bb001500560268ce1009a005401c80b9178e2e1c02384771ece1f2470d86df1c550136228801480972e5401fd21919b500f65c19219181100e605d8015802a00be0018cde802b00240018a7518de11dc00a8047216d005600180b51749003e0018ba48013000c60640058006002c66f4003801e0014001803900a611e4014800918f201cc2b68015264e35e2007c00308f2017a001c06900064d340348009009a11e4005863c800701a402680031ac6003c9108d64801f000c004803f007a00e403c8431280a174c2e69175009e003c002862b2806012c26584c50cea1a043fa802f1a1e09ac4d8806f0e161b0c81c83150e661d6c39083c51de100be001804d001200fc6b1803d00d200bc86087d71c761f54429815b163e015401c8079086245d425f85e3000a18ac07387991e86042c28984ef19b225ca03cc069002a013423480050a4e00c406c406f801200e413580050d2e1c1c4d8404b8ada012c034c009007e02a4004803f00d215b40378039264e06d2037c00900f600fa034c03f001211e400580a917c900fe01f80a100a6002423c800b18b500e601c806900de013423c8005005201cc03bd2311b1d01be23c803900bf0014014805e80d30024034803908f2001401480a9182d01a601c8479000a00a40298c78807f014c0018c6a807311a401c803f009a15b4034806f1dbd01a601c804d007e06fc029800900ee02a40348c7080ef00fc01c9295182500fe001805318d600e42b68d670cfe00fc8ea8c08807311e4004800b00ee11a423c800900164b5c01c407388f200140148009001633a2037c00301cd01560df80030ace3cc2029c009012e001423c800b036d013622e8004806f05846704005800a013423c803701d6496463b404d800a002423c800b19cd00de0018d69000b00dc026800508f2021c6ad404d8012014c01b800308f2002c66d856d009a2bfc0718d6a809b000c00484790016336c2b6808d1acd00f623c8009001600e60018cda806f00dc23c803d00e601bc07588f70bc6002402681ab18e20154218867b084616fc0b99388806f11e401e807300de03ac004800b102e202c25f800908f2002c40b8aff19c202743678ce901aa12a401c867b23ea00dc42d816710a6040a037c06f00f2002403dc0030152302203cc0090abe000c00a8d5f00aa2bfc21884231ad616fc8d4885f0b562c1a039c47900e603ac01e807911ee00f4039847901d6043c6c5407988f200240058ce1013a316c672862908d61a1475d4073807a002403780031ace30243428d03000611e4004800b19b60a8c90d8ca510b212d4767812f0c4205b407381570216261403c88ce80df000c6b1403788f200240058ccf006e316a035c4ab27a100f622f803c80bf000c6b54053802a000c6af403d800a000c60484791ab50016001800908f2006a001c003218a00f2001c005000611e4004802900de02a460a403d800611e400280290599000e0028479005200f407c807b00a6017c07480032671017e23c80090016338c04f8cd0807b014c0048073000a2bfc23c800b00d6015421684210996003c2db806f256a0c5401e84c500f600a422b80a91e56175402f815b00fa4b84908833300fe19d43428d9d04ee34cc39a918f09560a4c70380ce80ff064403d407d80f6)) (q (ReplayFast.packedGroup 6 0xb9417183790d8612dc15c809311ba275427389cc80df07a4078834f0d990006950809b245e06a495a8023276a033481e926b0166025c0558029000e00040f581e502d204c4797854101f20aa43a68669206a0d84a028fe708160172000c317276a03440108019019a048c00385230d9a0d3c00082a7070a0e342d28233067208bc3fa8027814600fc9ba89b480030d5c0df8945124a0edc00087fb1062437401387470dc6463c36b89411292254406d8791119207c44a54027928a0ebc4a98fe70f0e2542011c097035202ac0598029000e1d8c22b8f1f1e5e07d40f580230d9a166438e80f90552043c4a98955128a02343ba80e480471d8c79781eb03ea07c42a480b3035202bc04b8457001e151c78f80ab0052001c917940b004e008c021840d054e251c034c88701fd009ea0586bb0d661aac22b86b70052001c15d82ad03f2080401387230e9a1c7401e805f1e16132c386903d266e0b8c6fe83a480bf01ac019cee300bd009e35584570ec600a40039305067e00cc700806f01e601a407780ed07f6012401380cb010901be012808b0fb2205413f806f00e500ce0518032812f02cc04b4007800e0022064c54b21e9031e05b8078818706c406140c1a4120d541e380a6817302e401d40bf88aa00ea05dc0b900f900ae01584a90ac24c5205ac5631569014614980508153001400740a18142117407140a1807618ac04fc0eb08ae038204cc0eb0075004622e800a800b00ec0028011012f00a407580e0800300040cb4091800231da03fc00118e101f60008c5a80f300045e04067800231aa028c00118c9013e0008c728023002c01d800527f20382005c0010015001601d80a900120014029845901c6004401d404d809a23a451784e71451013602688e709c228b2026c4db09b223b201fc051005201f434180e2807700040264039800200a4005402d954a020c90b85231d6a03f4565890913860c9c2748ab50a722b3c1dd802d0d8a1ab437286e1157e019c5668757117222942f38705158a178c74c9126805b485c29c8eb501fa270c01690590a2e14642b980671316070404c402d893a114425b401380022e9c63880b101ad001e00380e28017013406b800b002603ac07180e108b600bc00480c50023013c2b184ab021600b401d807f02ae0484257809d0fb21f549f188150fd60ab44c8801111b601e2009c459002602a4004802f24620382009c4610189002e06b8039012e00fc005800f004a0364071810d0956058404880790026480404e87d524921fac063811c80e300940384097807211640b08096807f00fc06b803901f2045c07184ab019239ac39687d5278601ac3f5809d0a92018408d81a900fe031c8149418807f02ac00480d701f2116401f406f9dc201ba04bc8a701c100fe03c93eb01c100e60558008800f0a4c03c4001800e114c0008113000f00e400380b9007e116c01c408d8e521cb4067407180e20232048c07500fd01de393856100d7058425593ed1f09012e357937a807b03bc06a80ff007900e6025844f000e00e47e2405388ae035a025c03f000e02ec029804b10ea0452029cc09009748640258bad0096014c01f8b9d052611449478ba680a72e0c025c03f0176001a01fc0e12432045c003c007089e014a003c03f000e012a01fc053016e001c66d80771fae00fc0038ce080a7001c017403f807e116c035403f800e00fc035800700a602dc5ca4053800e0014029406b812e01ac05e4077800e2f92035c45100d501165128a11008a2882035c0070009006e24988cc800f001c230800708b2006a000c00101b1006e003801b00d6114c00080f7014248c404f406b88ba001a00dc113000d00563b28491091e0f2c2a14007800e117c00a4007800e00542288008802b001c000801b002a363c60b800101b2226405b8bae802b006c003801500d64864048406b80d6001c00d8015080212d408184a90ac602dc07d810b02ae43fc7cd8e5d147a1c8c396883f018e004416d80f9102a05b403c81350272233c0ee833f24ee0a1c877406b800e006c00a801b1132011e22a800e802b303c01a810b0952158c004907121fe219c60889f7097e005200dc007003602d4004401b88aa001c2278c08802b15d47d54007802a001c00d84511b19006e00a8047246235a200ac00700d6006c22880152462362c64e88a0802b410c03b8aff017e080c00a8d70817f02fc3de903f1a2902fe6b88cf11a2101de000807680d7001c227806b00db11446b1406b82b6158c27e800700d6113c01690c10fae0a743ff8e3b01ce3594085851320da074c39187f507a61a543ae85750f6501ae0008d6b008f113c003401b810e01b200ac15b0ac6042c77b84ab12e61f5c3ff8e3b03a60744035906d0a260c64152818b1cf1001e043901280030004003801b005e11446704007800e195c04b82c3000213f400d802f19a2113c25582b5096a336c00a8cdd24e620dc5218843086e476c6724015805e10bc52140078002011c00d8b948003000404b8007002a011c0488001017d001e8078006800300042308007080213f425a84a9020a195c04b82c3003603042b18a490926290a082c0070952446c08440fb81f601fa048cba7016e035a000c0010122011c5d68103816e038a048c001012213f404380bf812e0412048c00108aa001c20080e7096a) (q (ReplayFast.packedGroup 6 0x3600180ad000602c4005810d002e0004006817b027e005400180010162046400d88d10ac62f9200bcc0f002b003400180150162002a00ac001002a338400a8001193632540128ffd00c100560438001002a00340bd800f0016056c2b1800100c6044408c8128802b003400180b10002326c043817b0216005408c88cd0016358c21488271ae100568078001002312b401b889e801b000c0588001023211442278455096a123c245800d002a00446124015a756002a008c11900222fa2006c003002a123ca0c848b0362005c02d8ef1001a501200bc48f002e000c00080b108a211542298119001606c49f0903527aa04ec0c0838b004e122c00f4017800602c40058001023200840128451089e12d401484ad19e602243ea87cd00ca012482f8dae802b000c0008113000a02c42288015003a005c2278455004621d408c84b5004212b4014c48b1205008e0028023091e000c0028015003a06c4a0c93e1206a07249ea40238006000400280b108a2005400e801708aa008408c81b1091e4f8404a8023206a0532010c11100150076001801d0916501200ec0030cd2123ca0c4017800a113c00180010226005c043801d206a4f5400284510302009c0d8813b071602c424581190016007e08688e4803b000c002848f27c1005e001800508a202c40058001002e4f8408c84b508aa12249d58be8802f000c00284510162002c0618001097e40d49ea801702da2fc45f6802b17d1005e0018015036204ec9ea8021057a001422880c300020d3c75c83f308aa246ca0c8bf117da2fa424684a9150d005600181b1014e00749ea8005015a015c02c801f002e4a8c77884510186044c62e809b0002123c248848b002a19bc33693e1012a285c45b8ced07060e3c35e85dd23da39a4022402799ce12545f2402391d623640e588e2800b000c08980eb01c2116c0048001010e00140624021871e3f6200cc0b30005004e0568002801f02c4001c01300fe0064000807d0076113c001800b007602dc03c8021001d000e00c80630005008601d815b018d006600c8023004e01e401480350042013a014c03b02ae02ea013c0191fae008e009807e8033019c227803a8027114401d400f914e019a001c0bf0005002e0078ba700162ea400980192785003e228800e804313cc0644019973a00641498bac8027011c5c1400b808e2e0c010933100022e540a980a90016008c2198fd31741002e01180a9001615d434e844f08a22e848a380130fae38ec0008b9502b62e8401084a90ac649bc0528001016a2e52005c02100022e540548451089e2e8400587f5174e056c04787d71c7612a4836402380422eac4508ba1089e02a2010cbad0033114c007401189fa158c08594371225000e05e8001802200040018067003211847eb8078803300040018067003201e40088091251e000400c805100f1000e227800280230004008807e8033000405c401188a2000a005c031004a2e82001c03b000302cc0008003000f115c00540038002038400880ea800302ac78f80b3015e000c007800100b600a4003801901c6002403b87f4803300cc06a400388ba02cc04f4001812e115c05981a9015e003c0118097256a02ac00080c100063c7405980291fce006401382a7055200840fa81eb07510086059802900423f9c034802d0752079406b810d0ac2248c393807101e500b605981ef03d20cd449094091c024944308802d019e03a47708054805b043446888d70f12234a013c02703d20cd41d683f0804f0d841d380f880331b5c3a34003816602ac014800700323c7c025918f000607d40f791ab00b9000e05580b3012e00040348f1f0032008c01487470dc61ab435886a90096463c3a68723018202bc0078007245e0aec95a80030a9207c40f5803d021a017c03588d51e16033c38080d2800702cc00380af0352000c15383a3059e150c2a082c5287203d473181d70b5a17ac03d40038006079402e4019816602ac0008069035200a4003922f05764ad405780190aee1d747838f870f5a0f4c1f683eb008219943488101055211041cc4019800202cc057800f01560064010c0cf01d201d40404019816602ac0008069245e00640fa81e9135e199c3bc4019816602ac00081a9004603040148007245e00643338807054e0aa401083a903d6037c06b4021844e502c2a34019816602ac0008069004603040148007003203e4154817f06d2253c3c789448033008c00080c1015602cc014800700320eac0f5882506ce28543c88a3a803348bc0c386690352317405980ab000201a401180c1012e00a415d92b5054e010c78a80190b5e185c10e83a903d61a642b080d6803302cc05781a9004e00fc0f581e5073a006419e8101088200b200ccdfd28161502000c023012e02cc014922f057606a495a80ab015e026c93593b5019a4a8400c802101a240f40378001027a043c366804d054e0e141c685a504660cdc19c822f1372028c0398085007e061c29c840b01050216067816101d101ce2d286eb1dde10fc2c586c2809b02ac05992b5035248bc15d802301364ed406692a100de0004087813d207a0344010926b015e025c014800700e60ebc3a3918f0d5a1b5c309804d04e6024c4e480dd1399013605980ab012e06a495a8023276a00a40038e01206a15040f8804c80e700a40038fe7065a) (ReplayFast.packedGroup 3 0x40df80050152002400340018002000a004c013000500060008016800f018c0624005801e002c003800180060064002800900220002003c00502a6001a002c007000600640098be5000a00262288002800f001c9878000800f000c00c80130002382c5f2400582a6097a001c00101420052000c00d089e014c006844f000a00bc00180090002488404e4005801a113c054810708ae035c0ab80070956001404e90f914a621c2003c00d089e001a00bc00f00150036070806d01c2006466d80131812003c00590c30fae38ec27e800d1aca039c94b400d81c213f4006401580720262001c0ab0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31814 : (runProg 6 (evenMask 217) (s31814,get4 s31814 0) p31814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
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
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h85 h88 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z878 u85 85),Z5436,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1712,(R Z6967 u85 85),Z1712,Z1712⟩,Z2677⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3784,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1065,(R Z5715 u36 36),Z1065,Z1065⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7122,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2867⟩,⟨⟨Z560,Z5010,Z560,Z560⟩,⟨(R u91 Z1381 91),Z5870,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2333,Z7474,Z2333,Z2333⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z723 u74 74),Z5146,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1527,(R Z6718 u85 85),Z1527,Z1527⟩,⟨(R Z2486 u108 108),(R (R Z7663 u24 24) u88 88),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,(R Z5469 u36 36),Z923,Z923⟩,⟨(R (R Z1813 u97 97) u103 103),Z6992,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u37 Z2706 37)⟩,⟨⟨(R u72 Z331 72),Z3854,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1140,Z5752,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R (R (R Z7320 u24 24) u85 85) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2909 u88 88)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5039,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),Z6068,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2378 u109 109),Z7525,(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z754,Z5174,Z754,Z754⟩,⟨Z1545,(R (R Z6819 u24 24) u88 88),Z1545,Z1545⟩,⟨Z2571,(R (R Z7686 u24 24) u88 88),Z2571,Z2571⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),Z5508,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1869 u108 108),Z7014,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2779 u38 38)⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4575 u36 36),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5776 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),Z7374,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2944 121)⟩,⟨⟨Z673,Z5089,Z673,Z673⟩,⟨Z1455,(R (R Z6455 u24 24) u88 88),Z1455,Z1455⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7591 u85 85),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3200⟩,⟨⟨Z778,(R Z5237 u36 36),Z778,Z778⟩,⟨(R u91 Z1585 91),(R (R Z6889 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2597,Z7754,Z2597,Z2597⟩,Z3326⟩⟩,⟨⟨⟨Z139,Z3696,Z139,Z139⟩,⟨Z1018,(R Z5615 u36 36),Z1018,Z1018⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z7083 u24 24) u88 88),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z2831⟩,⟨⟨(R u10 Z482 10),Z4945,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1329,Z5812,Z1329,Z1329⟩,⟨(R u44 Z2233 44),(R (R Z7428 u24 24) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z689 10),Z5120,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1505,(R (R Z6484 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u44 Z2447 44),(R (R Z7644 u24 24) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3247⟩,⟨⟨(R u72 Z812 72),(R Z5378 u36 36),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1632 u24 24),Z6928,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2646,Z7790,Z2646,Z2646⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3508,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z5443,Z898,Z898⟩,⟨(R Z1737 u38 38),(R (R Z6972 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2682⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3810,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1100,Z5723,Z1100,Z1100⟩,⟨(R u102 Z2048 102),Z7137,(R u102 Z2048 102),(R u102 Z2048 102)⟩,Z2876⟩,⟨⟨(R u10 Z577 10),(R Z5017 u36 36),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1385 91),Z5954,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,Z7482,Z2348,Z2348⟩,Z3093⟩,⟨⟨Z729,(R Z5151 u36 36),Z729,Z729⟩,⟨Z1533,Z6729,Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z5473,Z927,Z927⟩,⟨Z1845,Z6997,Z1845,Z1845⟩,(R u37 Z2720 37)⟩,⟨⟨(R u72 Z380 72),Z3862,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5760 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),(R (R Z7335 u24 24) u88 88),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2930 121)⟩,⟨⟨Z640,Z5064,Z640,Z640⟩,⟨(R u91 Z1421 91),(R (R Z6122 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,(R (R (R Z7568 u24 24) u85 85) u88 88),Z2388,Z2388⟩,Z3173⟩,⟨⟨Z759,Z5178,Z759,Z759⟩,⟨Z1549,(R (R Z6824 u24 24) u88 88),Z1549,Z1549⟩,⟨Z2580,Z7701,Z2580,Z2580⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5552,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),Z7024,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2794⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4906,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1254,(R Z5782 u36 36),Z1254,Z1254⟩,⟨Z2211,Z7387,Z2211,Z2211⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 Z677 10),Z5093,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1483,(R (R Z6463 u24 24) u88 88),Z1483,Z1483⟩,⟨Z2435,(R Z7619 u85 85),Z2435,Z2435⟩,Z3206⟩,⟨⟨Z784,Z5314,Z784,Z784⟩,⟨(R u91 Z1592 91),Z6896,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2616,Z7758,Z2616,Z2616⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3727,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1030,Z5634,Z1030,Z1030⟩,⟨(R u37 Z1961 37),(R (R Z7107 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2850⟩,⟨⟨(R u27 Z518 27),Z4958,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1351,Z5843,Z1351,Z1351⟩,⟨(R u44 Z2242 44),(R (R Z7432 u24 24) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z700,Z5127,Z700,Z700⟩,⟨Z1509,Z6536,Z1509,Z1509⟩,⟨Z2451,(R (R Z7649 u24 24) u88 88),Z2451,Z2451⟩,Z3260⟩,⟨⟨(R u72 Z817 72),Z5397,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1645,Z6936,Z1645,Z1645⟩,⟨Z2651,Z7806,Z2651,Z2651⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R Z5454 u36 36),Z908,Z908⟩,⟨(R Z1762 u97 97),(R (R Z6977 u24 24) u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2690⟩,⟨⟨(R u72 Z285 72),Z3816,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1104,Z5735,Z1104,Z1104⟩,⟨(R u102 (R u72 Z2053 72) 102),Z7160,(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,Z2890⟩,⟨⟨(R u44 Z583 44),Z5021,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1390 91),Z6022,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R (R Z7503 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨Z738,(R Z5156 u36 36),Z738,Z738⟩,⟨Z1537,(R (R Z6767 u24 24) u88 88),Z1537,Z1537⟩,⟨Z2553,(R (R Z7677 u24 24) u88 88),Z2553,Z2553⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,Z5488,Z932,Z932⟩,⟨Z1854,Z7001,Z1854,Z1854⟩,Z2758⟩,⟨⟨(R u72 Z386 72),Z3874,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1162,(R Z5767 u36 36),Z1162,Z1162⟩,⟨(R u10 Z2135 10),(R (R Z7340 u24 24) u88 88),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2934 121)⟩,⟨⟨Z650,Z5072,Z650,Z650⟩,⟨(R u91 Z1425 91),Z6262,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,(R (R (R Z7573 u24 24) u85 85) u88 88),Z2403,Z2403⟩,Z3181⟩,⟨⟨Z765,Z5184,Z765,Z765⟩,⟨Z1553,(R (R Z6828 u24 24) u88 88),Z1553,Z1553⟩,⟨Z2585,Z7736,Z2585,Z2585⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5591,Z992,Z992⟩,⟨(R u102 (R u101 Z1933 101) 102),Z7030,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R u102 Z2798 102)⟩,⟨⟨(R u65 Z450 65),Z4914,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5787 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),(R (R (R Z7411 u24 24) u85 85) u88 88),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z681,Z5099,Z681,Z681⟩,⟨Z1496,(R (R Z6471 u24 24) u88 88),Z1496,Z1496⟩,⟨Z2439,(R (R Z7635 u24 24) u88 88),Z2439,Z2439⟩,Z3210⟩,⟨⟨(R Z799 u8 8),Z5321,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1603,Z6917,Z1603,Z1603⟩,⟨Z2627,Z7770,Z2627,Z2627⟩,Z3372⟩⟩,⟨⟨⟨Z177,Z3745,Z177,Z177⟩,⟨(R Z1037 u88 88),(R Z5668 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1971 37),(R (R Z7112 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2857 u103 103)⟩,⟨⟨(R u91 Z544 91),Z4980,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1357 u74 74),Z5850,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7440,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z707,Z5134,Z707,Z707⟩,⟨Z1513,Z6572,Z1513,Z1513⟩,⟨Z2464,(R (R Z7654 u24 24) u88 88),Z2464,Z2464⟩,Z3266⟩,⟨⟨(R u72 Z821 72),Z5404,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1654 u88 88),Z6945,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2658,Z7814,Z2658,Z2658⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z914,Z5462,Z914,Z914⟩,⟨Z1791,(R (R Z6981 u24 24) u88 88),Z1791,Z1791⟩,Z2696⟩,⟨⟨(R Z322 u8 8),Z3824,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1114,Z5748,Z1114,Z1114⟩,⟨(R u57 Z2083 57),Z7297,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z2897⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5029,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),(R (R Z6055 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2368,(R (R Z7508 u24 24) u88 88),Z2368,Z2368⟩,(R u57 Z3112 57)⟩,⟨⟨Z749,Z5163,Z749,Z749⟩,⟨Z1541,(R (R Z6794 u24 24) u88 88),Z1541,Z1541⟩,⟨Z2560,(R (R Z7682 u24 24) u88 88),Z2560,Z2560⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),Z5495,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1865 u108 108),Z7010,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2774 u38 38)⟩,⟨⟨(R u72 Z394 72),Z3883,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1170 u24 24),(R Z5772 u36 36),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7353,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5082,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),(R (R (R Z6402 u24 24) u85 85) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,(R (R (R Z7577 u24 24) u85 85) u88 88),Z2414,Z2414⟩,Z3195⟩,⟨⟨Z773,Z5191,Z773,Z773⟩,⟨(R u27 Z1570 27),Z6852,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2589,Z7743,Z2589,Z2589⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,Z5606,Z1009,Z1009⟩,⟨(R u102 (R u101 Z1937 101) 102),Z7062,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,Z2813⟩,⟨⟨(R u10 Z466 10),Z4922,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5797,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2226 44),(R (R Z7423 u24 24) u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z685,Z5108,Z685,Z685⟩,⟨Z1501,(R (R Z6475 u24 24) u88 88),Z1501,Z1501⟩,⟨Z2443,(R (R Z7640 u24 24) u88 88),Z2443,Z2443⟩,Z3239⟩,⟨⟨Z807,Z5366,Z807,Z807⟩,⟨(R Z1628 u24 24),Z6923,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2639,Z7782,Z2639,Z2639⟩,Z3378⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3756,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1043,Z5691,Z1043,Z1043⟩,⟨Z2011,(R (R Z7116 u24 24) u88 88),Z2011,Z2011⟩,Z2861⟩,⟨⟨(R u91 Z554 91),Z4988,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z5854,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z7462,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z717,Z5139,Z717,Z717⟩,⟨Z1517,Z6594,Z1517,Z1517⟩,⟨Z2477,(R (R Z7658 u24 24) u88 88),Z2477,Z2477⟩,Z3270⟩,⟨⟨Z830,Z5412,Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6959 u24 24) u85 85) u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2670 u36 36),Z7839,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z5437,Z883,Z883⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6968 u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2678⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3786,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1066,(R Z5716 u36 36),Z1066,Z1066⟩,⟨(R (R Z2035 u8 8) u38 38),Z7131,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2870⟩,⟨⟨Z565,(R Z5012 u36 36),Z565,Z565⟩,⟨(R u91 Z1382 91),Z5871,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,Z7475,Z2341,Z2341⟩,(R u44 Z3072 44)⟩,⟨⟨Z724,Z5147,Z724,Z724⟩,⟨Z1529,(R (R Z6719 u24 24) u88 88),Z1529,Z1529⟩,⟨(R Z2487 u108 108),(R (R Z7664 u24 24) u88 88),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3275⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3574,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z924,(R Z5470 u36 36),Z924,Z924⟩,⟨(R (R Z1814 u97 97) u103 103),Z6993,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u37 Z2708 37)⟩,⟨⟨(R u72 Z332 72),Z3859,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1141,(R Z5754 u36 36),Z1141,Z1141⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7332 u24 24) u88 88),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R Z2910 u88 88)⟩,⟨⟨Z618,Z5040,Z618,Z618⟩,⟨(R u27 Z1402 27),Z6070,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,Z7528,Z2382,Z2382⟩,Z3158⟩,⟨⟨Z755,Z5175,Z755,Z755⟩,⟨Z1546,(R (R Z6820 u24 24) u88 88),Z1546,Z1546⟩,⟨Z2574,Z7688,Z2574,Z2574⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z970 91),(R Z5542 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1870 u108 108),Z7015,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2790⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4657,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5778 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2196,Z7376,Z2196,Z2196⟩,(R u121 Z2945 121)⟩,⟨⟨Z674,Z5090,Z674,Z674⟩,⟨Z1470,(R (R Z6458 u24 24) u88 88),Z1470,Z1470⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7597 u85 85),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3202⟩,⟨⟨Z780,(R Z5273 u36 36),Z780,Z780⟩,⟨(R u91 Z1586 91),Z6891,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2600,Z7755,Z2600,Z2600⟩,Z3327⟩⟩,⟨⟨⟨Z141,Z3697,Z141,Z141⟩,⟨Z1019,(R Z5616 u36 36),Z1019,Z1019⟩,⟨(R u102 Z1957 102),Z7085,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2837⟩,⟨⟨(R u10 Z483 10),Z4955,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1344,Z5813,Z1344,Z1344⟩,⟨(R u44 Z2235 44),(R (R Z7429 u24 24) u88 88),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z690 10),Z5123,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1506,(R (R Z6486 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u44 Z2448 44),(R (R Z7646 u24 24) u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3251⟩,⟨⟨Z813,(R Z5379 u36 36),Z813,Z813⟩,⟨Z1635,Z6931,Z1635,Z1635⟩,⟨Z2647,Z7793,Z2647,Z2647⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3509,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R Z5444 u36 36),Z901,Z901⟩,⟨(R u102 Z1749 102),(R (R Z6973 u24 24) u88 88),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2683⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3811,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1101,Z5724,Z1101,Z1101⟩,⟨(R u102 (R u72 Z2050 72) 102),Z7140,(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,Z2886⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5018 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1387 91),(R (R Z5982 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z7489 u24 24) u85 85) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3096⟩,⟨⟨Z732,(R Z5153 u36 36),Z732,Z732⟩,⟨Z1534,Z6730,Z1534,Z1534⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7674 u24 24) u88 88),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,Z5474,Z929,Z929⟩,⟨Z1847,Z6998,Z1847,Z1847⟩,Z2753⟩,⟨⟨(R u72 Z381 72),Z3864,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1147 u88 88),(R Z5761 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7337 u24 24) u88 88),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2931 121)⟩,⟨⟨Z642,Z5065,Z642,Z642⟩,⟨(R u91 Z1422 91),Z6134,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,(R (R (R Z7569 u24 24) u85 85) u88 88),Z2389,Z2389⟩,Z3174⟩,⟨⟨Z760,Z5179,Z760,Z760⟩,⟨Z1550,(R (R Z6825 u24 24) u88 88),Z1550,Z1550⟩,⟨Z2581,Z7719,Z2581,Z2581⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3661,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),Z5555,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z7025,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u102 Z2795 102)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4910,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5783 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z7391,Z2214,Z2214⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z678 10),Z5095,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1489,(R (R Z6464 u24 24) u88 88),Z1489,Z1489⟩,⟨(R u44 Z2436 44),(R Z7629 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3207⟩,⟨⟨Z787,(R Z5317 u36 36),Z787,Z787⟩,⟨(R u91 Z1596 91),Z6898,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2621,Z7759,Z2621,Z2621⟩,Z3352⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3729,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1031,Z5636,Z1031,Z1031⟩,⟨(R u37 Z1962 37),(R (R Z7108 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z2853 u103 103) u117 117)⟩,⟨⟨(R u27 Z522 27),Z4959,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1354 u74 74),Z5847,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7433 u24 24) u88 88),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z2998⟩,⟨⟨Z701,(R Z5128 u36 36),Z701,Z701⟩,⟨Z1510,Z6538,Z1510,Z1510⟩,⟨(R u44 Z2452 44),(R (R Z7650 u24 24) u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3263⟩,⟨⟨(R u72 Z818 72),Z5398,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1648,Z6938,Z1648,Z1648⟩,⟨Z2652,Z7807,Z2652,Z2652⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,Z5457,Z910,Z910⟩,⟨Z1765,(R (R Z6978 u24 24) u88 88),Z1765,Z1765⟩,Z2692⟩,⟨⟨(R u72 Z287 72),Z3817,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1105,Z5736,Z1105,Z1105⟩,⟨(R u72 Z2055 72),Z7161,(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2891⟩,⟨⟨Z596,Z5022,Z596,Z596⟩,⟨(R u91 Z1391 91),Z6030,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),(R (R Z7504 u24 24) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨Z739,Z5158,Z739,Z739⟩,⟨Z1538,Z6778,Z1538,Z1538⟩,⟨Z2554,(R (R Z7678 u24 24) u88 88),Z2554,Z2554⟩,Z3284⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3619,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z933,Z5491,Z933,Z933⟩,⟨Z1856,Z7003,Z1856,Z1856⟩,Z2762⟩,⟨⟨(R u72 Z388 72),Z3875,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1163,(R Z5768 u36 36),Z1163,Z1163⟩,⟨(R Z2164 u108 108),(R (R Z7341 u24 24) u88 88),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z665 u69 69),(R Z5078 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),(R (R Z6302 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R (R (R Z7574 u24 24) u85 85) u88 88),Z2404,Z2404⟩,Z3186⟩,⟨⟨Z768,Z5187,Z768,Z768⟩,⟨(R u27 Z1554 27),Z6830,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2586,Z7737,Z2586,Z2586⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,Z5596,Z1003,Z1003⟩,⟨(R u102 (R u101 Z1934 101) 102),Z7033,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u102 Z2799 102)⟩,⟨⟨(R Z455 u74 74),Z4917,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5788 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),(R Z7413 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u10 Z682 10),Z5100,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1498 u85 85),(R (R Z6472 u24 24) u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2440 44),(R (R Z7637 u24 24) u88 88),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3211⟩,⟨⟨(R Z803 u8 8),Z5323,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,(R (R Z6920 u24 24) u88 88),Z1606,Z1606⟩,⟨Z2630,Z7771,Z2630,Z2630⟩,Z3373⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3746,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1038 u88 88),(R Z5670 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1972 37),(R (R Z7113 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2858 u103 103) u117 117)⟩,⟨⟨(R u91 Z546 91),(R Z4981 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1363 27),Z5851,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),Z7447,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z711,Z5135,Z711,Z711⟩,⟨Z1514,Z6580,Z1514,Z1514⟩,⟨Z2465,(R (R Z7655 u24 24) u88 88),Z2465,Z2465⟩,Z3267⟩,⟨⟨Z822,Z5405,Z822,Z822⟩,⟨(R Z1656 u88 88),(R (R Z6947 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2660,Z7816,Z2660,Z2660⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z918,Z5463,Z918,Z918⟩,⟨Z1799,Z6983,Z1799,Z1799⟩,Z2697⟩,⟨⟨(R Z323 u8 8),Z3830,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1115,Z5749,Z1115,Z1115⟩,⟨Z2086,Z7301,Z2086,Z2086⟩,Z2899⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5033,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1397 27),(R (R Z6056 u24 24) u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,(R (R Z7509 u24 24) u88 88),Z2371,Z2371⟩,(R u121 Z3132 121)⟩,⟨⟨Z751,Z5165,Z751,Z751⟩,⟨Z1542,Z6796,Z1542,Z1542⟩,⟨Z2563,(R (R Z7683 u24 24) u88 88),Z2563,Z2563⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z5503,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1866 u108 108),Z7011,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2776 u38 38)⟩,⟨⟨(R u72 Z397 72),Z3891,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1193,(R Z5773 u36 36),Z1193,Z1193⟩,⟨(R Z2168 u74 74),Z7362,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5083,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1430 91),(R (R Z6450 u24 24) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,(R Z7578 u85 85),Z2415,Z2415⟩,Z3197⟩,⟨⟨Z775,Z5192,Z775,Z775⟩,⟨(R u27 Z1572 27),Z6857,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2591,Z7744,Z2591,Z2591⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1011 u24 24),(R Z5608 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z7070 u24 24) u88 88),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,Z2827⟩,⟨⟨(R u10 Z475 10),Z4924,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1307,Z5798,Z1307,Z1307⟩,⟨(R u44 Z2227 44),(R (R Z7424 u24 24) u88 88),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z686,Z5115,Z686,Z686⟩,⟨Z1502,(R (R Z6476 u24 24) u88 88),Z1502,Z1502⟩,⟨Z2444,(R (R Z7641 u24 24) u88 88),Z2444,Z2444⟩,Z3240⟩,⟨⟨(R u72 Z808 72),(R Z5375 u36 36),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1629,Z6924,Z1629,Z1629⟩,⟨Z2642,Z7783,Z2642,Z2642⟩,Z3380⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3757,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1044,(R Z5710 u36 36),Z1044,Z1044⟩,⟨Z2019,(R (R Z7117 u24 24) u88 88),Z2019,Z2019⟩,Z2862⟩,⟨⟨(R u91 Z555 91),Z4991,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5857,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z7463,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z719 u74 74),Z5141,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1518,Z6606,Z1518,Z1518⟩,⟨(R Z2482 u108 108),(R (R Z7659 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3271⟩,⟨⟨(R u1 Z836 1),Z5431,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6961 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2673 u36 36),Z7846,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z5440,Z894,Z894⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6969 u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2680⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3791,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1067,Z5718,Z1067,Z1067⟩,⟨(R (R Z2036 u8 8) u36 36),Z7134,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2871⟩,⟨⟨(R u10 Z567 10),(R Z5013 u36 36),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1383 91),Z5872,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z7476,Z2342,Z2342⟩,Z3074⟩,⟨⟨Z726,(R Z5148 u36 36),Z726,Z726⟩,⟨Z1531,Z6721,Z1531,Z1531⟩,⟨(R u57 Z2490 57),(R (R Z7665 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,(R Z5471 u36 36),Z925,Z925⟩,⟨(R Z1815 u97 97),Z6995,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u37 Z2710 37)⟩,⟨⟨(R u72 Z334 72),Z3860,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5757 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2117,(R (R Z7333 u24 24) u88 88),Z2117,Z2117⟩,(R Z2911 u88 88)⟩,⟨⟨Z619,Z5058,Z619,Z619⟩,⟨(R u27 Z1403 27),Z6093,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2383,Z7540,Z2383,Z2383⟩,Z3166⟩,⟨⟨Z757,Z5176,Z757,Z757⟩,⟨Z1547,(R (R Z6821 u24 24) u88 88),Z1547,Z1547⟩,⟨Z2577,Z7693,Z2577,Z2577⟩,Z3302⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R u91 Z971 91),(R Z5547 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z7022,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u102 Z2791 102)⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4659,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5779 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2207,Z7383,Z2207,Z2207⟩,Z2946⟩,⟨⟨Z675,Z5091,Z675,Z675⟩,⟨Z1476,(R (R Z6461 u24 24) u88 88),Z1476,Z1476⟩,⟨(R Z2433 u103 103),(R Z7606 u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3204⟩,⟨⟨Z781,(R Z5276 u36 36),Z781,Z781⟩,⟨(R u91 Z1590 91),Z6892,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2604,Z7756,Z2604,Z2604⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3718,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1025,Z5618,Z1025,Z1025⟩,⟨(R u37 Z1959 37),(R (R (R Z7095 u24 24) u85 85) u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2839⟩,⟨⟨(R u10 Z484 10),(R Z4956 u36 36),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1346,Z5816,Z1346,Z1346⟩,⟨(R u44 Z2236 44),(R (R Z7430 u24 24) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z691,Z5124,Z691,Z691⟩,⟨Z1507,(R (R Z6490 u24 24) u88 88),Z1507,Z1507⟩,⟨Z2449,(R (R Z7647 u24 24) u88 88),Z2449,Z2449⟩,Z3257⟩,⟨⟨(R u72 Z814 72),(R Z5381 u36 36),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1642,(R (R Z6934 u24 24) u88 88),Z1642,Z1642⟩,⟨Z2648,Z7803,Z2648,Z2648⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3512,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z906,Z5448,Z906,Z906⟩,⟨(R u102 Z1751 102),(R (R Z6974 u24 24) u88 88),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2686⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3813,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1102,Z5725,Z1102,Z1102⟩,⟨(R u102 Z2051 102),Z7144,(R u102 Z2051 102),(R u102 Z2051 102)⟩,Z2887⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5019 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1388 91),Z5990,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),(R Z7491 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨Z733,(R Z5154 u36 36),Z733,Z733⟩,⟨Z1535,(R (R Z6736 u24 24) u88 88),Z1535,Z1535⟩,⟨Z2541,(R (R Z7675 u24 24) u88 88),Z2541,Z2541⟩,Z3281⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3615,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z930,Z5478,Z930,Z930⟩,⟨Z1848,Z6999,Z1848,Z1848⟩,Z2754⟩,⟨⟨(R u72 Z383 72),Z3866,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1148,(R Z5764 u36 36),Z1148,Z1148⟩,⟨(R u44 (R u10 Z2132 10) 44),(R (R Z7338 u24 24) u88 88),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z643,Z5066,Z643,Z643⟩,⟨(R u91 Z1423 91),Z6162,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,(R (R (R Z7570 u24 24) u85 85) u88 88),Z2392,Z2392⟩,Z3178⟩,⟨⟨Z761,Z5180,Z761,Z761⟩,⟨Z1551,(R (R Z6826 u24 24) u88 88),Z1551,Z1551⟩,⟨Z2582,Z7733,Z2582,Z2582⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z5587,Z985,Z985⟩,⟨(R (R u37 Z1888 37) u38 38),Z7026,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u102 Z2796 102)⟩,⟨⟨(R u65 Z443 65),(R Z4911 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5784 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z7394,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z679,Z5096,Z679,Z679⟩,⟨(R Z1494 u85 85),(R (R Z6469 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2437,(R (R Z7633 u24 24) u88 88),Z2437,Z2437⟩,Z3208⟩,⟨⟨Z789,Z5318,Z789,Z789⟩,⟨(R u91 Z1597 91),Z6899,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,Z7762,Z2623,Z2623⟩,Z3353⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3742,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1035,Z5656,Z1035,Z1035⟩,⟨(R u37 Z1969 37),(R (R Z7109 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2855 u103 103) u117 117)⟩,⟨⟨(R u27 Z531 27),Z4963,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1355,Z5848,Z1355,Z1355⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7434,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z705,Z5129,Z705,Z705⟩,⟨Z1511,Z6566,Z1511,Z1511⟩,⟨(R u44 Z2453 44),(R (R Z7651 u24 24) u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3264⟩,⟨⟨Z819,Z5399,Z819,Z819⟩,⟨Z1651,Z6940,Z1651,Z1651⟩,⟨Z2654,Z7808,Z2654,Z2654⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,Z5460,Z911,Z911⟩,⟨(R Z1787 u36 36),(R (R Z6979 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2694⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3818,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1112,Z5737,Z1112,Z1112⟩,⟨(R u72 Z2056 72),(R (R Z7295 u24 24) u88 88),(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2893⟩,⟨⟨Z608,Z5025,Z608,Z608⟩,⟨(R u91 Z1393 91),(R (R Z6053 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u102 Z2366 102),(R (R Z7506 u24 24) u88 88),(R u102 Z2366 102),(R u102 Z2366 102)⟩,(R Z3103 u108 108)⟩,⟨⟨Z747,Z5159,Z747,Z747⟩,⟨Z1539,(R (R Z6781 u24 24) u88 88),Z1539,Z1539⟩,⟨Z2557,(R (R Z7679 u24 24) u88 88),Z2557,Z2557⟩,Z3285⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3620,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z934,Z5492,Z934,Z934⟩,⟨Z1860,Z7005,Z1860,Z1860⟩,Z2764⟩,⟨⟨(R u72 Z390 72),Z3879,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1164,(R Z5770 u36 36),Z1164,Z1164⟩,⟨(R (R Z2165 u74 74) u108 108),Z7347,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5079,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),(R (R Z6354 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R (R (R Z7575 u24 24) u85 85) u88 88),Z2406,Z2406⟩,Z3188⟩,⟨⟨Z770,Z5188,Z770,Z770⟩,⟨(R u27 Z1558 27),Z6840,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2587,Z7740,Z2587,Z2587⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R Z5598 u36 36),Z1004,Z1004⟩,⟨(R u102 (R u101 Z1935 101) 102),Z7034,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R Z2801 u117 117)⟩,⟨⟨(R u10 Z460 10),Z4918,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5789,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,(R Z7417 u85 85),Z2222,Z2222⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z683 10),Z5101,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1499 u85 85),(R (R Z6473 u24 24) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2441 44),(R (R Z7638 u24 24) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3219⟩,⟨⟨(R u72 Z805 72),Z5324,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1622,Z6921,Z1622,Z1622⟩,⟨Z2632,Z7772,Z2632,Z2632⟩,Z3375⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3749,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1040 u88 88),(R Z5671 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1973 37),(R (R Z7114 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2859⟩,⟨⟨(R u91 Z548 91),Z4982,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1364 27),Z5852,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2281 37),Z7450,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z712,Z5136,Z712,Z712⟩,⟨Z1515,Z6584,Z1515,Z1515⟩,⟨Z2469,(R (R Z7656 u24 24) u88 88),Z2469,Z2469⟩,Z3268⟩,⟨⟨(R u72 Z823 72),Z5408,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1657 u88 88),Z6950,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2662,Z7833,Z2662,Z2662⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R Z5466 u36 36),Z920,Z920⟩,⟨Z1811,Z6986,Z1811,Z1811⟩,Z2699⟩,⟨⟨(R Z324 u8 8),Z3835,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1138,Z5750,Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z7303,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2902⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5037,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),Z6062,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,(R (R Z7510 u24 24) u88 88),Z2374,Z2374⟩,(R u121 Z3138 121)⟩,⟨⟨Z752,Z5171,Z752,Z752⟩,⟨Z1543,(R (R (R Z6806 u24 24) u85 85) u88 88),Z1543,Z1543⟩,⟨Z2568,(R (R Z7684 u24 24) u88 88),Z2568,Z2568⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z954 27),Z5506,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1867,Z7012,Z1867,Z1867⟩,(R Z2777 u38 38)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4353,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1194,(R Z5774 u36 36),Z1194,Z1194⟩,⟨(R (R Z2169 u74 74) u108 108),Z7371,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z671,Z5084,Z671,Z671⟩,⟨Z1446,(R (R Z6453 u24 24) u88 88),Z1446,Z1446⟩,⟨Z2427,(R Z7588 u85 85),Z2427,Z2427⟩,Z3198⟩,⟨⟨Z776,Z5201,Z776,Z776⟩,⟨(R u91 Z1580 91),Z6880,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2592,Z7746,Z2592,Z2592⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1013,(R Z5610 u36 36),Z1013,Z1013⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7072,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,Z2829⟩,⟨⟨(R u10 Z478 10),Z4937,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u10 Z1321 10),Z5799,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2229 44),(R (R Z7425 u24 24) u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z687,Z5116,Z687,Z687⟩,⟨Z1503,(R (R Z6478 u24 24) u88 88),Z1503,Z1503⟩,⟨Z2445,(R (R Z7642 u24 24) u88 88),Z2445,Z2445⟩,Z3245⟩,⟨⟨Z809,(R Z5376 u36 36),Z809,Z809⟩,⟨(R Z1630 u24 24),Z6926,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2644,Z7786,Z2644,Z2644⟩,Z3382⟩⟩,⟨⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1055,(R Z5713 u36 36),Z1055,Z1055⟩,⟨(R (R Z2032 u36 36) u38 38),Z7118,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2864⟩,⟨⟨(R u91 Z557 91),Z4995,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5863,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z7464,Z2329,Z2329⟩,Z3052⟩,⟨⟨Z721,Z5144,Z721,Z721⟩,⟨Z1519,Z6618,Z1519,Z1519⟩,⟨(R Z2483 u108 108),(R (R Z7661 u24 24) u88 88),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3272⟩,⟨⟨(R u65 Z859 65),Z5432,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6963 u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2674,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z5441,Z896,Z896⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6971 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2681⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1095,Z5721,Z1095,Z1095⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7135,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2873⟩,⟨⟨(R u10 Z576 10),(R Z5014 u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),(R (R Z5907 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z7478,Z2345,Z2345⟩,Z3089⟩,⟨⟨Z728,(R Z5150 u36 36),Z728,Z728⟩,⟨Z1532,Z6725,Z1532,Z1532⟩,⟨(R u121 Z2516 121),(R (R Z7666 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3596,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z926,(R Z5472 u36 36),Z926,Z926⟩,⟨(R (R Z1817 u97 97) u103 103),Z6996,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u37 Z2716 37)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3861,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5759 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2122,(R (R Z7334 u24 24) u88 88),Z2122,Z2122⟩,(R u57 Z2929 57)⟩,⟨⟨Z628,Z5062,Z628,Z628⟩,⟨(R u27 Z1404 27),Z6095,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2386,(R (R (R Z7567 u24 24) u85 85) u88 88),Z2386,Z2386⟩,Z3172⟩,⟨⟨Z758,Z5177,Z758,Z758⟩,⟨Z1548,(R (R Z6823 u24 24) u88 88),Z1548,Z1548⟩,⟨Z2578,Z7699,Z2578,Z2578⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z977 91),(R Z5550 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z7023,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u102 Z2793 102)⟩,⟨⟨Z406,Z4904,Z406,Z406⟩,⟨(R Z1199 u88 88),(R Z5780 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z7384,Z2209,Z2209⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z676 10),(R Z5092 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1477,(R (R Z6462 u24 24) u88 88),Z1477,Z1477⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7618 u85 85),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3205⟩,⟨⟨Z783,Z5294,Z783,Z783⟩,⟨(R u91 Z1591 91),Z6895,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2615,Z7757,Z2615,Z2615⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3726,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1029,Z5633,Z1029,Z1029⟩,⟨(R u37 Z1960 37),(R Z7097 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2841⟩,⟨⟨(R u10 Z485 10),Z4957,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1348,Z5820,Z1348,Z1348⟩,⟨(R u44 Z2239 44),(R (R Z7431 u24 24) u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z699,Z5125,Z699,Z699⟩,⟨Z1508,Z6534,Z1508,Z1508⟩,⟨Z2450,(R (R Z7648 u24 24) u88 88),Z2450,Z2450⟩,Z3259⟩,⟨⟨Z816,Z5383,Z816,Z816⟩,⟨Z1644,Z6935,Z1644,Z1644⟩,⟨Z2649,Z7804,Z2649,Z2649⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3515,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z907,Z5452,Z907,Z907⟩,⟨Z1752,(R (R Z6976 u24 24) u88 88),Z1752,Z1752⟩,Z2688⟩,⟨⟨(R Z272 u38 38),Z3814,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1103,Z5734,Z1103,Z1103⟩,⟨(R u102 (R u72 Z2052 72) 102),Z7158,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,Z2888⟩,⟨⟨Z582,(R Z5020 u36 36),Z582,Z582⟩,⟨(R u91 Z1389 91),Z5998,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),(R (R Z7502 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3100⟩,⟨⟨Z735,(R Z5155 u36 36),Z735,Z735⟩,⟨Z1536,Z6745,Z1536,Z1536⟩,⟨Z2548,(R (R Z7676 u24 24) u88 88),Z2548,Z2548⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,Z5485,Z931,Z931⟩,⟨Z1851,Z7000,Z1851,Z1851⟩,Z2755⟩,⟨⟨(R u72 Z384 72),Z3868,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1160,(R Z5765 u36 36),Z1160,Z1160⟩,⟨Z2134,(R (R Z7339 u24 24) u88 88),Z2134,Z2134⟩,(R u121 Z2933 121)⟩,⟨⟨Z647,Z5070,Z647,Z647⟩,⟨(R u91 Z1424 91),(R (R Z6246 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R (R Z7572 u24 24) u85 85) u88 88),Z2401,Z2401⟩,Z3180⟩,⟨⟨Z764,Z5183,Z764,Z764⟩,⟨Z1552,(R (R Z6827 u24 24) u88 88),Z1552,Z1552⟩,⟨Z2583,Z7735,Z2583,Z2583⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R Z5588 u36 36),Z989,Z989⟩,⟨(R u102 (R u101 Z1932 101) 102),Z7027,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,Z2797⟩,⟨⟨(R u65 Z447 65),Z4912,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5785 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),(R (R Z7399 u24 24) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z680,Z5098,Z680,Z680⟩,⟨(R Z1495 u85 85),(R (R Z6470 u24 24) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,(R (R Z7634 u24 24) u88 88),Z2438,Z2438⟩,Z3209⟩,⟨⟨Z793,Z5320,Z793,Z793⟩,⟨(R u91 Z1598 91),Z6900,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,Z7765,Z2626,Z2626⟩,Z3359⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3743,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1036 u88 88),Z5661,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1970 37),(R (R Z7110 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2856 u103 103) u117 117)⟩,⟨⟨(R u91 Z541 91),Z4972,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1356 u74 74),Z5849,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2246 44),Z7438,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z706,Z5131,Z706,Z706⟩,⟨Z1512,Z6570,Z1512,Z1512⟩,⟨Z2455,(R (R Z7652 u24 24) u88 88),Z2455,Z2455⟩,Z3265⟩,⟨⟨(R u72 Z820 72),Z5403,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1653 u88 88),Z6942,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2656,Z7811,Z2656,Z2656⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z913,Z5461,Z913,Z913⟩,⟨(R Z1788 u36 36),(R (R Z6980 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2695⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1113,Z5747,Z1113,Z1113⟩,⟨(R u72 Z2057 72),Z7296,(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z2896⟩,⟨⟨(R Z612 u74 74),Z5026,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1394,(R (R Z6054 u24 24) u88 88),Z1394,Z1394⟩,⟨Z2367,(R (R Z7507 u24 24) u88 88),Z2367,Z2367⟩,(R u57 Z3106 57)⟩,⟨⟨Z748,Z5162,Z748,Z748⟩,⟨Z1540,Z6785,Z1540,Z1540⟩,⟨Z2559,(R (R Z7680 u24 24) u88 88),Z2559,Z2559⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z5493,Z935,Z935⟩,⟨Z1863,Z7008,Z1863,Z1863⟩,Z2766⟩,⟨⟨(R u72 Z392 72),Z3881,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1167,(R Z5771 u36 36),Z1167,Z1167⟩,⟨(R (R Z2166 u74 74) u108 108),Z7349,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5081,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),(R (R (R Z6401 u24 24) u85 85) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R (R (R Z7576 u24 24) u85 85) u88 88),Z2407,Z2407⟩,Z3193⟩,⟨⟨Z771,Z5190,Z771,Z771⟩,⟨(R u27 Z1559 27),Z6845,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2588,Z7742,Z2588,Z2588⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z5601,Z1005,Z1005⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7058,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,Z2806⟩,⟨⟨(R u10 Z463 10),Z4919,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5793,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2224 44),(R Z7419 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 Z684 10),Z5106,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1500,(R (R Z6474 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u44 Z2442 44),(R (R Z7639 u24 24) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3234⟩,⟨⟨Z806,Z5345,Z806,Z806⟩,⟨(R Z1627 u24 24),Z6922,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2636,Z7775,Z2636,Z2636⟩,Z3376⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3750,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1041 u88 88),Z5673,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1974 37),(R (R Z7115 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2860⟩,⟨⟨(R u91 Z550 91),Z4983,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1371 27),Z5853,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2284 37),Z7453,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z713,(R Z5138 u36 36),Z713,Z713⟩,⟨Z1516,Z6588,Z1516,Z1516⟩,⟨Z2471,(R (R Z7657 u24 24) u88 88),Z2471,Z2471⟩,Z3269⟩,⟨⟨Z826,Z5409,Z826,Z826⟩,⟨(R Z1658 u88 88),Z6951,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2665,Z7836,Z2665,Z2665⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z5467 u36 36),Z921,Z921⟩,⟨(R (R Z1812 u97 97) u103 103),Z6988,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u37 Z2703 37)⟩,⟨⟨Z326,Z3841,Z326,Z326⟩,⟨Z1139,Z5751,Z1139,Z1139⟩,⟨(R u121 Z2100 121),(R (R Z7308 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2908 u88 88)⟩,⟨⟨(R Z616 u108 108),Z5038,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1399 27),Z6066,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u102 Z2375 102),Z7512,(R u102 Z2375 102),(R u102 Z2375 102)⟩,(R u121 Z3144 121)⟩,⟨⟨Z753,Z5172,Z753,Z753⟩,⟨Z1544,(R (R Z6818 u24 24) u88 88),Z1544,Z1544⟩,⟨Z2570,(R (R Z7685 u24 24) u88 88),Z2570,Z2570⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),Z5507,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1868 u108 108),Z7013,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2778 u38 38)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4355,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5775 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2170,Z7373,Z2170,Z2170⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z672 10),Z5085,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1447,(R (R Z6454 u24 24) u88 88),Z1447,Z1447⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7589 u85 85),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3199⟩,⟨⟨Z777,(R Z5212 u36 36),Z777,Z777⟩,⟨(R u91 Z1584 91),Z6887,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z7747,Z2594,Z2594⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1015 u24 24),(R Z5613 u36 36),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7076,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,Z2830⟩,⟨⟨(R u10 Z481 10),(R Z4942 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u10 Z1324 10),Z5800,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2230 44),(R (R Z7426 u24 24) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z688 10),(R Z5117 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1504,(R (R Z6482 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u44 Z2446 44),(R (R Z7643 u24 24) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3246⟩,⟨⟨(R u72 Z811 72),(R Z5377 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1631 u24 24),Z6927,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z7787,Z2645,Z2645⟩,Z3384⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3776,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1063,(R Z5714 u36 36),Z1063,Z1063⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7119,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2865⟩,⟨⟨(R u91 Z558 91),Z5005,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z5869,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2332,Z7467,Z2332,Z2332⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z722 u74 74),Z5145,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1520,Z6717,Z1520,Z1520⟩,⟨Z2485,(R (R Z7662 u24 24) u88 88),Z2485,Z2485⟩,Z3273⟩,⟨⟨(R u65 Z866 65),(R Z5433 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6965 u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2675,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31814 ok31814)

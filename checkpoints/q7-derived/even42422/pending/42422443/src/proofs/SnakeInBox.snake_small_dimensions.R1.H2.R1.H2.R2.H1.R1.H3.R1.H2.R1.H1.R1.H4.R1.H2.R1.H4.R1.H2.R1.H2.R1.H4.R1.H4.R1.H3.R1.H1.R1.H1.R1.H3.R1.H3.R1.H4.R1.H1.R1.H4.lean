import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s40272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 7084387479601361141788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592315) (lf 1112496869630050318) (lf 4362592315) (lf 4362592315)) (node (lf 136904835915977) (lf 8781370831999322030092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 122891) (lf 3293515) (lf 122891) (lf 122891)) (node (lf 59926672416781) (lf 9150620980841263448104) (lf 59926672416781) (lf 59926672416781)) (node (lf 126458200129670) (lf 846775147242684452) (lf 126458200129670) (lf 126458200129670)) (node (lf 110621361578709332567638062) (lf 9445471634152094990350) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3825410057) (lf 139648178307096) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607919) (lf 954873085050912832) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 1153029268759904324) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 8781650062872800903194) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365609119) (lf 16107765872) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622837) (lf 806232303356608520) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 9445453616455050592264) (lf 15772459235) (lf 15772459235)) (node (lf 141304358887647) (lf 8781695104366632828964) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1026930676807270430) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325167) (lf 720660610760835098) (lf 17114325167) (lf 17114325167)) (node (lf 7449960547) (lf 9445525676248111906828) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105864873598986) (lf 3228009) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318390243469) (lf 900825490133614636) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 1153019921904435236) (lf 876635) (lf 876635)) (node (lf 70926084202605) (lf 8707745986390446866446) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 102815008792731) (lf 117658348077086) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482931) (lf 1117015866312949856) (lf 1482931) (lf 1482931)) (node (lf 16980336797) (lf 1153049059969204328) (lf 16980336797) (lf 16980336797)) (node (lf 2089207) (lf 8191147090228696973344) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 136355548954736) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325083) (lf 1112496869227397128) (lf 12819325083) (lf 12819325083)) (node (lf 130307497681093) (lf 7231970428395444469768) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023743041) (lf 8560289146082511536176) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1351813) (lf 3359023) (lf 1351813) (lf 1351813)) (node (lf 101716168319113) (lf 900818892795314216) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728441) (lf 806234503990509600) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930605) (lf 8707908114877520871436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147990675) (lf 3473779) (lf 12147990675) (lf 12147990675)) (node (lf 12819243183) (lf 8412724198492798189612) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1112518862144634928) (lf 14295916691) (lf 14295916691)) (node (lf 17248952559) (lf 7231844337501482516506) (lf 17248952559) (lf 17248952559))) (node (node (lf 103914654638235) (lf 136350717116456) (lf 103914654638235) (lf 103914654638235)) (node (lf 16443154597) (lf 9150612004428334268512) (lf 16443154597) (lf 16443154597)) (node (lf 105785658228184424664121374) (lf 8707493781512778776584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833403) (lf 8560289137286418513952) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008894837821505688) (lf 9371702677753190219800) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221912093) (lf 1153057303420731400) (lf 35738221912093) (lf 35738221912093)) (node (lf 9003056068993060733092) (lf 8781695088973470040072) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304359002353) (lf 8707863105269526151228) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1368199) (lf 3277117) (lf 1368199) (lf 1368199)) (node (lf 15772000419) (lf 1144024267790204968) (lf 15772000419) (lf 15772000419)) (node (lf 1459221260487139394) (lf 1044923081459916832) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1135039063399416036) (lf 6051252710184853962766) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2080579607) (lf 1117018059967332419) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688749) (lf 7084387492795500675124) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967038163) (lf 1112518862949941308) (lf 14967038163) (lf 14967038163)) (node (lf 2056437) (lf 8707655920994969059354) (lf 2056437) (lf 2056437))) (node (node (lf 1548445) (lf 139649654702126) (lf 1548445) (lf 1548445)) (node (lf 1368215) (lf 9372081028500401651824) (lf 1368215) (lf 1368215)) (node (lf 6510338081) (lf 6493947543058389352456) (lf 6510338081) (lf 6510338081)) (node (lf 16980599021) (lf 9445525689442251440164) (lf 16980599021) (lf 16980599021))) (node (node (lf 55528894308389) (lf 9372062965723380514840) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021037) (lf 1062947927746248716) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642343) (lf 5903651734897633214476) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482761497348356702400) (lf 8781713136357328388164) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 90119) (lf 3326221) (lf 90119) (lf 90119)) (node (lf 3154452519) (lf 1080973872201596956) (lf 3154452519) (lf 3154452519)) (node (lf 4228341807) (lf 1062927584633184270) (lf 4228341807) (lf 4228341807)) (node (lf 136904835899593) (lf 7231862344203410636812) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1206988890263601156) (lf 3277145) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 9372062974519473537064) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490495625) (lf 882795694904606756) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090799) (lf 8560081961807954444302) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12416458905) (lf 105563585773596) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607913) (lf 1144024269400817728) (lf 132504104607913) (lf 132504104607913)) (node (lf 2056411) (lf 1071978764487606323) (lf 2056411) (lf 2056411)) (node (lf 16712114389) (lf 9445795899922336022554) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 125359358771296) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416524441) (lf 806234502379896840) (lf 12416524441) (lf 12416524441)) (node (lf 15772442787) (lf 8191093033839028895752) (lf 15772442787) (lf 15772442787)) (node (lf 9445881521099733975230) (lf 9445804912619148918820) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3244321) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826477860678582308) (lf 8855446048566051340318) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 70922862567473) (lf 738675009270349850) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603))) (node (node (lf 11678236815) (lf 3244397) (lf 11678236815) (lf 11678236815)) (node (lf 130304007577741) (lf 9371810775139363586092) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1112492473865175088) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202545) (lf 8707863079980758712334) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 981871590655615122) (lf 139648580960286) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 1117018065336205412) (lf 1482805) (lf 1482805)) (node (lf 16980287645) (lf 1112519965682810988) (lf 16980287645) (lf 16980287645)) (node (lf 8658034793) (lf 9445525687243228184608) (lf 8658034793) (lf 8658034793))) (node (node (lf 10625612834976808796184) (lf 139654620758136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026805) (lf 1112511162878771208) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132933) (lf 8781496930589865377800) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590849) (lf 8707908134668730171440) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1006706695) (lf 3260721) (lf 1006706695) (lf 1006706695)) (node (lf 128105521225897) (lf 8265006128515753967656) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115288670369) (lf 806241101060374560) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788193594314407980) (lf 9445795892225754628108) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14295474329) (lf 3187075) (lf 14295474329) (lf 14295474329)) (node (lf 105015240155279) (lf 8486529189186280128556) (lf 105015240155279) (lf 105015240155279)) (node (lf 981902380739747986) (lf 1153018270220443696) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507057856689) (lf 9445453626350655242266) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286299) (lf 105564659515436) (lf 1286299) (lf 1286299)) (node (lf 93696104730989123072213014) (lf 9372026976508780085344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195679) (lf 5903597689503081414664) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980598971) (lf 8707908125872637149216) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 7084387477402337886232) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 1112473779751305228) (lf 68723570810925) (lf 68723570810925)) (node (lf 13208400238713586335782) (lf 9445804897225986129928) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 141304358904033) (lf 8781695117560772362300) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15772115107) (lf 8265105207707556298792) (lf 15772115107) (lf 15772115107)) (node (lf 125908377215173) (lf 1062937480237834272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1135039063399366828) (lf 8191075022739054264334) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10268893319) (lf 94568200896536) (lf 10268893319) (lf 10268893319)) (node (lf 62125695672361) (lf 8265006135112823734324) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120885333) (lf 1153024870713393212) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 8191201130125690634266) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 105565599039546) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543157) (lf 135800423866400) (lf 4362543157) (lf 4362543157)) (node (lf 17248821471) (lf 8559982879317617229832) (lf 17248821471) (lf 17248821471)) (node (lf 17249050861) (lf 8707709969688055742500) (lf 17249050861) (lf 17249050861))) (node (node (lf 88255274378863047984037892) (lf 9371657643955939688476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472885) (lf 1153019920293822476) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129454227497) (lf 8191048000041778364428) (lf 62129454227497) (lf 62129454227497)) (node (lf 3252619) (lf 8781695136252470034526) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3260687) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 9371954881531346681884) (lf 11342766215) (lf 11342766215)) (node (lf 12953575611) (lf 1071934784022142990) (lf 12953575611) (lf 12953575611)) (node (lf 9150666052579048063176) (lf 8781388846397831544844) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10470137988) (lf 3293535) (lf 10470137988) (lf 10470137988)) (node (lf 15906250925) (lf 7084360466799689891884) (lf 15906250925) (lf 15906250925)) (node (lf 15638012101) (lf 1044933530847346724) (lf 15638012101) (lf 15638012101)) (node (lf 140203773485231) (lf 7231970431693979353102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17044376608787) (lf 123155772080156) (lf 17044376608787) (lf 17044376608787)) (node (lf 1080969475564880044) (lf 9371954901322555981888) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967070875) (lf 1062977062656868403) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 7231862355198526914592) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 139653010145376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1531963) (lf 806241099449761800) (lf 1531963) (lf 1531963)) (node (lf 59930430971941) (lf 9445471630853560107016) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841401) (lf 8707709976285125509168) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 9150666011339979096094) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241696) (lf 846761396367941658) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958123) (lf 8560172032700990390284) (lf 1958123) (lf 1958123))) (node (node (lf 1237139) (lf 3162479) (lf 1237139) (lf 1237139)) (node (lf 130304812884109) (lf 1035937877001551916) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107962568) (lf 999897535378866224) (lf 16107962568) (lf 16107962568)) (node (lf 70926084153393) (lf 8781695092272004923406) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (node (lf 11363716797751741530148) (lf 1117024662405972080) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 138553096568988) (lf 5682227753418909384712) (lf 138553096568988) (lf 138553096568988)) (node (lf 9445854497302812360888) (lf 8707709967489032486944) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756967207516209176) (lf 6862945483724127797272) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064504365) (lf 1112516660436992008) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 8707745983091911983112) (lf 128108474179749) (lf 128108474179749)) (node (lf 70926621089889) (lf 9445795912016963928112) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 9298023796645367906344) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7121298999747529801888) (lf 846764698862321696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091627) (lf 6493947546356924235790) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295474309) (lf 3416479) (lf 14295474309) (lf 14295474309)) (node (lf 12819226767) (lf 9150620983040286703660) (lf 12819226767) (lf 12819226767)) (node (lf 14295916741) (lf 999902477677985843) (lf 14295916741) (lf 14295916741)) (node (lf 17248952553) (lf 8191093043734633545754) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805813389) (lf 123156845821996) (lf 10805813389) (lf 10805813389)) (node (lf 1515671) (lf 9150621013826612281444) (lf 1515671) (lf 1515671)) (node (lf 140202699612319) (lf 7231763262812585050120) (lf 140202699612319) (lf 140202699612319)) (node (lf 16846250171) (lf 9445795903220870905888) (lf 16846250171) (lf 16846250171))) (node (node (lf 15235063971) (lf 7896161310237346398232) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899919687708) (lf 806241099718197260) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15638257831) (lf 6493893502061884063756) (lf 15638257831) (lf 15638257831)) (node (lf 141304224751809) (lf 9445804925813288452156) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344107682) (lf 9150593959243499175976) (lf 128655344107682) (lf 128655344107682)) (node (lf 1026937276696404100) (lf 1071944679626792992) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826572574767) (lf 9445453619753585475598) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 105563317338136) (lf 10671546503) (lf 10671546503)) (node (lf 91882494649641645491191848) (lf 1080973873812209716) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120885273) (lf 1044942877702815812) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 9445579727140221845530) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 125357211287616) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543145) (lf 806221308240166920) (lf 4362543145) (lf 4362543145)) (node (lf 2105569) (lf 6051252706886319079432) (lf 2105569) (lf 2105569)) (node (lf 139104664527037) (lf 8560172045895129923620) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499043) (lf 6641602571436743295004) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 792711603165724686) (lf 139100905971885) (lf 139100905971885)) (node (lf 13282160193960349040680) (lf 9445426597056309575692) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3383707) (lf 9445804944504986124382) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 8264898036627138740254) (lf 11745419399) (lf 11745419399)) (node (lf 12819325103) (lf 1153019920428040206) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579047833768) (lf 8191147079233580695564) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171471) (lf 3457381) (lf 1171471) (lf 1171471)) (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (node (lf 647235) (lf 1062947929356861476) (lf 647235) (lf 647235)) (node (lf 1144046262788374702) (lf 8781496933888400261134) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85232590831888008332066826) (lf 139648446742556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434227) (lf 9372026958916594040896) (lf 434227) (lf 434227)) (node (lf 16980386011) (lf 1071984262045827123) (lf 16980386011) (lf 16980386011)) (node (lf 991351) (lf 8781388857392947822624) (lf 991351) (lf 991351))) (node (node (lf 8191210140077751713934) (lf 139653278580836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528627387) (lf 1112492471180820488) (lf 138001528627387) (lf 138001528627387)) (node (lf 107598678076773038304280612) (lf 8560081958509419560968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808625) (lf 8560172052492199690288) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 8412490009113151242280) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744817) (lf 1062947928685772826) (lf 141300197744817) (lf 141300197744817)) (node (lf 68726792478821) (lf 8560289126291302236172) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (node (lf 61026049777679) (lf 1144024268058640428) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107962568) (lf 1044933531652653104) (lf 16107962568) (lf 16107962568)) (node (lf 16175194349) (lf 9445804900524521013262) (lf 16175194349) (lf 16175194349))) (node (node (lf 33537319477261) (lf 123156577386536) (lf 33537319477261) (lf 33537319477261)) (node (lf 134702591025317) (lf 8265105231896812109908) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364451359) (lf 6936606350433440595976) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523849851) (lf 8560172043696106668064) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954585) (lf 8264898033328603856920) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860077) (lf 1071955126732570632) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705543946405) (lf 8707863076682223829000) (lf 134705543946405) (lf 134705543946405)) (node (lf 116061638510497148122693696) (lf 8707746011679214305340) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 1035937876733116456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933327044768) (lf 882793495881351200) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091621) (lf 8559982882616152113166) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087519273106) (lf 3539327) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 131404458745999) (lf 1026930677881012270) (lf 131404458745999) (lf 131404458745999)) (node (lf 1745093) (lf 1044938479656304700) (lf 1745093) (lf 1745093)) (node (lf 958515) (lf 6936768489915630878746) (lf 958515) (lf 958515))) (node (node (lf 10805813389) (lf 139649520484396) (lf 10805813389) (lf 10805813389)) (node (lf 1466519) (lf 9372081021903331885156) (lf 1466519) (lf 1466519)) (node (lf 1144037465621479582) (lf 8781289765007005958152) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 14020102025499227619436) (lf 8191147092427720228900) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 24741763391523) (lf 9150548914451132366872) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557187741) (lf 1112496869495832588) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 8559928838321111941132) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 9445732872617296904260) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 7379454317793297612932) (lf 3342661) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 8855464068462118993960) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503908999) (lf 1153019921635999776) (lf 15503908999) (lf 15503908999)) (node (lf 69826438291503) (lf 8191093037137563779086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333661736) (lf 8855301948771138011194) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967193) (lf 1112518863486812228) (lf 8120967193) (lf 8120967193)) (node (lf 1728691) (lf 8781532969282489057306) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326811) (lf 138551351017536) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639529) (lf 693629112828510216) (lf 8120639529) (lf 8120639529)) (node (lf 6913040483) (lf 8191075019440519381000) (lf 6913040483) (lf 6913040483)) (node (lf 2089087) (lf 8707863092075386617892) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 8412490002516081475612) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808194401697948) (lf 1112492471583473678) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608659625) (lf 7231844329804901122060) (lf 128108608659625) (lf 128108608659625)) (lf 3260681))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 8855274910680699322396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 1112511163281424398) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803301) (lf 9445453618654073847820) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 221195) (lf 3342667) (lf 221195) (lf 221195)) (node (lf 33538124849165) (lf 9150666016837537234984) (lf 33538124849165) (lf 33538124849165)) (node (lf 15436791942) (lf 1112492473059868708) (lf 15436791942) (lf 15436791942)) (node (lf 110621361578709332299202606) (lf 6936768483318561112078) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805780631) (lf 86871887822876) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766697) (lf 1008916280579457088) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087579) (lf 1044957171353976926) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 8707908122574102265882) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 16644636792) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526441) (lf 720650715156185096) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 6493992579054663139336) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887615) (lf 9445777891021384646692) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 89070240841860) (lf 3490077) (lf 89070240841860) (lf 89070240841860)) (node (lf 57727649128485) (lf 1080973872335814686) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325151) (lf 1112477079225761818) (lf 17114325151) (lf 17114325151)) (node (lf 8255299691) (lf 7231970430594467725324) (lf 8255299691) (lf 8255299691))) (node (node (lf 81605370723245044522893318) (lf 3309929) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577765) (lf 8855301941074556616748) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328519692063621130) (lf 846773490995847216) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 62129856946225) (lf 8781532962685419290638) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008776339) (lf 123155906297886) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532083) (lf 1144037464077221984) (lf 1532083) (lf 1532083)) (node (lf 16980386005) (lf 1153049056546578536) (lf 16980386005) (lf 16980386005)) (node (lf 2023655) (lf 8560081971703559094304) (lf 2023655) (lf 2023655))) (node (node (lf 35736342732825) (lf 138554572243056) (lf 35736342732825) (lf 35736342732825)) (node (lf 16845856923) (lf 999873890375589896) (lf 16845856923) (lf 16845856923)) (node (lf 130307497681061) (lf 8191201120230085984264) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023611969) (lf 8707863098672456384560) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 8412526037910170271784) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557105825) (lf 738678307805233184) (lf 106115557105825) (lf 106115557105825)) (node (lf 68726792429613) (lf 8781695091172493295628) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295474323) (lf 3252619) (lf 14295474323) (lf 14295474323)) (node (lf 11879702671) (lf 8486511174787770613804) (lf 11879702671) (lf 11879702671)) (node (lf 14698602707) (lf 1071953475719815216) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 8560009910810986151962) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805813403) (lf 138549740404776) (lf 10805813403) (lf 10805813403)) (node (lf 9002857885867424759972) (lf 9371972933313251541088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424395685918) (lf 8781280757807751200776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114833147) (lf 8707863089876363362336) (lf 17114833147) (lf 17114833147))) (node (node (lf 8265006124671624773784) (lf 7822194189957278826520) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723839311917) (lf 806222408020246540) (lf 68723839311917) (lf 68723839311917)) (node (lf 9003074083391570215076) (lf 9445777875628221857800) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002337) (lf 8781650081564498575420) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122313) (lf 3309885) (lf 1122313) (lf 1122313)) (node (lf 15772115117) (lf 7896161319033439420456) (lf 15772115117) (lf 15772115117)) (node (lf 1459212463387459588) (lf 1044933530578911264) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1080994218402152620) (lf 6493974567954688507918) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2080563219) (lf 85772107743256) (lf 2080563219) (lf 2080563219)) (node (lf 35737416622121) (lf 8264979113515059462196) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038103) (lf 1071960072789655603) (lf 14967038103) (lf 14967038103)) (node (lf 2007267) (lf 8781442897289941483546) (lf 2007267) (lf 2007267))) (node (node (lf 12684861581) (lf 102266661453876) (lf 12684861581) (lf 12684861581)) (node (lf 2023591) (lf 135798813253640) (lf 2023591) (lf 2023591)) (node (lf 70925010329633) (lf 6936669400828223897608) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180221) (lf 7231970443788607258660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894341157) (lf 6641539521041959993372) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021021) (lf 1071933684510515212) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243881) (lf 6051225687487578062860) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162371) (lf 9445795923012080205892) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 8265105201110486532124) (lf 6912548903) (lf 6912548903)) (node (lf 8523341883) (lf 1062947927880466446) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803273) (lf 8191093036038052151308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1206988891270258698) (lf 3162463) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686309) (lf 9372080988917983051816) (lf 11879686309) (lf 11879686309)) (node (lf 1908937) (lf 1112496871106445348) (lf 1908937) (lf 1908937)) (node (lf 132507192058031) (lf 8707655914397899292686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416393353) (lf 13423050780) (lf 12416393353) (lf 12416393353)) (node (lf 864788446912544936) (lf 8855446067257749012544) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794203) (lf 1071978769118249054) (lf 1794203) (lf 1794203)) (node (lf 16712114357) (lf 9445804907121590779930) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 126458870415456) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622825) (lf 738665113665699848) (lf 16711622825) (lf 16711622825)) (node (lf 1053968771944571042) (lf 8560027915313891016712) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9445881518900173848766) (lf 7231970450385677025328) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630585349) (lf 3277089) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826474012186542088) (lf 9150593953745941037086) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 70922862567457) (lf 792718200235491354) (lf 70922862567457) (lf 70922862567457)) (node (lf 1941739) (lf 8781496932788888633356) (lf 1941739) (lf 1941739))) (node (node (lf 95668115988614) (lf 3260781) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915460010125) (lf 954873083708735532) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 882803945067020336) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186217) (lf 8781650056275731136526) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 981886983952629915) (lf 94569274638376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 1144039663100477540) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 138553499271380) (lf 1153051258992459884) (lf 138553499271380) (lf 138553499271380)) (node (lf 113643749955258445950943288) (lf 7231970441589584003104) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10625756950164884652056) (lf 139654889193596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026797) (lf 1044909887320383496) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307766132901) (lf 9445579717244617195528) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889525345) (lf 8781695110963702595632) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289417) (lf 8412580081105698816040) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 1112485875721568288) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788191944845590572) (lf 9445804899425009385484) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12147957893) (lf 3219847) (lf 12147957893) (lf 12147957893)) (node (lf 131403519221903) (lf 8855464070661142249516) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1153019922709741616) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 6493992588950267789338) (lf 17248952557) (lf 17248952557))) (node (node (lf 103914386186381) (lf 13423181868) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515699) (lf 9298276029010826690656) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 6051171642093026263048) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816747) (lf 8781695102167609573408) (lf 17114816747) (lf 17114816747))) (node (node (lf 10699552943005363372067) (lf 8264979098121896673304) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 68723570810909) (lf 806232303625043980) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777123) (lf 5682236762817187397644) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904001) (lf 9445777904215524180028) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1188972293469052934) (lf 3522881) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 102266259734690) (lf 9150548923247225389096) (lf 102266259734690) (lf 102266259734690)) (node (lf 125358554284229) (lf 1062947929088426016) (lf 125358554284229) (lf 125358554284229)) (node (lf 1957999) (lf 8560009904213916385294) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 95667712540696) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446957) (lf 8855301945472603127860) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167513) (lf 1153057306910392380) (lf 5839167513) (lf 5839167513)) (node (lf 2023651) (lf 8560136011600552755226) (lf 2023651) (lf 2023651))) (node (node (lf 18144022421519) (lf 138550948364346) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639465) (lf 135801497608240) (lf 3825639465) (lf 3825639465)) (node (lf 15101321377) (lf 8707556831907562078216) (lf 15101321377) (lf 15101321377)) (node (lf 141304224653501) (lf 8781496945983028166692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414894044026257412) (lf 900812294920142876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557073053) (lf 720654009127665678) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500738601) (lf 8559982881516640485388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 9445777922907221852254) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3293455) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 9298275991627431346204) (lf 15503532199) (lf 15503532199)) (node (lf 12953575599) (lf 1071955127135223822) (lf 12953575599) (lf 12953575599)) (node (lf 9150666052579048063144) (lf 9445471633052583362572) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11543879812) (lf 3318163) (lf 11543879812) (lf 11543879812)) (node (lf 12684992677) (lf 900818893063749676) (lf 12684992677) (lf 12684992677)) (node (lf 13490495625) (lf 1044925281490239524) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 8191201123528620867598) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 50029859676187) (lf 131951865233436) (lf 50029859676187) (lf 50029859676187)) (node (lf 1080969475564880040) (lf 8855464081656258527296) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698569883) (lf 1062977067421630568) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 8191093047033168429088) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11585104751533025091634) (lf 1112485874110955528) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 57731139018789) (lf 6936768480020026228744) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841393) (lf 8781496952580097933360) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 9372062969021915398174) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691421873) (lf 846775146571595802) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925347) (lf 8707745985290935238668) (lf 1925347) (lf 1925347))) (node (node (lf 1269907) (lf 3211631) (lf 1269907) (lf 1269907)) (node (lf 8707709976289488437388) (lf 1080973873275338796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1835208) (lf 999895882286219312) (lf 1835208) (lf 1835208)) (node (lf 13577380161132323242032) (lf 9445777878926756741134) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 18143888236557) (lf 13423149096) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916265447589) (lf 1135039060915486832) (lf 103916265447589) (lf 103916265447589)) (node (lf 138553499222172) (lf 5903588682303826657288) (lf 138553499222172) (lf 138553499222172)) (node (lf 1153058410315284664) (lf 8781496943784004911136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357631641) (lf 7084306412609045069848) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504349) (lf 1062947927477813256) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081079493) (lf 8781532959386884407304) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926621089857) (lf 9445804919216218685488) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 9371810772940340330536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933595545776) (lf 1112492472791433248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057873069) (lf 6936669404126758780942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295670941) (lf 3441021) (lf 14295670941) (lf 14295670941)) (node (lf 16040583343) (lf 9371981911925203976236) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 999902483382517820) (lf 1745107) (lf 1745107)) (node (lf 16175145137) (lf 8560027925209495666714) (lf 16175145137) (lf 16175145137))) (node (node (lf 12684894365) (lf 125355869110316) (lf 12684894365) (lf 12684894365)) (node (lf 2023609) (lf 9150666049822886068324) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 8190993954647226564616) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846119099) (lf 9445804910420125663264) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 95509714830349899919622172) (lf 1112485874379390988) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911075) (lf 6936615359831718608908) (lf 16040911075) (lf 16040911075)) (node (lf 141304224686273) (lf 8560289157077627813956) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 756688309476966532) (lf 3227973) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124066) (lf 9298167911833444024360) (lf 128655344124066) (lf 128655344124066)) (node (lf 125358554259588) (lf 1071955128343183392) (lf 125358554259588) (lf 125358554259588)) (node (lf 69826438324327) (lf 6493992582353198022670) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 13423018008) (lf 14429708439) (lf 14429708439)) (node (lf 11216124826914795126824) (lf 9298167918430513791028) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967253) (lf 1044942873676283972) (lf 8120967253) (lf 8120967253)) (node (lf 2056371) (lf 8191237158922709663770) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615255) (lf 126456722931776) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543129) (lf 1112466082901360648) (lf 4362543129) (lf 4362543129)) (node (lf 1843361) (lf 6493974564656153624584) (lf 1843361) (lf 1843361)) (node (lf 16980549821) (lf 8707745998485074772004) (lf 16980549821) (lf 16980549821))) (node (node (lf 125906229436579) (lf 6862963500321660567580) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971869) (lf 806241099852414990) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860028456) (lf 6051252709085342334988) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 8412471989217083588638) (lf 15503581351) (lf 15503581351)) (node (lf 12819325087) (lf 1153057303823384590) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052578913616040) (lf 8560081960708442816524) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961448981879698046982) (lf 3408231) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906349229) (lf 9371756731943835041836) (lf 15906349229) (lf 15906349229)) (node (lf 745551) (lf 1062939679999754276) (lf 745551) (lf 745551)) (node (lf 1144045712696983726) (lf 9445579720543152078862) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85232590957989897477251082) (lf 94568603549726) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 483379) (lf 9298276011418640646208) (lf 483379) (lf 483379)) (node (lf 15101288605) (lf 1071984266676387944) (lf 15101288605) (lf 15101288605)) (node (lf 1040503) (lf 9445471644047699640352) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (node (lf 12685107355) (lf 882780298319126536) (lf 12685107355) (lf 12685107355)) (node (lf 130307766132963) (lf 8707655911099364409352) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 8707746005082144538672) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1155205) (lf 3375401) (lf 1155205) (lf 1155205)) (node (lf 101716705222821) (lf 8855211866882985787432) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744801) (lf 1071941381091909658) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930565189677) (lf 8707863078881247084556) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10537345171) (lf 3342703) (lf 10537345171) (lf 10537345171)) (node (lf 61027123585039) (lf 8265096202707324796972) (lf 61027123585039) (lf 61027123585039)) (node (lf 5704933395) (lf 1044931878560006192) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107185) (lf 6051252716781923729434) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1279055281669775386) (lf 125355600674856) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12685058213) (lf 9150548947436481200212) (lf 12685058213) (lf 12685058213)) (node (lf 69825364418591) (lf 7231754255613330292744) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 8707745996286051516448) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454623) (lf 8412471985918548705304) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977645) (lf 1112519958971924488) (lf 35738221977645) (lf 35738221977645)) (node (lf 9003074085041039229124) (lf 8781650052977196253192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 116061638510494949099438144) (lf 8781532987974186729532) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 11208351879) (lf 11208351879)) (node (lf 12550791341) (lf 1080973873006903336) (lf 12550791341) (lf 12550791341)) (node (lf 9445602263833815416992) (lf 1112496870838009888) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507057823917) (lf 8707556835206096961550) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087250788484) (lf 3277185) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8781505959783715618958) (lf 1035937877135769646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2007253) (lf 1044938475629772860) (lf 2007253) (lf 2007253)) (node (lf 1007667) (lf 7231916395095520575514) (lf 1007667) (lf 1007667))) (node (node (lf 12684894365) (lf 13423198254) (lf 12684894365) (lf 12684894365)) (node (lf 1564839) (lf 9150666050922397696102) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 9445372551661757775880) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 114852675792889672658419772) (lf 8560081973902582349860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528357404707) (lf 9150593950447406153752) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399665325) (lf 999897532962947084) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243941) (lf 8707502790911056789516) (lf 62129454243941) (lf 62129454243941)) (node (lf 9482770506747171569856) (lf 8707908145663846449220) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 900812294652502150) (lf 3162443) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416805) (lf 9150611973642008690728) (lf 59926672416805) (lf 59926672416805)) (node (lf 15436792008) (lf 792723697793630244) (lf 15436792008) (lf 15436792008)) (node (lf 110621361578709332567834702) (lf 8560027918612425900046) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1677910025) (lf 131951596797976) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849709) (lf 9298023806540972556346) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549291054145634328) (lf 1071964470836232243) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9224480056518695862450) (lf 9445615755937240875034) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 139650862661696) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526453) (lf 806229004821676040) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 8560009900915381501960) (lf 7181475939) (lf 7181475939)) (node (lf 70927023726687) (lf 8781650068370359042084) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229436549) (lf 6862999529118679597084) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808194401632412) (lf 882783596854009870) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136905372803303) (lf 8191075021639542636556) (lf 136905372803303) (lf 136905372803303)) (lf 3293449))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 900825489059872796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 1044933529370951694) (lf 4362592287) (lf 4362592287)) (node (lf 132506789388489) (lf 6493992581253686394892) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 9372026945722454507560) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646789) (lf 882795691481915428) (lf 1646789) (lf 1646789)) (node (lf 132507192090855) (lf 7231916388498450808846) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893321) (lf 92369446043676) (lf 10268893321) (lf 10268893321)) (node (lf 132503030833321) (lf 1080973874617516096) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827035) (lf 1062971565098647603) (lf 1827035) (lf 1827035)) (node (lf 16980582645) (lf 8781695098869074690074) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031887) (lf 16913072252) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526425) (lf 1112477078017802248) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 6936714436824497684488) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106334) (lf 8781713118765142343716) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1117002669354844190) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 738675004706947098) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 8191201122429109239820) (lf 16040960235) (lf 16040960235))) (node (node (lf 10604372102) (lf 3178861) (lf 10604372102) (lf 10604372102)) (node (lf 103915728511117) (lf 9150449846254446313516) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 846775148047990832) (lf 1925339) (lf 1925339)) (node (lf 70926084202601) (lf 9445615749340171108366) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 120409073901723) (lf 131951999451166) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466531) (lf 1035953272043389028) (lf 1466531) (lf 1466531)) (node (lf 15101239453) (lf 1071986461069115443) (lf 15101239453) (lf 15101239453)) (node (lf 2023639) (lf 8707655924293503942688) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293661) (lf 139654083887216) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227824150620029082) (lf 999897532694511624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 125909316706469) (lf 8560136001704948105224) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590897) (lf 8781650074967428808752) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 900822191330246696) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728433) (lf 1112479278651703328) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788193594314408036) (lf 9445777877827245113356) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295670931) (lf 3408249) (lf 14295670931) (lf 14295670931)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1071955129416925232) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 8707583863400931000346) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537361549) (lf 139649252048936) (lf 10537361549) (lf 10537361549)) (node (lf 466995) (lf 9150666047623862812768) (lf 466995) (lf 466995)) (node (lf 123710025195735) (lf 9445363544462503018504) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980599019) (lf 8781650066171335786528) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079196) (lf 8264916047727113371672) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723839311901) (lf 1112467182681440268) (lf 68723839311901) (lf 68723839311901)) (node (lf 9003074085041038983332) (lf 8781713103371979554824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002305) (lf 9445732868219250393148) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740061028098481635332) (lf 3326269) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772016803) (lf 8265096200508301541416) (lf 15772016803) (lf 15772016803)) (node (lf 1459221259480481796) (lf 1044923082466983968) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399415980) (lf 6936696425724523053070) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10268893331) (lf 86871619387416) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 8855274923874838855732) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 1071960077420576828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 9445525683944693301274) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 2023575) (lf 135799215906830) (lf 2023575) (lf 2023575)) (node (lf 8657838113) (lf 7231817306008113594376) (lf 8657838113) (lf 8657838113)) (node (lf 16980598973) (lf 8191201135623248773156) (lf 16980598973) (lf 16980598973))) (node (node (lf 88253503491431971867082756) (lf 900806797361922076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138605) (lf 1071955127001006092) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500754985) (lf 6493947545257412608012) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195139) (lf 9445804930211334963268) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3211535) (lf 286727) (lf 286727)) (node (lf 11342766243) (lf 9150593952646429409308) (lf 11342766243) (lf 11342766243)) (node (lf 4228243487) (lf 1062927585371848718) (lf 4228243487) (lf 4228243487)) (node (lf 132506789159081) (lf 8560027917512914272268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887652997285959254020) (lf 3211615) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12685025453) (lf 900815594528817196) (lf 12685025453) (lf 12685025453)) (node (lf 1646729) (lf 999889283538378788) (lf 1646729) (lf 1646729)) (node (lf 140203907735727) (lf 8781442890692871716878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635278472) (lf 116558702215196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497320616) (lf 9150593972437638709312) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070931) (lf 1153043562411065438) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 6493992592248802672672) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 136354475212896) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622809) (lf 1112479277041090568) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 8191201142220318539824) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3293473) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 9371954882630858309662) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35737953509409) (lf 806241100657721370) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040943843) (lf 9445579719443640451084) (lf 16040943843) (lf 16040943843))) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 130304812884133) (lf 963880282963492908) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 1112496871911751728) (lf 7449731087) (lf 7449731087)) (node (lf 62129722695729) (lf 9445732842930482954254) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337380) (lf 1080990367828803686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159933780124) (lf 1153052358504087662) (lf 123159933780124) (lf 123159933780124)) (node (lf 141303956283625) (lf 8191201133424225517600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10625756967207516225564) (lf 6862891440528599253016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026781) (lf 1044933528968298504) (lf 35738222026781) (lf 35738222026781)) (node (lf 134705812644037) (lf 8191237149027105013768) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889525313) (lf 9445777897618454413360) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2617319431) (lf 3326257) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 8855301938875533361192) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197695649) (lf 846764694902824992) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429788193594314358828) (lf 5903651735997144842254) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14295441541) (lf 3375485) (lf 14295441541) (lf 14295441541)) (node (lf 11745419407) (lf 9150611975841031946284) (lf 11745419407) (lf 11745419407)) (node (lf 5704933445) (lf 1153057306105086000) (lf 5704933445) (lf 5704933445)) (node (lf 141303419347121) (lf 6936714446720102334490) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10537361549) (lf 116559775957036) (lf 10537361549) (lf 10537361549)) (node (lf 1564857) (lf 9372063005305799114848) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 6493893499862860808200) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816731) (lf 9445777888822361391136) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 1080973871933161496) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 1112477078286237708) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638257891) (lf 5903597691702104670220) (lf 15638257891) (lf 15638257891)) (node (lf 141304224751857) (lf 8781713131959281877052) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1188972293469052932) (lf 3547567) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128654538801314) (lf 8412724196293774934056) (lf 128654538801314) (lf 128654538801314)) (node (lf 116561655931012) (lf 1062937480976498720) (lf 116561655931012) (lf 116561655931012)) (node (lf 69826572574827) (lf 8707583856803861233678) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546515) (lf 98966247473176) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 9298023803242437673012) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 1112511166905303108) (lf 8120967255) (lf 8120967255)) (node (lf 2023603) (lf 8707709964190497603610) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 13423345728) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825639449) (lf 135802302988339) (lf 3825639449) (lf 3825639449)) (node (lf 17248821471) (lf 8781343808202534502408) (lf 17248821471) (lf 17248821471)) (node (lf 17249050813) (lf 9445579732637779984420) (lf 17249050813) (lf 17249050813))) (node (node (lf 88255274414894044227608580) (lf 8855193845887406506012) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472877) (lf 738668407637180430) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642281) (lf 8707556834106585333772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 8781713150650979549278) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 9372062967922403770396) (lf 11745419427) (lf 11745419427)) (node (lf 12953575583) (lf 1112519959374577678) (lf 12953575583) (lf 12953575583)) (node (lf 8855486620552901755048) (lf 6936768482219049484300) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11544002701) (lf 3342687) (lf 11544002701) (lf 11544002701)) (node (lf 11611185293) (lf 8264952087519248678956) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 1112516662316040228) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144046262788374758) (lf 8560136005003482988558) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 50031738707987) (lf 136349911810076) (lf 50031738707987) (lf 50031738707987)) (node (lf 1080969475564863656) (lf 9150666030031676768320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16846119067) (lf 1062977063395098728) (lf 16846119067) (lf 16846119067)) (node (lf 16443547829) (lf 8560027928508030550048) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 131956697071716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819341499) (lf 846751500763291656) (lf 12819341499) (lf 12819341499)) (node (lf 64328745918533) (lf 7231916385199915925512) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841377) (lf 9445579739234849751088) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1122437) (lf 3227941) (lf 1122437) (lf 1122437)) (node (lf 97318121824393) (lf 900814494748737576) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421857) (lf 999883785980239898) (lf 106115691421857) (lf 106115691421857)) (node (lf 2056427) (lf 8781532961585907662860) (lf 2056427) (lf 2056427))) (node (node (lf 1728659) (lf 3260783) (lf 1728659) (lf 1728659)) (node (lf 1433647) (lf 1117002670294368300) (lf 1433647) (lf 1433647)) (node (lf 1966280) (lf 1112511165563125808) (lf 1966280) (lf 1966280)) (node (lf 132507192107241) (lf 8781713106670514438158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 33537319477275) (lf 116559507521576) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685090997) (lf 1144046260170244208) (lf 12685090997) (lf 12685090997)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 9445579730438756728864) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 106113677910173) (lf 900812294651707416) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 1112518859460280328) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081079461) (lf 9445615746041636225032) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926620958785) (lf 8191237177614407335996) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208302727) (lf 3473717) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1008916278968844328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602264933595545760) (lf 882793492458659872) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104127639781) (lf 7231817309306648477710) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 810733705035399300) (lf 3539325) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16040452239) (lf 9372026947921477763116) (lf 16040452239) (lf 16040452239)) (node (lf 14295916741) (lf 1112511166368432188) (lf 14295916741) (lf 14295916741)) (node (lf 17248952497) (lf 8707601877799440515098) (lf 17248952497) (lf 17248952497))) (node (node (lf 1319069) (lf 131952938975276) (lf 1319069) (lf 1319069)) (node (lf 1564851) (lf 9298276031209849946212) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479638) (lf 8559928836122088685576) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072701) (lf 6936768495413189017636) (lf 2072701) (lf 2072701))) (node (node (lf 1859747) (lf 9150539907251877609496) (lf 1859747) (lf 1859747)) (node (lf 95509714816837451367415836) (lf 846775145632071692) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911015) (lf 7231763265011608305676) (lf 16040911015) (lf 16040911015)) (node (lf 141304224555201) (lf 8707863109667572662340) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 900803497552822404) (lf 3260741) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 9371954888128416448552) (lf 1417261) (lf 1417261)) (node (lf 15503909065) (lf 1112519960582537248) (lf 15503909065) (lf 15503909065)) (node (lf 69826438324271) (lf 6936714440123032567822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642887) (lf 117657945423896) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333678124) (lf 9298239976024551850036) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510256153) (lf 1112516664463523908) (lf 6510256153) (lf 6510256153)) (node (lf 1859795) (lf 8560172040397571784730) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615247) (lf 131954281152576) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120705081) (lf 806222407751811080) (lf 8120705081) (lf 8120705081)) (node (lf 17248821409) (lf 6936696422425988169736) (lf 17248821409) (lf 17248821409)) (node (lf 16980484285) (lf 8781532974780047196196) (lf 16980484285) (lf 16980484285))) (node (node (lf 99517413531813) (lf 7084324429206577840156) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084401006900703232156) (lf 846754799298174990) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132506789404901) (lf 6493974566855176880140) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211529) (lf 9445795942803289505896) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9371702681051725103134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325179) (lf 720660606197432346) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 8707655913298387664908) (lf 1925227) (lf 1925227))) (node (node (lf 9961593097067773902854) (lf 3457383) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218125) (lf 7084387488397454164012) (lf 15906218125) (lf 15906218125)) (node (lf 876623) (lf 1071946878650048548) (lf 876623) (lf 876623)) (node (lf 1974385) (lf 8191237152325639897102) (lf 1974385) (lf 1974385))) (node (node (lf 85232590957988797898440714) (lf 105563719991326) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 417827) (lf 9372062987713613070400) (lf 417827) (lf 417827)) (node (lf 16980336853) (lf 1071984262649856104) (lf 16980336853) (lf 16980336853)) (node (lf 974951) (lf 6936768493214165762080) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 138553901154406) (lf 18144022470681) (lf 18144022470681)) (node (lf 16845873339) (lf 882803942382665736) (lf 16845873339) (lf 16845873339)) (node (lf 128108474425541) (lf 8781442887394336833544) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808577) (lf 8781532981377116962864) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 9150359772062875484200) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 1153006175592538138) (lf 106115557171377) (lf 106115557171377)) (node (lf 68727060930661) (lf 8781650055176219508748) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12147957907) (lf 3408241) (lf 12147957907) (lf 12147957907)) (node (lf 11142328850567662002214) (lf 9150539918246993887276) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150867) (lf 1112516663121346608) (lf 14430150867) (lf 14430150867)) (node (lf 16175194345) (lf 6493974574551758274586) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805813403) (lf 126455112319016) (lf 10805813403) (lf 10805813403)) (node (lf 134702859460773) (lf 9150593983432754987092) (lf 134702859460773) (lf 134702859460773)) (node (lf 105785658228184424664186958) (lf 8190984947447971807240) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833451) (lf 8781532972581023940640) (lf 8523833451) (lf 8523833451))) (node (node (lf 123708011454617) (lf 9150341748868272947224) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977629) (lf 1152996279987888136) (lf 35738221977629) (lf 35738221977629)) (node (lf 9003074085041039229092) (lf 9445732839631948070920) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 116061638501487749844697152) (lf 9445615774628938547260) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1171591) (lf 3359035) (lf 1171591) (lf 1171591)) (node (lf 15772016813) (lf 1117002670025932840) (lf 15772016813) (lf 15772016813)) (node (lf 565315) (lf 999887084515123232) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 8781343811501069385742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087519223940) (lf 3309953) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1450033) (lf 1080973873409556526) (lf 1450033) (lf 1450033)) (node (lf 16443416773) (lf 1112516663926652988) (lf 16443416773) (lf 16443416773)) (node (lf 111830139851395718072385586) (lf 8191147086930162090010) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684861581) (lf 123156980039726) (lf 12684861581) (lf 12684861581)) (node (lf 1564823) (lf 9298276037806919712880) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 5903651732698609958920) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619388) (lf 8707655926492527198244) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 29140078370853) (lf 9150611964845915668504) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021045) (lf 1044933529236733964) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 8781289767206029213708) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506746634698944) (lf 8781695121958818873412) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 900812294652502148) (lf 3195211) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538393350157) (lf 9371972902526925963304) (lf 33538393350157) (lf 33538393350157)) (node (lf 14362935430) (lf 806241101328810020) (lf 14362935430) (lf 14362935430)) (node (lf 110621361578709332567834670) (lf 8707601871202370748430) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 31338296188937) (lf 136349643374616) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783081) (lf 9298167921729048674362) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549304248956272664) (lf 1071964475467087940) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389599349) (lf 8560289133987883630618) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282383) (lf 15034024032) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622761) (lf 1112473779482869768) (lf 12416622761) (lf 12416622761)) (node (lf 7181459491) (lf 8707583853505326350344) (lf 7181459491) (lf 7181459491)) (node (lf 115457138711704186634747966) (lf 9445732855025110859812) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298010295745849426076) (lf 882803942785318926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132506789404873) (lf 8560009903114404757516) (lf 132506789404873) (lf 132506789404873)) (lf 3326217))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 548869) (lf 548869)) (node (lf 8412526040113757855876) (lf 8855301932278463594524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523358271) (lf 1112516660839645198) (lf 8523358271) (lf 8523358271)) (node (lf 132506789388457) (lf 6936714439023520940044) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1206980094170578948) (lf 3227993) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 9298275998224501112872) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 882803944261713956) (lf 15638012101) (lf 15638012101)) (node (lf 140203907735787) (lf 8191147080333092323342) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805780617) (lf 94568469331996) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607917) (lf 1117002671636545600) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794259) (lf 1062971569863491678) (lf 1794259) (lf 1794259)) (node (lf 16712114405) (lf 8781713113267584204826) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 17047289982) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711688377) (lf 738665109102297096) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 7231862342004387381256) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 9445795905419894161444) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3211553) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1144024267119116318) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738221944865) (lf 806234503587856410) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 8560136003903971360780) (lf 15906726115) (lf 15906726115))) (node (node (lf 11678113926) (lf 3195245) (lf 11678113926) (lf 11678113926)) (node (lf 130304812916909) (lf 9298023798844391161900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1917146) (lf 846773494955343920) (lf 1917146) (lf 1917146)) (node (lf 62129856913457) (lf 8560289127390813863950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 837756402579759250) (lf 136350046027806) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466515) (lf 1080989268317175908) (lf 1466515) (lf 1466515)) (node (lf 16980385949) (lf 1071986465699643500) (lf 16980385949) (lf 16980385949)) (node (lf 2039929) (lf 8781442900588476366880) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293657) (lf 138555109113976) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 999873892053663752) (lf 1548349) (lf 1548349)) (node (lf 134706081112293) (lf 8707709954294892953608) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590881) (lf 9445732861622180626480) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 8412553059507934543912) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728417) (lf 792721498770374688) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429734148749317144620) (lf 8781713105571002810380) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537345157) (lf 3449251) (lf 10537345157) (lf 10537345157)) (node (lf 97318524477583) (lf 9371954890327439704108) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 1112519961656279088) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 8781370839695903424538) (lf 16175177961) (lf 16175177961))) (node (node (lf 12684861595) (lf 98967589650476) (lf 12684861595) (lf 12684861595)) (node (lf 417831) (lf 9298240000213807661152) (lf 417831) (lf 417831)) (node (lf 140202833862875) (lf 5682236760618164142088) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599003) (lf 9445732852826087604256) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880453062808) (lf 9150359763266782461976) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 33538661785629) (lf 806229005090111500) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 9445795890026731372552) (lf 1892455) (lf 1892455)) (node (lf 141304358969537) (lf 8707908141265799938108) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15772115119) (lf 9150539916047970631720) (lf 15772115119) (lf 15772115119)) (node (lf 11953940565910645915652) (lf 1112516662047604768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413930598572) (lf 7231844330904412749838) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671562903) (lf 92369177608216) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 9297996781644673400884) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272597) (lf 1112519962461585468) (lf 6510272597) (lf 6510272597)) (node (lf 2007219) (lf 7231970438291049119770) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454287) (lf 138550545711156) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 135800021213210) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843423) (lf 8191047997842755108872) (lf 1843423) (lf 1843423)) (node (lf 17249050869) (lf 8560136017098110894116) (lf 17249050869) (lf 17249050869))) (node (node (lf 88255274414894044227608610) (lf 8264852999531353325596) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557138589) (lf 1112519959240359948) (lf 106115557138589) (lf 106115557138589)) (node (lf 66528037642341) (lf 7231817308207136849932) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227907) (lf 8707908159957497610334) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 9298167905236374257692) (lf 11745435815) (lf 11745435815)) (node (lf 8523341855) (lf 1112518859862933518) (lf 8523341855) (lf 8523341855)) (node (lf 136904835670185) (lf 8707601870102859120652) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95118293049477) (lf 3277151) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686285) (lf 6862999537914772619308) (lf 11879686285) (lf 11879686285)) (node (lf 15638012041) (lf 1044925280483172388) (lf 15638012041) (lf 15638012041)) (node (lf 131407411994799) (lf 9445525677347623534606) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 1080961229026328744) (lf 9298167925027583557696) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16846151899) (lf 1153057309192093790) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 6936714450018637217824) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 138553498501216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9150449853405299277976) (lf 792708304630841352) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930430971973) (lf 8781388844198808289288) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 8560136023695180660784) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3457315) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 8855464062964560855070) (lf 97318121824421) (lf 97318121824421)) (node (lf 70922862469153) (lf 1112485875318915098) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 8191237151226128269324) (lf 16846282987) (lf 16846282987))) (node (node (lf 10109185075051814371347) (lf 3342701) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 130303739076749) (lf 1026930677746794540) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079625) (lf 999895880608145456) (lf 16175079625) (lf 16175079625)) (node (lf 70926084186161) (lf 8707908115977032499214) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 981886983952621714) (lf 102265856147496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363716799950966136882) (lf 1117019164847833190) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138553499271324) (lf 5239505895649074839560) (lf 138553499271324) (lf 138553499271324)) (node (lf 1153058410315284712) (lf 8560136014899087638560) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10625756967207516225560) (lf 6641584554839210524696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311931) (lf 1044909888327450632) (lf 68723839311931) (lf 68723839311931)) (node (lf 134705812644005) (lf 8560172030501967134728) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889394241) (lf 8781713125362212110384) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1543626759) (lf 1543626759)) (node (lf 6789194545579406164104) (lf 9150449844055423057960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197630113) (lf 846775146974248992) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057873125) (lf 6051225688587089690638) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14295670937) (lf 3391869) (lf 14295670937) (lf 14295670937)) (node (lf 16040452263) (lf 9371972904725949218860) (lf 16040452263) (lf 16040452263)) (node (lf 7852433477) (lf 882808893070671932) (lf 7852433477) (lf 7852433477)) (node (lf 16175177905) (lf 7231862351899992031258) (lf 16175177905) (lf 16175177905))) (node (node (lf 12684861595) (lf 117659287601196) (lf 12684861595) (lf 12684861595)) (node (lf 1515687) (lf 8855473108646722584676) (lf 1515687) (lf 1515687)) (node (lf 122610245099679) (lf 6936615357632695353352) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816699) (lf 8781713116566119088160) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351843) (lf 1117002668952191000) (lf 1351843) (lf 1351843)) (node (lf 95509714830349899919687724) (lf 806234502648332300) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040927463) (lf 6051171644292049518604) (lf 16040927463) (lf 16040927463)) (node (lf 141304224751841) (lf 9445795918614033694780) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 92919001325701) (lf 3178821) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124076) (lf 8855446054063609479208) (lf 128655344124076) (lf 128655344124076)) (node (lf 125357748953220) (lf 1112518861070893088) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129856929839) (lf 8781370833098833657870) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429642899) (lf 102264782405656) (lf 14429642899) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 1026930678283665460) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272537) (lf 1044942872669356083) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 8781496940485470027802) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870927) (lf 123158187999296) (lf 34636696870927) (lf 34636696870927)) (node (lf 8120639541) (lf 135805658841139) (lf 8120639541) (lf 8120639541)) (node (lf 15101321377) (lf 9445426594857286320136) (lf 15101321377) (lf 15101321377)) (node (lf 16980549869) (lf 8191237164420267802660) (lf 16980549869) (lf 16980549869))) (node (node (lf 99517145063587) (lf 9371702679952213475356) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472861) (lf 806234502782550030) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044900) (lf 8781343810401557757964) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 9445795937305731367006) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3358995) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 9372080982320913285148) (lf 15503515811) (lf 15503515811)) (node (lf 17114341567) (lf 1152999578522771470) (lf 17114341567) (lf 17114341567)) (node (lf 9150634525732254580904) (lf 7231916387398939181068) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 94568470126724) (lf 3514795) (lf 94568470126724) (lf 94568470126724)) (node (lf 15906218149) (lf 9150395803058917769260) (lf 15906218149) (lf 15906218149)) (node (lf 15638012041) (lf 1062939679261089828) (lf 15638012041) (lf 15638012041)) (node (lf 1080995317913796782) (lf 8707709957593427836942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85231410240267290920763402) (lf 138548935098396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466419) (lf 9298239982621621616704) (lf 1466419) (lf 1466419)) (node (lf 15101288661) (lf 1112518865902731368) (lf 15101288661) (lf 15101288661)) (node (lf 16443416757) (lf 8707601881097975398432) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 136354743648356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105016045559963) (lf 846775145363636232) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930162274341) (lf 8191147077034557440008) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841345) (lf 8191237171017337569328) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289447) (lf 8264916056523206393896) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691323553) (lf 1044933530176258074) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941613) (lf 9445615748240659480588) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 1135017068803883052) (lf 61026184060943) (lf 61026184060943)) (node (lf 1966304) (lf 1044931877552939056) (lf 1966304) (lf 1966304)) (node (lf 141303419363565) (lf 9445795893325266255886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 33537051025421) (lf 117659019165736) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622757) (lf 1135043458961997944) (lf 12416622757) (lf 12416622757)) (node (lf 69825498701911) (lf 6493884492663606050824) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315186360) (lf 8191237162221244547104) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 106113677910169) (lf 7895963151853741735960) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064438813) (lf 1071931485487259656) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497435301) (lf 8560289124092278980616) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926084087873) (lf 8560172059089269456956) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1122439) (lf 3506485) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 1026930677478359080) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595480224) (lf 882803943993278496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104127639725) (lf 8191048001141289992206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954848893111255172) (lf 3383707) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 131403384938639) (lf 9298023799943902789678) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 1044938474622779443) (lf 16443416773) (lf 16443416773)) (node (lf 9445818464107210014896) (lf 8781388854094412939290) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 103914654638221) (lf 136350985551916) (lf 103914654638221) (lf 103914654638221)) (node (lf 1466535) (lf 9372063007504822370404) (lf 1466535) (lf 1466535)) (node (lf 1008928926708973726) (lf 8707502788712033533960) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889492541) (lf 7231916400593078714404) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899516968988) (lf 882803942651101196) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266394278) (lf 8190993956846249820172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250817) (lf 8781650085962545086532) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 900812293645844612) (lf 3293509) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350181) (lf 8486529186987256873000) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430052487) (lf 1153009474127421472) (lf 14430052487) (lf 14430052487)) (node (lf 69826438291535) (lf 7231862345302922264590) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333678120) (lf 8265006138411358617658) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120868889) (lf 1062957276212330564) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 8707745992987516633114) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282395) (lf 136352327729216) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825541145) (lf 1112467182413004808) (lf 3825541145) (lf 3825541145)) (node (lf 17248821409) (lf 7231844327605877866504) (lf 17248821409) (lf 17248821409)) (node (lf 9445872513900345131196) (lf 8560289139485441769508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692598437) (lf 900814493943431196) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697964) (lf 846775145766289422) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608659657) (lf 6936696424625011425292) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227913) (lf 9445804950002544263272) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1008916278297755678) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 806232304564568090) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 8781442889593360089100) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105863866925062) (lf 3211625) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915728511141) (lf 9297996777246626889772) (lf 103915728511141) (lf 103915728511141)) (node (lf 876611) (lf 1071955128611618852) (lf 876611) (lf 876611)) (node (lf 62129856946281) (lf 8560172033800502018062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85232590957989897410068490) (lf 13423067166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 417811) (lf 1080981571735781462) (lf 417811) (lf 417811)) (node (lf 14698586269) (lf 1153049056546455603) (lf 14698586269) (lf 14698586269)) (node (lf 2040055) (lf 7231916398394055458848) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 139653412798566) (lf 35736342749213) (lf 35736342749213)) (node (lf 138001394393243) (lf 882780301741817864) (lf 138001394393243) (lf 138001394393243)) (node (lf 128108474425509) (lf 9445525674049088651272) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023743073) (lf 9445615768031868780592) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 9371720700947792756776) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115557171361) (lf 738678303241830432) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722662957) (lf 9445732841830971326476) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14295441555) (lf 3482023) (lf 14295441555) (lf 14295441555)) (node (lf 11879702695) (lf 8265105209906579554348) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1062947930162167856) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074417) (lf 6936696432321592819738) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88521223397517) (lf 131952670539816) (lf 88521223397517) (lf 88521223397517)) (node (lf 16443220149) (lf 9150593984532266614870) (lf 16443220149) (lf 16443220149)) (node (lf 105784551419033653416149022) (lf 8559919828922833928200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833435) (lf 9445615759235775758368) (lf 8523833435) (lf 8523833435))) (node (node (lf 864779649745649816) (lf 9297915701458217795608) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723839311925) (lf 1153019920025387016) (lf 68723839311925) (lf 68723839311925)) (node (lf 8707908163813707907236) (lf 8707908112678497615880) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304359002361) (lf 8560289152679581302844) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 12550774947) (lf 1135017068535447592) (lf 12550774947) (lf 12550774947)) (node (lf 1613893) (lf 1112511164489383968) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 9445426598155821203470) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519273092) (lf 15033172035) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 26941189365801) (lf 1117002670428586030) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1062952878165819452) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8560081968405024210970) (lf 2023669) (lf 2023669))) (node (node (lf 1286285) (lf 136351119769646) (lf 1286285) (lf 1286285)) (node (lf 2023615) (lf 9372063014101892137072) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 6051225685288554807304) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768237) (lf 8781442902787499622436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528357437477) (lf 9372026936926361485336) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399599773) (lf 1112516660705427468) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731273498665) (lf 9445372553860781031436) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770504547611443392) (lf 9445777908613570691140) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 59927477755949) (lf 8855473075661373751336) (lf 59927477755949) (lf 59927477755949)) (node (lf 15436677254) (lf 846766893926080548) (lf 15436677254) (lf 15436677254)) (node (lf 110620845065368920025317422) (lf 8781388847497343172622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797321) (lf 138548666662936) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849705) (lf 9298239979323086733370) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549304248956256280) (lf 1112519962998456388) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8121131061) (lf 8707863086577828479002) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326799) (lf 15302459492) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416622745) (lf 720650710592782344) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 8781370829800298774536) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634616894) (lf 8707908128071660404772) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412526040113757855906) (lf 8855247889082935050268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808193998979228) (lf 882783600276701198) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132506789404841) (lf 8707583855704349605900) (lf 132506789404841) (lf 132506789404841)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p40272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211e3fb88c3108d457e024915ea31b135c2689174a31713648c4444b81ce112a8c4c04308e5461e2689176a30b1af42585183839e080a8c0c633094d45fe31a917d8c661bea8bdc6d1096145e616a9126a18714148615177894e45d6317862d0df545ce0238066a2e3109c0d6516f84e6007c055516d82aa14ba8b5c165035945a61019167866e0d9a8b2c2f5035a0ad40b280aaa2c7055429651618ae612ca8afc22700d145760ea8272a2b715ac841512f807a44ba8acc5052249455e0e7826aa2ab15848a9c0ff036145460e781fca29f0e14228514d8aee43228a5c10700e9452621282f4a28f007c8885145803204b28a1c5610359450624990d4a27f0a54838513d807a073c891513b8a2204ba89cc56d096d44de02880a690c322dc430480990ce202289ac4cb01ae03e40335133865203e406a5131803e029a897c295012d44b645b882aa257211417a51298c6243be13990ef04dd449e3188698a24b18c42535123852a07f2890c5050ab1447628287812239447e282911d8ad2156288dc2d5223318c44e351178e1e1dda88ac0b314c5444e02880a4a22318c4139510f816644362888128a217009c0445109893a4392883c7250e421552882c18d084202aa881c1cf004544061ab86f70bad43fe1208078a1fb00ac2c9822521f7228c23250f98fd621da87bc15b038d43d616580a6a1e7009c03450f1873604aa40fc8b7103d43be0e782b2a1db073c13950eb807201e2874c22320ad439e0228293039e0802872d0e1011110ee21d844d06cd438e1938325004543868008648a1bf08840f25055804e089c82a50dd8b9e121c23f41a781f2069c03c821f05f1436e3aa8648a1b30b54053484b9126212a86bc24d021601e286ac04309b211b2869c17b02fa0d9a868d0010c8d22b644988aca19f0e2408647c9894a155a2a3c74d0e421f242a38784a19b1a1c25350cb81de139242cc721083a21623c4c7210f11432636084b6a18f019c405c80b11921fca862c351069a0662861c56b0a5d220e44184a2a183105c2294a678e3e299a85fc0490112200c03490bd91861fda39bc71f070e182c39b50bb8e3e1cda85cc4cb0a5542de40690b59196229a813c71f204d42ce1c69026a163140c0b88118a15f0d7422c50ad918e0222855c80d10e3232c43850a98eea14ba853c8190ffd429622e90a3805e428c0434a678c1e299a851c463118f2024433887890d721ac43688d490a7231c429485d91ae2172850c37d04ad427e2cd86faa13b0654197469788421a5a428c70d10a140461148349202220ea197c319065d426e39087430f0920fe45f883ea1333d6c7b3827d1c19214632c8776832b2144462419183220d740ca50978356425640088cb104d1fbe3f7886a913b22fc44e50938e3e1c2c1c0873090a3234442848598e9e1e223f8c7f110b20d2241ec8c71079424619187210e9e1bea1a1c32106850e4e18d8392a11f1d0c3c3508d8c56271a845c155038d271e0e7826c9387271c27989c2843b073410e4a638a1604a2075c72501d612f427245c58e3e422a2dfc71f14c5161e39182170b0e175a22dc5bf0dc6171222bc45b069a115a527ca5314921e6c527508b87161c2439a508996222d243d98b4ca10f0e24086836104a942161a6835b04a92d7658a8b5d0f2e2d7a841c15509b214b2840c17920ff02cc094507d807e024283dc7130b7541e61c4825682a3054483a5077819241d601d809088970e140db810c8873112c21c8366a0e7412c2c788a390ee17c43f5c7eb11450abe1579071807a024a837d04920db412c835c8a910e7230c43950698706095c833c35b08a5419601d815f0121418e1c38736a0c329c438f9060910b21c44658884a0c326e45328a70a0bf00fc237505d8e3e299a535c03f0125299e1c5873684b309641ae878a85430a8404949d981d6043212cc72109ca1bc43c2425384a60d3c12c49d587161cd24e9c9d313aa276427389da94cb0e3439b4a63871a1cd24ebc9d714d629c42738a6693af275c53484e914c9275e27684f314c5274e4e889d709d2274a4e8c4ed09e6274282dc21b0afe175a82cc7070e5d415e016827920ab0224829c2f320a32004465884496b70294053807700ea03cc20f838916b5413e3569048a09b0b1434b504b88ba163c01584648fd3022440187e910e61192824c58f0c8d411e22e859700621192822c4bf0df5410e38686faa08300a41128068a07f18ac253503d8c4a129a81dc10701a940e636784b6a06f07ac81ac8771073224c41c4397872e05dc09350338d7218943315031856e027a817c511094d3ffe0168fff011109a613484a6a05b1af425a408980fe0222815c01b204140a63638662a04f1c14399502580360a74049409f8102027a811c0310446164c0f45021851e024a80fc2c3014d407600f801b2037092c03b50198716093a80bc38904a14056034883311961fd2809c6a30c8d213e1a4884f2023235c42c500f847a01da806c5cf08fd402e1228076a0131ae425a50078ffe4016464880a9033232440c50039036232c4065001915a224c4034fff83d2200c41ac8c31069031e05d80c700452d6e391821306cd2a0620e874f0749176e2ed8b5b0bd22a022edc5db0bbe2a0a7fec2130bad3fee1b4831903c60eec196424981d6139211bc249046e0d9a7fcc05f0905) (ReplayFast.packedGroup 6 0x16cc23491f90a62195425352b385aa4232958c6610ede4abe8fc84a6a55b05d492852ab8082080401080d6a51f1894151928ea55305c404e52a78c56198a952c5b723154a8e8f5808ca54308d4039529f8ed219822a6c4c30a9a139294ec04900d14a6e3a1878ca53310743a7878ca13f169c84f48938d4e415236ec57f0bad16662cc88930db9227644e8348a52f0ad41795295814a01641b35293897a1392948c625251f1aec331528d8d921702929c4ad24a54a2e31286b50cc54a261138069245e118a19cc339071d4a1e161908ca50b1ffc04352838b261192940c1df08c949fe2c68464a4fb1b242d58662a4f70ad484652798832470a93bc647115221cc23247818f02155293ac753074949ce1b3927181da49be0788022a4db401404e526b8eaa192a934c6f50b8547fe14791fea4cf173c23d52658a1e1392931c7130b79498602b8022a4bf468c237525d8b1a07a292dc029044201a292cc45d0b2e481a92bd20f00e549561478a6aa4a7012481850d783a2435a928c13d20fd493e02e82b5015549360e680228147028c30e82b52469236626a86fa90bf217c46c49d1827a2742925c5a50b721bea918c0412461492645c867ea48b00dc9225247843e01a2922c23d00e5486e21b921aa487009c04351cf820e473a920c0410045489e0178462a417121c86a51a7809202728cfc2812215448e081810906cd43ee023809ca1af167c2e5858aa163012403350a58092027a851c05d21b12d6e02e80aa93a302cc06b48dd8a0e14242d286fa91b705c443388d780160272468c61f056e1a0211ac235048e0d9a467c05d0149232e02487ff200a027a464c057244d226e44d888b0eb9230e013920a91830c8c8d348bf807a448a45bc45d21f522c60288b5a914301fc851489988ba467a44bc07f21491fa622e87e890db00d486b4867810642c212cc72104b11cae27c89d08b931c742e4446388ba118a233c45d08cd118622e846088cb117423247198e321caa3bfc71b0efd1df638d877c823f020c08f41178106045a08ec0830239046e041811a8233020c08c40a181020282195c31906550cb618c832c86630c64198409b8102026a051c08101450276040809c810f01fc043408b80fe022a046c07f0119217e436885e8fdb219c3f6486590ce219240ac867102920be465882e802b232c00a4833919620ca411c8971045072e45f81ca912722fc44c488b91a2233a057c8d7015d210646b88409113224c46e48639126218a443c8b711b5220645b88888fcf230c3f3487f9186228243ec8c3110d1f9646487e48fc723243f1487b919222c242dc8c911151b7646086dc894721fc251482f90fa128a40bc88109451f9643d84a28693216c1a441cb905e072a057c817015d00563f280148fdb1fb400a47e78fce00523f1c7e3002948fe01c846ea1671c7c85947378fae1cda865c4c52195423e390908e94cb1c7c53250598e3e4162831c71f20c5275638f89d4a0b71c8c82d47858e421e123c6c7210f191e1e39087868e6b1c7c39a47318e3e1cc2397c71f0e5d1e2e390878a8e671c7c3994ffb8e063fea7fec7231ff9175e39185d684931c9412444e58e4a1392880c6ed2201423614b908ca47b0b0c0ba80a8a477132c296523980ba407a91bc6810a8222d645a888f916e223a12fc02104be04b291ac28b138d48ce39485f2a4630d9c084833701a948be43887f4a45b0a2c10051cd847e0802400c0891002232c8e6522b808a135c2dc8472a4531dec5af51f98a1247e2913c0372205489614581fc9173224c45c52238b3a16b437d522185160b0c0e7826b138e18d41d280a8a43f1dec340521d82aa041c0e3521b8892483a90cc58d242f073c90ac04104011fa601782870b2e1fa2909c74904e1484604087f5101a019c04e80f902ca0702907c05300aa0d9a906c1551221482e879806706ee4042904c1c923fd481e232906b0c8d48160ac9203806602423fec8670ff948063948b2080fb092c03dc07b002e01f28ffc631058a09b28fec571096d081e121836683ff081c00d81fe85af016c16b80a6a3f7060c1b351f98a0e1bea8fbc02f0fd147d61bd80da849b09341b351a18082460a40dc8cb103520ae8d0882aa3e7008406d515d8c664572396c72d0fc147c63fa91ef844e01aa8f6c7f523d7232c40051e983ee094a8f3d19912dd4796022846e95030c8c54051e38a0a14b28f0c383038d477e00e80a4a3bb1d343c451db804e089c044905105f12a1e5438a730f362a2a8ecd05105e9475e2c68202a3ab0b441b351d3870a464408651d180a2473e01a80728f071e0c16c8698a39b1fd403351a78a5e14b43a4870f234d472e2859124874b0c8c20d83a4a3930b5405551c78ada43228e2c97b12de1e6c4bb51c386460e928e0c2d50c6209b28dfc1490a5d46f621382f4a377200446587f5237303fc03351b78c6a1bea8dac1cf04e146ce318826e909b219c42651b1866e07f28d7c4bd0df546b63728776a35718c487651a9803e08028b7c01f03f944ae16a863122dd229e45388cb2255469e26991a5a3021bea8d1c58d0c8d468645b87f8a33f00bc2c787e8a33b15940d6519b885e46664ba84af12d9465e113919581fe01aa887c1690ac203fc0d547f7830e443a036c8c30fee01ae036800100d5464e248917aa3230d74228518f85f2)) (q (ReplayFast.packedGroup 6 0x50de13b8e0ea86b38342cb8e40a867012404d5431883e106c888542f8e121cd2a16c34b0e6950ae2e98ff8a853089c1118d8ca84f0a0413d827f1c0d23361409424907b1bfc41e485d90ba2332597c5ed0bc62cbaa12c02f215a118aa11c7230e421a52a10c4a5012e006c138541f826e022aa0ec2851c09506e02f847ea833010406a52898162035259fc02b25112cf6356905496773a246e888991d092ce6300873493a7163c2c88c868e574c04801886689df274c3958b3909de13ac59e4b39967613d459f472b89ee1cac2788b38a727010406c80d706424e4aa0bd20f00f12c9ea0b9419164e17ac59854198bd217b4594541794b629742f38a56a82b4c046b448d78d8212c2420c2810d46192241dc8d702310af602b847c845308a415e88411075504e17a8845108647ac80280890002026a9b1c2b726c5504609982810115503e252812504e550361d083a30f0d502e07880e700e9405e03a8077041e405aa04c77b0a814386870808ca80f0a74a02c62b04e1500e0848449038d4a860838035086e110c22492ed241e02c4950540182ea02929ffc0270092429404e90f300ce103407082df0412230a9fec80710260224000809ca7f700bc04353f980ea01dc0738234a7ef02cc9fac39b02594fce3c58785069a1b8439949d58c1e27529f8c68b27df086c2eb42158046438c10a83668e8f1d143a384a6a7db005c00f8204a7d70b640be80a8a7d3123c02b900ca74b00b42c893a4a3ef11748fb53e78c6248d29f2c573096d4f8e20891c2a7c3017405353df8f821084346908ea7bb1c443a491c3069a10648468342880f1e5c2038430a19b43343c34b25964a297452c85dd14ad2c969ee85eb0bca2c929eecb2f0bbe2ca29edc6250cc94f663a18788a7af122c235846d0bea005c23f53d58d8e12c29cbc08102e2140c9cb809ca7a7141425351cd808a073c2d891cca7a300b49e7c28701114af6044800d25794f36143923d8b223ffa910d23d24414f2e14581cf094a142c28489c704e20b048e1422d845a234a9e4c4230f194f1e29685330a021d549e2c7e5114a1922150c03d05414f0e3e4855510ab108c3c3483f907e21529b4d36920fd4f062828556a77f129433153bd8286142c29653bb894a14b29dcc03b02be025a9dbc4dd11b14ed63aa852ea7671404296526da4da1fca840c13d2101184e38f8612a5e319a4331874525e14ec63f38802a75f05fc05253ad889e0c529d5c7690a554cee2db933aa75342d432353a7804e4e9632390010111067e0cf82f4a7470bcc05093a1a00a210a9cfc57f08fd43fe08590fea73b15a429745d18ba20d9a903c45d0b1e1ab4903539b8a22065a9b8c0b326e14e664388462a72f2054441539588da11f426884e4a5b318c496c539381620d9a924d249102d4e46232887710f220e43fe81e9271f0034034538d8d5a41ba9c5c58d0eaa199a9c4c74923854e1e13d861f26f64d7281ad03503d14e1601180c104094e0e3fe80688317062c0525381803a036a9bfc50f26c94df6287850d26cd4dee4568816a6f31ab417953778062165c2335135805644d4231537586c2065a996c0ff26594c1624a9304a6e70adc050537184be008a458c05708fe22c423e5031895a40c241ec36f0e3108b641e822ca6df14bc296870f0e8a1bea9b6c7ed10f211929b5c52d0e9f132c231441d8e9e10743c35369883604b29b3c5a10b661bea9b2c635094d4d8e0b384ad014219fc9b0c8b910254d7e0b391a6a65b0124996535d8b2e22129adc87308c5404e404808c910b187c80944fb80a2407a126c463110a13ea11cc23904994d6638685bca6af141481f5355a5ea02329a9c4d325e54b0e0e792c2a3ab0b348ea535189d606aa9a7c18b031a0d9a9a6c2b5014d4d2e0a480b302594d26282852aa4871fd48f59242a68f02d49a2c4e1099107ce0f98022a6870d340c9534182d24cfe2818118a67b016c1b351fb830a47ea99dc2a303fd4ce697984a6a66f01248dd53358216483a999c01f04054cc68ba902ea65f132c450532d82da158499281ab265744b440853298fe64014992532780c20d9a992c4ab02da0272991c09d200e021a916c1cf24594c8626984c8a63f1dbc26d8530a63b03fc858531b805e163c98cd2f5010d4c5e318902ea62b09b4138820f2627106416d53118b9e1852987c29d012d4c364058068a61709e404453098c3a09ca983c1d50b154b2e38592caa60b16a491f530387060942980c4ab02e2028297fc0b301aa07be0f78022a5fb1d241d245f18b8e17c297dc5750a5d4be62e38482a5df00bc13c92eea5ef022497ac8c708c94bce31492f18c4e1bea914c72924514bbe8569282a5db035406b92eb8e2e0d0a974c10724894b9e438927ea5cb07542e052e38a1640fa970c7eb0be54b7e28e8666a5bb202444152dba3f21bec31484a6a5b30b5413952d7905e223296ac6f509c94b4e28a83a302594b461488662a59f010c23752a989564aa2966c1d10b9a162a965c3810e654b260108200a58f12b493d809ea58b16dc8f240df804e09e4110910b100e200c41c90bd10e643cc0358463001a03e426581e50652036606f801901b14b0e14b8200a583142428591c2a57f09e4110910b257b47b487952bb843e485a95cc62b052209b295bc27501114ad60138225250648bc87944698b42) (q (ReplayFast.packedGroup 6 0x36c425786d51fc601c4183899d292308941458f72933b250449c89310e5e1ebc382894293370a3c9dc4973895e1b0c36a8fe30da6266c83190bb0e5e0d3c37187050bae26744b987af1315266e7f1899b131a11d42af8fd50a0a5242a82c56513195036038940d091a01eaa81c037245954060199020a9ff171ca7ec48d29f7015c23f540d8da61b547f18fdb14ca1ca40838f3b0aca260c845c4af13190566394898280e31b0c7f0940d1e760c2418282ff02b238cc0388db1004e15cc10f93e11d4212b4547816502aa0712038d08b00e24582845c57321151a6e42c869aa9f353641cd80b3094a04b2a06c309060a0bfc34e86d30daa1b0ca0654f7a26e3a82a7ac03301255036a068db1091a015c23f8ffd0b0e1614136540da7c23a8410f8049281a4ee471954f39026204445c888f0a82150c25084df0cf6171c23d540d9fc212b40138a8f02ce3bdc0b290f30fe640149928fd50a225034097802104d550362888fe3073650347dc855908564662a78d053011543de22190f6a9df02dc0b98128a9db00d413a827904fa3dcc7dc81cf048a53ae19d81fca9d30a4c4e354e780ba4032a72c153088e0ffaa71c231039a07f2a70c23d0629537e2da85a30df548de05280a702ca0ad491b45c984161722a6ec1cd246117262bc85c8a9b705b454754d9873609baa6bc6c7096953563ba857302b6199c29794d38b6a168c8fc54d1852e46d2a67d4cf069a0b0420c8251052e09c2a67c23505b5188e30f86230b31533631293d323ba129a19ec20103fe074419e86fa85630ac404a54cb80660a6404954c982720232a63c165249d125624a923ea56b012495a54c5839e0e6c13854c3894a194429854c18ace12caa5fc281011152f69bf86faa97710bc41f54b9a3f214aaa5bd1b90fea47ac438808708c652d6098923aa96700c490354b190f21ff4035510985024422a48c4a72922155c211874b219952be43b94ad915a1912a55c4bd295303cc27254a78bea416aa52c48508d9528e07c81c6a94315b436584b0a93f05fc467549d890e16c423750a18402081410990a0a93721cc2305499a14e021aa4bc087214e046aa42c43d04760c529d5c5050ad24eaa993c05f264d520ea429482a92b236c3ff4b01960e2c04581c4f31605524e369861aa92314142aa548f826e236a3f8c04d0fe1036e010801b01b547ce02091f30409523656284f71575522e0e78204a913460c159548780564c72a42c42b290920fe2b281b0866320fc198548588523c92a41cf31085e3e42a40c13327f551fe02e847ca8fb0e1422a547586ba0d340864ff583fe3dca7c3c1df03c20f5a037c06f0a4e3e1c3b9876f0ece3f3c38787050dca3fd472485730ace3d4412481392703245448684e9121d3fd6293907480df1c143b987670e1a1c3c3b7871100de3e1ca3e8dc71f9e1b8c9c094751fea04c409b852d0a163c227fac0f91fe94cce00b93329feb009c0468803217a21cca3f8027096612dc0358067008e029c242848b1fc63fd49f884650bd6177c4cd547fa1623ada400c049100151f601a806f28f71234a3cc05700ed51de48a84f3122151ce02080db28df00841014f878ede1d9c7c39381a0ca39227c3c7670e1e1dbc388877328e601bc386870501b2462c0aa81491fc63c2401780870ffe401440c93811b8e51dc06d80411f0e51bc47388ed03c223e2a3bcf510dce1b7c00e80ad016251dc75b80a723aa0b0c22b838ea8ef059c8d3849b02314e0601a938100e551d613a828303fe3e1a037d06500dd51c6306825280df1d9c387876f0e2201bc72494751b8e009ca398087100642f4a3854758e1e1c44037803501b600742468074a8e704c406c5471878251be06c815501fe3d424bec06d10050f1e0b891a68783087c035406f8ede1d9c0378dc70e1a1dcc7e7821f01f21c4403587f523d6462c7f1802b0dce1b7c8328e49010e04e40448131026e3d4413e83c707820a0c78481031f6225947c380b3045e10dc918447185060232037c7730ede1d9c7e7870f0e1a1c14038806f08e23f8c0838f5120ca3924017813927f6200c43984631306242c279852712f905660ac8094a8db1dd43b985baa8af058406c4b2f965e39dc73d858f1cf92cbe59785930b2e3aba597cea10b223a7a54ec0cd017e008a4fac4e509dd27ce925804508e50ede1e083c7076e2b824f8c9f3076627c41d489f4876727cc1d683b3152129665978a5d0bc22962547c04924da01a24f9c9f3151e0ef454e545186460c84a2b5439a8a250e2a35d43b1c392a9e6d381371ad51cb63b3872c953f056c1fd4a99a8d62a9c54c83a9153d51aea358a9d076a2a42a35c3af077e2a3a400c027100151a65408698a8cf039c0cc546581d203940115463a41e008aa30c02f0111431e02490c7013d517e345847ea8bb2fbc0248b88859f0b3c1698366a8b7056ca2cc76d0a65515e0ad84470eda0fe2a2ac22314f1514e0aa8532a8a30a04a1d544f8b2e1644718544d9d423f5477b88db9032401425588daa8971adc9ed54498b1a4c62951c59b23f11cae980872b101a000c9515319805e4c62077c0ef0045511e2728482a88b0c940ea91f8a887073c01b8202a883174c24150fd88ba43f2a1fc7230e421a6aa0ed41d1c2950f614482871ea950eea1d8f9105063d72a1dc27d04f23da2a1cd4271c52) (ReplayFast.packedGroup 6 0x44dc0a68239095e125c7ed85650e5244ce4b78737131908e620f807500ee502c085820f06cd053603280351b61024e03b940b0471024604c80711f3654fc79d82bd1fc610bc98b8fd502da158c0488e3301263bdc09981ad289a2092049c099262e54fc79d8fd502da024471982bd1fc601c47cd842f012605347dc845704fa25220a6c09301324c5ca9f8f3b1faa05b40488e33057a3f8caa080711f3610bc34e839b029a4e8413c8f73298a212625293f6829b0ad415b826f0c623f82049c099262e54fc79d8fd502da024471982bd1fc6158c0388f9b085e1a7413a9413056a0adc7f080930d7a3f6c13a80711f3654fc79d82bd1fc610bc34e839b052644447b980210392006c016822305f2211442491eb106644b404681e5035e04c489940939c6601c47cd953f1e760af47f1842f1f72115c8948139123a0484484409180e23e6ca9f8f3b057a3f8c21780651b6200cc04880932a7224740a68190a62f01c47cd953f1e760af47f1842f00ca36c434e931722b23f8436b84ad056e4e8413a94f529da38ca98bd53f1e76059c77b80651b62015c246847f262e01c415e80651b621b5c2ff88b1806a01da15ec6c11fc201946d880711f360af415a82b729ed0af615e8fd50ada551215ed53f1e7615840328db1116255043608fe100ca36c4a7f953f1e761a74a9d816d0142204c40888b9111e19fc250853f09be0af2828c2f920a2022aaa2d53b096516fe38485beaa87086c16d554180ca36c425588b0aa7f54ec8b0553d9306299482e807a912b205444a553b80ca12346d8553987d6115a9d0c0a127420bd2458c8b11d4154de01b8333048207f2a8cc2f306e20bd2a51cfb904fa38ca9fac27723794d36016930a83c7142c9fa41598eda111c0ad815880cb54640388f9b20ca38cc34e80651fb6089c0f18fb904fa0bcc17c82b508523f8c36094a283c74d34032807100c6094c0f18f9b1fb654d61138932aa670584297534da69a0ad40388f9b039e0a4c136863129473f8415b93e11d414d36a8c869d00e23e6c8328e3300ca3f6c11382f7084a0bcc13a82791ee64d34750911b0dae1db40b08158a69b419471980711f3654640328fdb044e1a7417982791ee609d49a68fe10c62531477b94a327a63f52a91c7730df5528e7cd8227004e12ac0b88a8ea69b01248328e3300e23e6c0328fdb044e009c986d30d24a501960388f9b0da23f8ca9184291f7210bc79d815b0ae6109435e8fe1269a3a84929880f217a20348f5804920ca38cc013808905ce528c03255238d7a3f840388f9b269a3a8415b95190d3a0bdca9182f4aa371414a8d552380e23e6c8328e3304fa3ee413a9522aa5f142c878c14f21e14d360388f9b20ca38cc34e805d2a5e3dcc110934d20ad54bea978fb9052601743688fe32a3201c47cd869d014e0ad4a9991611e7610bca9182f6aa6754bc7dc82930c0a1834a98c33b03fd54be02e86d11fc654640388f9b20ca38cc34e827d08524d3417a552d86ce47541ca826aaa57088413c82f8aa53182c8e25527a0aa01749a655258852476a9fbc14727ed1fc602587f0aa4701c47cd821f04423dcca90c33b00824542a8fc05d00455466a90951920ca38cc01380711f3621148f581cf011209f47dc8087026209d419d8041040a07f430395250eda548ca8f83fcaa4b449436b55238eda5392a90d51920ca38cc01380711f3621148f581cf011209f47dc8087026209d4421900500c633dc67c84a50a0a142c4e382711faa3bdc1ca8133078e3cec750833b00820b3410281fd2246181c12b838301b214741ff51738ae6070405280f922e5547e1cd8f3b2a3b04cc77b551b8ace1562a8cc84523d601c47cd90651c66009c9858f72aa2f494c15b95148d371a6c88843c789560f1aa8ad3a105e5544e0ae9074aa2300f41558092aa1f083c12b550da17a46521f3c56f0965078ea86807100c651c4a838f7303c638cc0388f9b0052088434e930b20ae200c15a90bd00d2011c02480a71d41078e0388f9b0442054479d893b2a1e01ac3fd884b03c624c421381a51f72057448241e380e23e6c34e842505f209d413b81e3012a3ee41f3892caa1b01c403194712a1a3dcaa87c0ff1e7554360388f9b0442542e2578938a1ff00dc87f48b1891a33dc01a88b0933b267404f5509874209aaa83c60508b5541616593e0a923106c1b3416b809e05ac04e540d809203e40b291a9a4da019a33cc10700f5056619d83fe80e3056403895068a8f260c53288f283471dec4c34071a81a36c402486c31fc212b40ac830105f60ad48d486790daa3f8c3698fdb00e225b4499809f044a2034409880f1ee647ac45c90bd054238cc01380672922187404384a70346151c79d89870ade1dec7ea549192663f6c34e867f0bca54144c141598cf250346d886d51fc61b4c7ed807129220c1c49982251ee654140ac549186163f6ca488932aa0f0b0c75054f3895a05b43bd94f326495416849905903fd46a633c84b29feb005c8d4499d902622e43404973803e161c23f46798daa3f8c3698fdb0e5212bca068db10daa1b4c038867905f60c047f18fdb133a25cc112909320b23fd24b9c98d12ee1e8c3d789a927be269a33cc6c31fc225cc25786d51fc601c4a83830b0e6e54144c6895f1e76157c33c84371faa26a4282937f2199541e3698fdb281a)))) (q (q (ReplayFast.packedGroup 6 0x132ca1245f1a49a459a2f4c0131f7a4194716802b24f617a47e785f104ea022440190bd10e621f48258fcb1f8a163407f91b900d6011c10f848b0c3612c423e87270aba137c27e520980924c927e2c0131f7a419471685f104ea47da2f8c5e91f9e004c7de90651c5a00ac2f88089100621cc85e80131f7a4194716802b01fe1fa4232806b1eda163495d45f18bd23f3c0098fbd20ca38b401582871eda073c2f8858d00824c64232813310f23bc43fe80b32372011c01145f18bd23f3c8328e2d050e3db40e782811f2a004c7de802b0082080411f8fcb209621e43fe92090be119d62c692148bd349ec6758ce92b0a3f2c2f482750cdb18ac33186650e1a166c95745e9a4f6004c7de90651c5a00ac044880310e617a43364237814e02a4187831100b2105411b466d80263ef4015862b24fd17a6abd8f6d00263ef401590651c5a02243ff885b200a201c42595851f9649ec2f4807f08ba18ac1488f950442494c74d848b00ba129c258847d0a02157426f85451f8a12a43f2853d0cda19d4179527d854618ac93e5587829244d2ac2c0131f7a4194716957b1eda4bbc95a8f9524723a6aabdc62b24f633ac67482970cc6199438685a3255d49ee0098fbd20ca38b434e957b0d8e1b3c7e58f9525de3db493d905504ea18ac0e78271211a106496084a6aaf73f3c8328e2d00263ef4015957b01121ffc2f4861f00fe1174ac285010a0a1f942548fc4ab0b419471680131f7a3f3cabd9425099617a401580890c3e1a7440388ad0c921d5440190bd0a6214ac257894b01fe46e425388f3008e0984063557b8bd2187c34e80131f7a41947168ceb19d20a041438f951eda1b4c7e5931b2096163c098813310ee3bc445693cb0166191496987550a62134c26d91a48bd3419471680131f7a3f442f486bd0d721b0c7e58fcf1f2a55ae14088988bd33f440098fbd20ca38b4015957b1f9e1894ab585e910f2202404381331de2560e28584a68bd355ec7e7862500263ef48328e2d005611942c686630cc209d40448803217a03fc035806f09161cbc25393d31f9614647e285eb0bd215845a2556b9fa255ec7e7862500263ef48328e2d0056561443c84652b0616347e5866304ea0224ab58802ab0b55ec7e784b100263ef48328e2d00562024044827527b6146481e55838c4a004c7de90651c5a00ac23292830b1a3db4331928f04ea3e540449581844e5436a868802aaf755ec0098fbd20ca38b43f48f6d27ce3e54140910b1132200c7e5956ba17a55aca738e9aaaf7004c7de90651c5a1fa47b693e71f2a0a0444c848b1f9555ae00994871f794ca6024932923714e0e11393832095408635c8fd08be34c7474d40138be200fc00990211f295546242905e8b5b1c243974013802617c401f8ceb19d21214a52905f09661c4caa8401380263f2c113957b05ba17c4ab580630dae16b489f8f6caaff09d483845ad85ba075c2cec253127d004e2f8803f092216c482f846d1eda16342d6859d2afa3f44ab58fcf005208840098ceb19d2129c31a88d88027187c13d8ceb19d2140425f86fb0a1e14544428fc51de222a445684a9010620d440b801303d155f6248902caaf755ac7e7869d0d5a3f2caabc49109695546268851722ed4f5e2c68884a41301741618023015609b413580b30c6a0e922d8c4910b611afe31886bf209916c62d891e48be338b42f884852ad612d436993d71f2a55f4aa885ff0bea47947b682b32aad17c6242956b1f9e009c7e592091eda4794022858d08da55ec25a95790d3a3e5411394bf100e1fac2f8957caaf712147e592091eda011423691e50b721694abd957d88f6506c25e94c109c955ee6758ce90bae0184926847d09821bec9bf90caaaf31b0c25a5209aad63f3c1129208aaef163423550818a224202abac4910b5211baab9c62b04d955c624284b4aadf010ca52556d8d9e12d2ab5d18b2ad633ac67485b30b424b6aab5c507207d55a601c848908d949d624284b0824b049493a5035a06a1192ab3c5010945559630f8fceaac702cc097556189560272aafc4cb244d49fe93f8662a7074e0c43c555d82a238b2aadc5670961556636984b8a4131644143802d0112201c45692091fa24f3630f869f0c8d48269e68287005a0224403880310e642f4425800d03ae18dc0429209056655640348daaaab34a0c7de86c3092612d29bcc803217a4e3a904c631039248241368f95056a4de2aabc2211255555624892ceaaa714048925551850209e47e792c51ed9553e13c808c8efb01448898239226d0cb620587410726217c3be4195865a065441e554d8166049aaa5c13d02e64452926c061249955262bb84b6aa8f1a4425353e7858a4f9aaa2d00101151c6637e85ed0e310cbe380832e90d70dd437e83af0e7610c4435875a865b1bfc196554186f654fe3888342aa771f441c39026a9ff08f410054f78e0a1cba0dec1bd062953b6210878a918b222c462499d895a26729e7c02f279e231c9bb544d8a6216342658466a8171db4297477f8e821dfa921c0270092490c034470b891640321c0c70b070104663e3811887030e0439a531787021c2c1a150c190c22012854c6c327c91f1e24d809c857b1dac332414d8eea1992048c15b215101c61c387c72181019667b8cf900e23e6c0328db12a7e3cec15e8fe3085e024475080512226) (q (ReplayFast.packedGroup 6 0x198a96fc0370c5623240e794d1017208041d194dea58f164c64e52b78916535a93fd2e3184932760178283193a022291fc49729ad437e40e8c5da5c630c25cac0e7032d2076017845d01020c7c18d831d18ba437c09b935719a205c4281811f103a1f9c024900f172944562b79038a1d7123425a50df863e0c6c9fd87ff10320474280903ea04711749974c5d863e0c6c7e78c5d02ce4fec80ad0a7022d31769fd87ff11b631727e7c133026e31327e5c7690a5d3ef628581430a5d3e563aa85309edb10bc17a4c5da6ae3172716c62b1a4b1dd43334d098d4619fa67dd30b04f23276403883903d50e5e02492c6842b1234ab6417381660e5c221813d27ee0e6c14684a52a9a09c41fa826f02e6007c00d8335042931c6040831f063a01249298be38fce203a5dbc27d1c592dbe38a85ba8f8f0b141884697858a536224fc31f063a00bc9d893fa851f1a5c34a41bd806e53fa03ec49700fa1b4c12581bd097105e624f8be301020c7c18d831d1de233ec22e802f02f24fec3ff88190fc601245db848d051e30ec08b81671a490a3e7788cfb08ba127c5f1802f01020c7c18e817927f61ffc3f1804700922edc0a4848d29f62dbc18b821682f3127c5f18ef119f600bc22e828f01020c7c18e81311eda1f8c3f387ff101e02243e38c3b1f2a059404e84ab1a1205e4638813919c6159c64e4f958f8e30ec059813114c51f1e24f8be31de233ec017845d01020c7c18e8f6d0fce207440787e310de1ffc0998c710ae61f1c0b88d090a0a21823e3c31f06361f1c08f4f6d8262127c5f18b6f062e011c0248bb7091a53ec10b8c3b026634968b08c70842f11f401a80b30a16298c096802301e6106c4b9821710da0d9a64ec50b0a5e1dd4692852d16de0c5c1438c9d298a18cc1cd936f098204b279ac57f0bf23ff2778c4d92add34662b5852c99870104a7541eb863a0c6401681ea90c3489ca5a93fa906f1b2c332449f851e4ee224ac03f012d0a3e040849f198612545db8049051e09d418f831d0632009c04488070ffe20e43f1845d19f60a2c64e81eb0b1a462a418c14922290a3e1478be2892b127c66184950516327224ac49f198620c424f8cc3051e2f8c0168275063a0c6441b8807107212540f54837893e330c1478be3005a4ada41ac493247d20c61488d24893f09d47788295193a3cd45db849f0062450467d449f9de20a746928295193a09d414c8ce31e6a2edc24a803301020c7c18d831d0632127c0f58831106e1f8c4308047240a31c421383cd026204d461d850b26e112562c685970b2233ec24a8d18893f0c7418c845d093e33ec244923f0b1a07ac41a88a90c8e1a74ab84f35809200a411090151ed93bc613a808117c63bc45db80491e6a201c8854f35804e09d441c8f6d193a0a5c6928f35297e11744018cfb217a01148798227293a34627b6c31d0632437a778cbe304ea2dbc18b8ef1193a0a4c14b8ce31a4a015c2468f6d19f600bca5f880710c638b47ca8c709c5b0c6c18c81391c593db6246805708fa23242628037294a48fc0fb924b21d64dfc0754f35863e0c749d894be9de300b418e8319091a3bc401c8cfb0112201c41c81eb2046165c68c94d71a493bc62468057005a0c7418c8089100e20e40f581e50b1a087c111923f00f2346467d85971a4a18ac36393d50cc2186c3e7c7cf216538b621383cc9b5709ec9ae4ceb8a16053c298439782820e5a11cc28d072a0b0413540938c560e541374013802636ac04991411f79024e8328e2d002636ac675802f21423cd493f82390126021c0988133006a3bc4059850b025204b420d8ce9032e0d4407380f100f24bfc9764ce98ace2302049c80310e64194716802f01263f2c232858f1f9e4d5c93f80131b56015c23e8ce91eda33ac86588c899d3200c43990651c5a00bc04992831f9508e60098dab00a249fc6748ceb222644dc01a8238a4ff004c2468daaa297159c25b50a1802636ac807c0571fa312347cac03522953a6e01b900e8127004c6d5849719d633a401a8f951d3601448899137083e024a7cad27f21423e540098dab092e419471690d51f7a00bc04488071172015c9f4847f1fa2171c25682b725be1a7436395650cfd4b7e0098dab2577125c25a527fa1423e548328e2d002636ac13a828104f23f3c7b69221806e09140e785ab040142860098dab1163092c24b8057116117a614e94f4802717a479a955d0bd23cd42b98012a04321bc43c90050ffa4ffa009d22100263ef485090211eda12dc36386cf1f964bbc7ca51738d8e12da850c5e902aa3cd2810d2210bd23cd40318ceb19d24084299852d0ec21dbc252850723f2537c0e8858b27ca010436386cf0cba4282810d2210bd23cd40098fbd005633ac67484cb09a6136c913942525e621e413a87fd20423a6c8b984b702fe05ec36386b909ca01749f08483094e416c96f502190e2488402485e91e6a004c7de802b242212b481084b6a443004c7de85e91e6a00ac7e787e91eda49fc09892bb2b0a132c9109226ab0b0104299852d0a121ddc386871101b2037407c8021040a080c13a821f2af725f40445221a84a21c41408f9527ce48847e88e9b095a51de0249210a57717a42b98f34a4ff004c7de85e91e6a117445085730bd23cd426581550a6614b428487770e0a51da93dc0bd0045459e28c84a69f8b) (ReplayFast.packedGroup 6 0xcec8f981ff01f20f025b2c1ff27da0bfc05349ab84764e5a362c50302d2046a1e7c62b058609ba1a3c32106460ff218dc327064604b218cc0ed01ce506218bc58d256107ae2b99038823b18ac3304117822e04740f58573068e2fc44d58bf504fa2d9418b802f0c560224403880310c621cc18c86670b1a1b142338bed099616d42d194b886330c6c18c87550ed20f3c2148c169357045c1a381eb023a2fc45b28317063a0c64017877502b615cc2978533094a132ca6a866717da163413c903708cd1f9e2b383d18a0a54ca1e6c08d21820f320bfc14302ea477c531411f839e49e208ec347063e0c74017845d00fe045c08e857327ca4ab408f858d07a21964362931908ca04c443788790a5e20643f188090a0e142402380891356029413e817e823f045c9f286b90d960d1c08e92ad063e0c6c017811f275e02940b2817502fa1e2c3f38b6904fa04dc80a808896d33344a458ce325be42823f3cc31187a30ec61a827d25bd0f462c686c5063e0c5c18e802f08ba01fc0ba80a5003a011c3f3849f100604c40448129024e09f4289875316da537c63f411f823a0c7c18e802f08ba01fc00b801f008e01643f38803011209f4a1e411d822e0d1c18f831b063a00bc22e807f0ae61dd40ad85330a5e132c25f84a50a02142c2848463284a199c43788190fc6011c0528165023e30ac13c89aa822f045c1e8811d0b1a4c642c6802f1f9e2da4a4e8c4c823b0f4408b831b063200bc95386cb188e021c4038863023a09f45db83cd085231da08ec02f010e1ffc40c831f063618ac25385010a1604746184c47822e3f3c9c581171f9e2da609c8c5c87a3045c1a3802f1946311c09c8087100e218c315944906360c6433186670d961d541e88cc8822f0d1c716858d265e045c98c4b678a02058429841178b1a1dd436294c5022e168c2da831716ce04cc5b48c8c96cf168c2da831716ce32368fc903e822f00bc61f8c250266045c04381691006323443985670a0a42e4233532f8b1a311c99794c58a164fdaa5ac0b3028e010419d80dca93b09f497b532fa65e30aa93cc27124f209b20bfc31f063605940bf811f0a063342a45c2790c5631fc333908d16f21d8493c545b840a2ef4333543d96da0c5c9a68c7f287a4232956c31f063600bc65192ad185604dc04387ff103204742819357195d4ab6087850b255950f6102833723a9507e0c38830a207010488153dd899603629d8c62b0ccd4ab69568c2aa74b010419d948a97d7010410243478d9e48e40f5834717ea18ac331858d263204e49f28bea82ef05dc9269230822f0c7c18d802f0266526408b5397866607fa1a1c71506854dc637086ef0b814a568699294a6db1c94079836682430fdc09083fea6bb1dac9ec46138e46184a1e8c42b07a14cbe0999318a60f1f8c3f952e58c5609c45bc92e4a43f12a490f52ff82724c6296fc77b12b140d60189034a58f12ac9cb528b80824bfa435c7a910d50ede25594da87670edc1d95283850e4e9293fc02b2371234635188d0a037125c80d419586de065238cc7a50e31488601394c8a39b0a24a0f50df850250f286bc6d523f9432e0189282a03b00a494140af863e02ba0e5c31d0395400e14b922099f7125c80e40938536024a64ec03729c51dfe205877e8b93177c2e44c7b8526531259cc709167131c62ba945a98230a2c8e64bbd87ba4f725c7c3e92a812de631594d096c700fc236486d8c664c1a316c62d21ad207639290ca82f305e460841eb83d600bc22e83170c560a6c40e8b790eea199c332858d10da1b1435c8179207e31c4283850916c6537c5c3486d88ba020418f831d10da2e3a5bcc1eb16d70a6c1a3c62b068d21b6024936c903b20740f5829b0eea21b24d5c317184a2d9ca6f486d8c56199c43694fd20b6161c136486d8d72199240ec1eb05361b6e31587750d8e199236cd003023d1b160178cfa868f1dd43678664868b26a44bd87a9135508b6221831483d707ac64e90df103a00bc22e8081063e0c74116827d068d08b69718c2a83d707ac64e90df103a18dc03186c504ea0a5c1a2802f0112201c4318839176e08b49638c7a8d8b07ac64e90df103a00bc04c86c50db609f4044880710c62edc80788c9039e4234315831716d21b6460e46db9192073c846862b062e30ac5b586d98a164b7c05b903d0462533a362c1eb0c56327486f881d26ba0d1699792c724fd07ae40e802f08ba020418f831d068a07ac13a834781121ffc3f1804925c62de20f5c62b193a02640f585ab211a073ca68928b08320b6c119921483d70d143158c9d21be2074017845d01020c7c18e93710112201c3ff884b10721f8c0248b8f16f22e1c28581eb207a16340bc8663056e1a7436282f508522ef21a2c0630bb2327486f881d0c6e00bc22e8081063e0c7418c93b104ea0a5c04488070ffe20e443187e3008e21b4116c3450db60d1c36c831b063a0c6409c8bb707aa0f3463d842b03ca08b43ac53b1a44218ac64e90df103a00bc22e8081063e0c7418c935d26e2022440387ff10721f8c023886d891e00d4436938b02aa041c03c92ed043e02cc0f28c24a7174b8c60e537184fa0a0c63d535d86360c6409c93fb100e20e44318bb718f60a0c0f5938b07a932761488c9d279640fa997d00f18c14c2e02b848d1d35327640e927f0c56437c64e858d0d9e))) (q (ReplayFast.packedGroup 6 0x117c22d8287051218ec7b390a10b1e1aac641516d8ae645b2641c02f08ca21e43fe88711902320c98c897f132a04c425786c32c4a3dac95084ad28ee361231dc02f0c76119443c87fd02a6110c14382750c6e117c22d897f12e25894b38869d062a0c4453389970f663e0c162869f1f1159c631b845f08b625fc2578994acdf087c919562592e2071c4c480f9020e42c45328d910f8f1ed44cb463b82a6110c14382750b1e18ecb1284ad1f021b0c3e35625850e323c649802f00fe11742b9966d243a132cb128d8aacdb15cc296921d0a02362c4179476acd7591431b845f165e47dcb368443005e18dc22f9645165e119443b88ad08b658bcb35566d8c6e117cb228b2f2cd159ae1438e7b1d021aac4bf8971132a12bc36189891cfe1ebc30f86449ceb0a1c73a56698fd247dc73ac2891ce9599e19d95a4accb008400d80dcacc71fd440693feacc308fca1e565fa7324842b2ed361243d596e190832307e9230e373873311855966145830ea623122c9885657892e19e2b2ac02f00fe1174350861f0c924384454813110e61d3c9e355a5ab4a330ab29c28b04e159462b784b6ac9f15bc25c564d8b2e5594823564b805e4392b24c28b1fe9591e3509592ac8b1b4cb21c48b096959062c6922ca7171a849c5563f8b2e47dab1ed10b23da42c2b1dc1c72a7614ca0bbc50b29de05dab1cc0e1221505de0aa80410a1649440598176ac6f1d5c09b90e0ac4f110cb1356358b1a4bda74dc0571d351c8638f87210fbd58ce14f953081c312b402487ff1006401485e809d013e03840335631838e039c0e2562f8daa5522afac2752be958ae36a962aac5b187c34f906e986b0a7c61a562b8aee12e2b14c23f23ee163490ac1cf05164852a3cc48f28f1589e14f83148c37230c386861aac4b408423156238b5e1c440ff55f790e257dab10d43d1d31230e30d86190afe170a206c165056a50ca070c0e1081a0ae446146bf8b9e1afab0fd1eb10e22182b0ec48b0971235e2b888d6ac3704cc0b49144ac3300bc295852f099604c446356178da247f2b0ac71b0e3a19eab09c50b029e14bab08c0350ef9583e60b805d006a438c3be51f3867647cab06c051201545ee2b8917aa54f052495351b784e645748db53498ace4d22b05c13328915826046858d25e944ae540912aac0f08844be934cac0b12a40a5535189ce4d42b01c245006e123c46480bd00f1580627a9424abff0a048fb55fd826606aaafdc0b101b957e631095caabef1194afac58d274915ae2b59120abe7058429955f1a98a3b52af7c13702663cc2a2cc16128b157b630f869f2091566e058959aabd72214af4c8af101252faaf3d1fb16b5526609994992bbd579645788092699578e0e88022abc3158c21781ae9edb1abc7b655df82664d02829d053297d577688d8d82abb704cc98d43c18b1a0f02aecc15b0a65188e9778dbe8c43188431155d78c6a09b2aeac37b06cd574e4389046aba316348fb55cf86460c94888500b806e402aae6c61f2b9712a45b455bf8c3e56faae4c4a92559571e25492d0ab8b31ec1cd8141094a04aaae1c61f2491570619b80d8ab7f2da443755bd84fe4122addca81225156e63e2908eab6f0ffc12d83f8ab6b1db43f055b3841e0942ad8c00b237156be232906b0c9556b60588022ab571d5429955a982ca20c2ad3c6af0eae1ee2ad2c02128314e3e01590470b2e09ec1108879206a1ff49c755a392ea2694ad0c4170f1506160208184ab3f1dec59a559d8baa120aacdc0b30325276640e80dd01ae0dfc4ec458b83a2162aaccc21f23294e76282939cab2f059408d5595885e1dec3dc55938c3e1922ac8c20300420372ac7c0dd00420812a39c33728e556362c6934a9093212463d558b8c3e1a8ca7f5585884e04d42f884f5035152e604195848217042ca5c55898182008aac2c50325ae052aab2c8772ac722b4326555d8b2e163c78a55418b2e4e2aa7fc0310b2e09ec93b54eb86420c9410154e38c3a1922a6dc321064a1b9c37b85bb0405534601a81050162035aa67c35b032509060589418846309041188366a993136c37d54c3828e04b2a5cc337283146f613f91bca87b073ca1e549d804602c48ea548b820a02c407b412381da048aa1ec293198550860b485f0a78b058429653af8526446a9cbd1fb10614e2e30f9276a36300dc12091b0a70f531c17a534b85264e92997c33b28ad17c609a917085b30b645ad4185829220c405980dd030606142f852df903a008a968c61f0d464f12432c865115d4b2607380b714c54ab622e9386a28b10bc2b181ac8467073c8a242078466081a953c50b0a6145161cd829304d5052e0b485030a7d025e14c839b029650848a28096a48f1dec58c51f38166051ca0c51df911e14fa5b4c08316d143062889562a17316bc37d50378b2e09ec3235015a6de129a7e7c81d1191048e20d8123032538b621782f899c719fc43d88a499a304e40d64cc98a164d2a63fc42b03590b26028803721c507ee16480a9082a0c420f9c1fb03e531de00c92c898bb0c841928204988f08ec19b81fe987b011c9238ff4831701640c54c3b95722a343388ab2986b0cec0a98c3188860ffa615c4a50cc9305e391872517eb01742414bf18cd2530c33348c7811a231c2314bed854e1dd43344bb78c564b425b6c2a702992da628187e48783) (q (ReplayFast.packedGroup 6 0x3bac7df93cb19d2332233ace95298a396224dc2750da608fc85f823f039e09d424d86752631126e11f8237051209d40bc81310266126c612c049026604c40e793e7005e0104661922d0b1a11944378879200a1ff499290b1033a469ca1984ad056a339c7778fc304d614462858ce8893708fc0e780411986394c5fc93cb081302cc114c8311992008c20d80f119d2065a07ed239046e0a2413a87e905ba00bc07e8f671cf630947c082c50c6253641378ed30722449409981670a02525a08dc5672c3903f6369823705121fa416e8e75184a03f435f8f6a81fb0b7411b8c25009209d43f4802f2ac6490c04387ff1006401440c90bd264a42c407e811b185253649fb82c50a223dea08dd35f02ce126c08d943304121024114556382665314614c6bf1dad309614487e9005e187c256849f02663094766883102ca552a24fc61f00921fa4017807f08ba127c04393190c7e558a612c133095a00bca628c2518520384017807f08ba3094614966310e220bc28088610ace3b44ad7c16d2a9703fc6414e758fd239d472793190c7e122c0b08a08a37746ec0434e4f826653147274237851209d40bc8637046e56bcafa8c632a963cbaafac6d3047e42faad7c237051209d43f48179005e56bc6328c611e5e39ac9f38f4b095a57dcb3155af82f21fa41448237047e4082ab1c807117203842569614a043010401793e7245a50f42c68e651e6631346288465095a408211bc2750fd205e478a8c41188a1b4cab18e61058608daab1c1790fd23c54ab195658d7e3c62ab1c04902f20a243f48f0f188630fc16e802f00fe117430f80e1095a598c438882f0a024fdc75d92c710c2159c789554b858648d431986dea24f0b14893552d80820cecb198cc30042074483d80dc8dbf073c22f804126960ceca1e858d20f616ec117823b26321b7ca9681312bf54cf6a2c8f82824701041459235039e09ac916943d03fa18d420d91c3024607cc19b81832679540e1cf86faa9b34fdc25294d8a9c34254043535b82f21fa46b84ff585160b0c7fa80a6a5d30a2411f943d1ae9485611f9214a4a31e440ca4455839e0104a1e81fd066e1152922c75708560f5a918c779238a1e743d1898ca3530c8c1928272a2df187c2c7869f24ed0c4622786d5062145b63aa9618a1a31d5cb2349ab853e26aa85fc2c3061d05e691c817899af442c30f8cd69fef173c933941b0d2a0a3c27286f10f11348e25587e49a3f0b14146830c9a3b558c4034cd78b2e4342618c3dd04e11d162e6886c8e1f08f4a81463baaca119231cc1cf279615ccb39852d0e1e1ddc3a287492ca510de070808684832ec45d68366837b110c2b981c507f6584c20d81bc837f4c9c2718482837b15ccb1881c5218606620bcc63b2c8a58bc0bc81bf11324f9c8fb824103ae0b74017858d037a3fdc68f8d232c72370c11e964925d106f62c6802f00fe11740de87550c721d5c7e484ad02aa15ccb3994530a02132c9ad84a2837b01040e7828b005e08040de821f086e42fc6e04437895a15ccb2a4241aba20a7c9d241bf82f218ecb17802f037e09042c7846510ee22b4af693e7086d11263aa9672886f3a648d48eb8848306fc0bc863b2c8a58bc7598e9504824f9c75842418eae301c602802f0c3e1a84b1b90e11cb204c40bb41bf82f218ecb22802f074e110c14f8153067630c41fa87552c4a163cad7861f048105e631d96452c5e09d4144966b02f2428466b93e7037d103690d9244837f06fc2068449086e00bc2c7846510ee22b4437804100fe117468e916d19ca339c6d48107047a495a8b6d6210eaa45b268ec437005e163c23288790ffa21c4020863708be0124879821f1a3a339467381cf03fa08041a085bb0dde160493c92350166552c15f92309a3b01242568573242106fe017858f08ca21e43fe886f10ee22b422e840d200a01fc0df8d1d22da36a4a708107047a071c257807aa2db187c25687e50a0259ca68ec7552c4215cc90e8da899af0a24017807f08ba073c9f38fc90c3e12b43508cd70b1a119443b886f115a1f9432285010eaa45b266bccd719b609d402081d700fe06f41008da5043e598c9218a8f105e0594089850124a23baa0bcd66b0c7658bc0bc93e70b1e09d419d815318621d54017846510ee22b4b1088790ffa21bc80287eb088606fc8b78dc90d5634728b7c041020e08f48b792449a3b59bca1e41798c764f9c01796450c7659acafa846510ee22b4438844304ea054c19d83f5064630c43aa81d70c6e117c0bc86450d3a589c188822f08324d2c38685bb0dd615cc89190f682f3127430f8d1d02f2598cb38566b851218ecb22802f2c4a163c2328877115a59ac9f38e992c421d549e5916cace715cc297566b805e591431d82892c4a163c2328877115a09d42218153067630c41fa87552c4209069f38240ac43187c34f864484830c8c19d81532c42305411d822f072a0902b12cc05180e3a540e7943d02a60cec11c823b045e0906891824106cd46a635587570c991036098931a837f012485890f301f2087c0df840d0615320e02491a88c7758bcb22966b0c76320c8fb802f0b2e163c7c18f6701121d5c40388ad2c8e5892641c63b190647dab38cdc1020e59b62b981c69907054c221863b005e01fc22e85970b1e50942658c832c4b42a47c04c838c3e12b4b36463b8c6e) (ReplayFast.packedGroup 6 0x18c482643ef891a25fa1d1c07b09720e8c17ec7cf0c3508a6050811502f2028413a82870452117c17e83d502c2123448543d58266531476942fd84ea18dc369849704960c5421e844505fa0e8e4c0864113090bf6813861a845300d408a8f15188a3104369824b19f6406c18a8239087a483a08ac23d2879028605088992472045207ec319021902860b580fd0c6e117c11480a084671194231858d09960aea114c2c30516073c4e380a9014e09ac319801700b6016420d823304523fd40fe86d316dd08ce11d823f048108a6161965883c7053c0f1411989964d2208ac16b0082045414480a101fa05e408c8b99039e4f2c98d8131026610246b14119822a028498d813302d603f4a628b7b16fa08ca08ac28901fa05e46ba817901fa05ac5c08b850465028607e80a1045235540bc80fd1af605ac8fb858d284a132c15d8da50272010401780890ffe2064802880710c622b403f845d27ce0a2c0e793cb1b82081430f84ad21a20ca43f28dc30ae258642968755029203041ea8d69022a008c0b3804702310aee020829f06760584ac74229814208a215cc32907a908a6b14816a814305ac07e8289014208a45d68bb104663692114c17901fa05ac13a82890da608fc1869235094a0aec0e7826b02621044a1e8455173215c446040a185720ad4144816b01fa4f9c15f82c1045235546d28dc105fa187c256828901fa36945d88bad02d600bc0439319100e1ffc2c6863f117240144d5867f014209042e3816d037e36da17ec133298a35a2114c16b047e0b0413a80fd02f208a415dd219263108a611f828904ea04c4099822917322e5c9e58d6320fe332490b80b319d20e8c2d7859f032e1bec0799320857303f40bc8d7b02f203f4974816a845308fca90416ba4720ae40b58229263505ae17e82b902d603f40178229011a200c43990471b160aec35f83ee857703f4017808d100621cc8238d8b100e22b41f98d8521a20aea1f9c0fd005e02344018873208e362c3698465074e0a3424589f7156630ec31e86a1156e36441f987bf1526065455a42fd81fa0bf416283ef8fd2363a17ec2b902d603f40178229011a201c3ff88031172401443990471b16352c17e86a10577122c8bd8d90845303f40bc81390fd208a46c242b981fa4d6a0b5c0fd02f200bc13a82870512362c6b88b8b170e36146a586d30452021c98c88070ffe18fc32188b9200a0bf42458a0916660f8c13786311b1e12b40b58a0916662b741f983ef05720aec5788b051ff60da442742fd856a0b146c7861f095a19fc04f85c70916011c23f42299ae204cca628d5e81fb03f491c82288467073c11c943d045e073c020943d04760d9c99395ac8453412c43c87fd10de163c2ec81790c6e117c98d8899026209d41448859046604cc114804921e6087c612422998522fe472980410166073c285822884670bf42ec858f209621bc43c87fd2636226413a828910b204c48028877115a05e431b807f08be1174119804921e6087c72793e7246a3ccc25286332c4212b485f8755013a3afc0b2812918ee41ec2984e4fa09621e43fe804921e6087c44c8275263604c42ec863708be54b2119c1311cca4f9c91a82331cde18742528e4d2c42572c3aa8e690ace14ba17ec58f209621bc43c87fd2636226413a828910b204c480281790c6e00bc15a82fd0266026c7278bf91ca601040e782c10166142c664883119d249bc0cb4e4f8bb2117c614d5992a590bf62c7904b10de21e43fe931b113209d414488590262401443b88ad02f2117c15a85d90c6e0bf402490a521e612b410f952d27ce3cca17ec5d90c6e3994a96833b27ce0bf473783ff0eaa588242cc7e9200a05e422e8c2910b2521c727485982623984787804921e6087ca7c807f1d7642fc78c86c31a3e18c4893844527a6216413750bfa00a187c256809d02261f92614c7e902f200bc15a8c291c9e026e02490b1033a026a727c7e91c9e59a2614c2b51cc2429416284ad1e31048e02094eb003e01648b440fd9852048c01780fd0112200c85e91f70b1a42fc023901ea17f43cc10f8ff4985303f40918c29217e00bc0448803217a47dc2c68041274b46548fac21f245942fe01787e902f20b746328c611cd658e49f38f4a9ceb02ccac34c29824603f4b14487d8c7a2612091c02f01fa02243f4812310fa48e473d487d8fd205e478a861390060c4e85e9486824700bc07e8089100642f4a1284cb23ee16343f481790da6048c16180a70152007400b804700b601648798067043e03e4189841524fe184a36fc3212ba9184e3698613188247d41b3412381fa1fa4091802f0112200c85e91f70b1a122c36f959929251b7e01780891006122c36987270dbe011c23e84df10fa03fc27e855d09611b7e01780891006127e85e927e89370b14888412382f20b740178c3f18863984b1c956481fb048c07e4237805e58cc19d8cc30b1a0084232941910f203e43fe90b0824708dc144827502f218dc017849b093e0b0c0538123010e4c64401858d217a30f2091c13102660b0c05481cf04d60c8c91a8633094a029c02d86df19ba3bac67493970476048a24fc49b27ce0a2413a82dd18524c642c68e752486127c10f943d1f9139d69d28e949853126c11b828904ea04cc33a8049026604c40178c25043e01a41db87f510e211942c693a519ba))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c1d38275014204c4123830d047e09d41868041014200bc9f3922d0b1a11944378879200a1ff40ed8c6d18d235f47a783a3895a4ffa186c0a127ca3c5a123c6d31cda39f411f81dba75a18e20ced4490e1d04560508e7d0137010411f96412631005600a811503b61b3c04d8e95048e369455b803519b23374099819d1dd6011c6648831083612349fc424799b609d408b802f05ba01240ce9319248616340ef9291086e3f220ceccdd0d9e00bc09881331dd633242858bb719d216347df846521564c9204dc1db0136125cab6409b83b6045400a809b01c71b3c55b409b826204cc123927d04ea1b3c017862b176e19942c6859b0b4e11944378879200a1ff404d8b971732323204dc1312162026c07c819d056a038cab98b8f0042006c06a424783362fe47298cc91062142c20d8ce9032e03cc078848b08f9076e08a801504ea02846708e9719be3f1c36981db1b4e092c12341db805e01248dd8ce1026204cc7768cc91062142c0b28ce901fe3f04090c4ab1905045622f812103b61b3c55b88b10d9e04c408a867483b7048400a827503b508de098944883b7028422f81db046e26120edc24b0da6125c67d83150c32330c219843d088a230c3204121802a076c18686cf07462adc13a802f08be04c4099867506761fb443c87fd097604846b447ed88ca16345f6467584ea19d23b8c39b0cca1dc497246758eea2fb45b68c2b0c4e4c7c2e043a3861a1b3c0ed80150cea2ada186c1db002a02840178dbf1d5e0c3410f83b7253a490c7f387f5026204cc4388f0308c6142c2b3923a861b028418692432632077c2c696331efd0c3605082378266531478141db815e076c10f86d3002a02840178237061a216404387ff298a35ac46d811b1b710c3600a81db043e08dc050830c846f02840178d571042543404341db815e005413a80a103b60e8c020833b0c36330cb1980210b0616342d79319026204cc11b80dd1ad62ed4269950319910e8e00a80a10746363442c931903be21640b0848b13d50e8e050801503b60c36024802f02c25314186813323750c3602491b90fea1fcc438900508c64c942658eff045b159c8f141db814200bc6ab88212632021c2c688032c6642f473e81df2329005613a80a108be00540ed822d1e5e314c627824b0da6091e24b830f062a104c320422d806a09d4083807d1f8e337466c86cf135608f4123862b176e19949b8870d0b820d0c0ea9279016604f406a41db802a0284017822d043e076c6ba8e651e5e3cc402486d3152601a217ec573097108b600a8275014200bc16e81db1aea39947988c4d18a208b409893192486021c2c681df01c24a44799422d802a3994797822d03ae408211ac871074508b60508f310da601246278c5304ea00bc22e807f1e1e18ac5db86650b1a166c2d38465263221bc43c90050ffa4a7485881d901f21f8c05693571e5a12ac85282fd013a0ad475f8165061a55cc969907f171e411406d41db814259140f58fc6802b028422f801503b6054c11641db83b6091c11e88b1006a09d46318c671e921b3c3158bb70cca1c342e092e503aa0e5490795ad046908b608384432cd9076e01a947a802b591400a813102a635ec73592432632087c2c681df2c663c5200acb6b002905ce232858d176d0056b2282750142117c6df8eaf002a490c98c821f03be54b47bf401581423d24017807f02e6087c94e87f510e21194231858d09960aec8548f7f1fe6076c256801482e7028468b8275005e117c03f952d045a3dfc3618ff3095a05cc78182fd8092117417e846510de21e480287fd013a4a7408881d90fd90bf60ef81db05f92adea248bb695271fd49738bb687bb0f7406e4a098582024a4fbc10524ad26ae039921b062904868f988310eea112c0904675826619d243ec7fd2371216609994c51ad5208609994c51cb512ee0178237043e4a72057c6c90c562db200ac45d009202bc03487f510e2005425d84628f9f326c64b80e11b19038e024943300d20ad410f830c815f012403487f5002a2a3c17e80e3027602bc4104643895a140c0b8940885fb0124547806902224c1a114c77517e1028611484fb014108a63218899014208a417e885884531f3c17e822910fa04e417e80a1130b00d402b848d29fa01d4abc890b0b0e031a43ec7e91ecd1f3e32180a105fa08a40bc87cf05fa028442cc2290c6e117c427c28b109d1f3e6338f2f005e557423288791012023409881371d86142c4188cc9016600d420d8ce9032e0d4408292ec8c87028411482fd0c861f3c13a863708be213e11e80370c361c3c0e781fd23621c542dd86eb0dde160493c826d01660b04a3147cf8b1e18dc22f845b07dd190e050822905fa0a1c144930b1ecd190601a8077266a01ea21cc61b061e0c54209843928f918fe20d819685fb18fc05082fd006e092cb2091f68c7f028417e8037049609d430d86d3092e33ec80d830f062a18648d88413241d0e8e23284630b1a132c95542fd8142125c36983a30142092c31b845f05f90e8e050824b0c6e117c3698497074518f614f802f08be54b4b1981312c1108a60508229051a12344a542fd897201ec17e863c8c331c8c38f86188c7b47dc43e89808c370c8419281fc88ab061c0524229814204541144409858210cc18542298452176431b845f08b602842c783ee87e7) (q (ReplayFast.packedGroup 6 0x118c098843c8ee322e433d470f81ce064a31ec7490c79036e2e087150e26036a31ecbbd23860f8c06a44c98eea584a1e9c76d2c250f063b29522876f0cec1fa42b989a602d406b411586760452119ca5916622cb42f28a5a822b0104119407b80f6045407e42358856467207ec23501fa01ec00a83c1008200bc044880310e611942c6880710c6509426580a107a613246d38d7d076e18f46b581490166332495380dd07221d5415c463d81121ffc80288db02ce36e42b385050a5a01040e793e7051637149c284ad21f51326020802f0112200c43984650b1a42f48fa929c897757bc77681391d890f4ea1284cb014200bc9f281550ae6092c36a852d0a66142c28385090eee1c1438880d901f20924b1e8aa727010f060178089100621cc86590bd23d602846c687711e2e01240aa8573215248442568f84861f10ac1e94235802a176422f802f00f60c3c044880310e608d4232430f802a176422f80a1061e03f474b8e6d02724c6459780410b1a01ec0178089100642f49d28d56861f12ec07e830e8613118c15dc4cb049505de0aa817681fb01ec00a85d9057613241e082bb053e00542ec80fd07820aec00a829f06110f0615d807b002a17641e084c9847a18f21e0c0a100f60aec14f8d57005e0224a128803099642f443983c108c90aee03d811500f60054050802f09760aec0448803217a21cc8658d8d0ee23c5a15dc4bb002a01ec050802f0112200c43990cb1b1a054c15d44bb80f600542ec80a1005e117c6ab8e7d165e089495e903488374db426442358b1a1c3c59741bd895a320a0cec23b045e0d9a03dc1bd002a176403d819d04ea117c09887cf109d01ee25d81bd00f6005411a841a8c730b04a84441b805e021c3ff9005100e222422e88a109964c642c685d904ea03f402080a10c7235f46d393cb039e4f9c6e284ad083605246b58167013a011c9c2441b8a5a14c42ae85710eaa371c21587290d4a1ef211ac0150bb209d403d81bd097603f40508235076f35f409c8da6846b028425d95ef026206f403d8275005e012411a81391d8a4f9c4188f4f02ca12b43e3423580923cc46708eed1992142c418841b19d23f040cb83b7264a039c10f82348f8f2a3c641809d043e03e411ac235101908ce23284630b1a132cac740fd86760284017845f02c208cca968879043e08ec40487fd253a021c6be81331ad620c407e91f28c734c642c6804123ea490a25dc01500f606f413a8309061f05549f286d50c710c262ec845f02a61f3ca96822f02a6110c19d83f52cb60284017823310f21ff425d8bb50ae6071487b841b224506f603d8015037a0c3c2ec845f08b602843e3859307de0c223e3c5d9014200bc78b8f690272021c40190bd0ee226146c64771805e4c72187c0a1002a01ec0de87710bb2117c22d830f0b260fba187c0a1002a01ec0de87710bb2261405081bd061e3c5a3b8c771256a164c6be885926311dc60178d8d1e2e01248dd830f826657c20dec07b002a06f4807815501420c246c680491ed200bc2b990a91f0a12b490891eb10e2021c43081370a163b52184d2b50506369a0ded00f0886054c00a85d908be116c03d827501420c246c685930ae6435c0de898912e2371c18787c68613028401792b50577110c85485731f0a43dc0e284ad281901ee13a80150bb2028422f83091cda01ec15d884f02c21f3a15dc0a1002a17641848e6d00f601040178d5705763a5c09c9319010e1634401922d217a5662184d3e5002a176405086c30daa1dc47368309261601ee22f8b2f00f64c623e7c23d2a590c2605080150d861b543b88e6d1d6e09d40178d5705763a5c1418139085639f498c8087039e01042c688030402081485e8309187a562448442bb802a1764050845f08ba1f3c98c88a109960aea3e7c07b1cd91dc613a81550ee23a5c14186391cf91dc60aa85731d6e17640de844321ee1d940e28a6524621ca442a89a88577163415d8b2e8ceb015c246847c8c831194231843d8b1a132c5f84439817204b211bc669185608dc297443782ca54ba206c50b02b60e6c54f812d0eca1dcc01080b922fa09c21d1c62b0ee10c569099278861f42cca9d81c6861b0a44332409b806a534406e832706cd005604d86cf0029092e28281551a3105ce2b39038802b00bc00a8089100621cc0b94117894a14c204dc0150136045601a848d28f6252c18284b481c7041c20692a081370054050802f2c8a3abc6df963d284a132c07c80ff09ea13dc7a481550ae658ec4c6407b8272208474b4015822a4c2c08a809b00f6005412580e3050604e43678275022e00bc9f38bb70b1a11944378879200a1ff49f28d7b18ca0e8c7a5424b822a026c03d8015074e09d46028c0716f218ac0e786cf0cca2edc123c74929be49e428984a6822b026c03d81150029076e3678bb6822b0a0c3678bb70b1a4c6409c93e51e29026e03d807d8d92590a03dc01505060e9c050802f08be0b7403d8d111a2a3abc7bf93e70082213c7f98dbf095a012421b9663026e21c478188311cea0594936407b802a0a0c1d3827501421b4c04d80350496125c03e901b061e0c5430c807b00aa014c209838508723264907409b8da6005414180a1005e0b7404d8139022a4c642c69215010e36343e792431f0a087c988409b802a0a0c0ed809b0da60c320edc6d3002a) (ReplayFast.packedGroup 6 0x1ffc40c845d202e362c0138cdd1eee05ac811804b0aba4e6c7698b69009a3c540aa890d0a5a13d4273850711c60924487404d8aba4e6c7698cdd1eee158c9a08f830d8a3dfc30f90c91f01012e9fd8805225a200c85e90171b1633747bb8c8f192648342b985711e2a3e0c93f915501fe4654026804b085e0dc2906d0171b16408c9fd8805225a1ffc40c802719ba3ddc9cd8ed3241a3c5499e93411eb61b140508f7ea67b33747bb939b1da65084b0d933d1ecd4e6e28581490a591a3e347821b0809405e27d8051226e00d42469016892b0a6424a439f8a2a0e7a9cbc8350912015c9cf83ce8af7118c23284cf0af616621eec3dd19d54bee3b492faa70310ac0d853658ba6498a9adc48d09614cd68a08d8aa2b714148ad530f80764c3a03bc05708fe3cd403b4cdd8a0a33748c08c951922136c26993650df533768328e0d1de23dc401784a70c3a18ac7bf934922964c843aa869d19ba3d9a990c56727894c1e00b80610dba11ba070c7ff200a494c070518d8d4646f21eacf1502720f547b350a78d8655c243ec02b009221f443c4f63a31a4f4a500c281011200bc24cd0d51ee105ae0b58e7b095a3e0425591591eed05ae0b58f770952428c7c04455a8be12d21e7c83524c655a20b5d14b00ba0f3c7bf8499293e233c9f084551e2a05947698469091a12142578f710a0a41942538e0d0d1205ac099961f11421b5c7ad882709965614a2c8f6688d3233c259854b28fd0f3e5008f1500ba0f3c7bb84a91f0240f487a8f5b08d2142c76943cf94023c5402e84551da60f3c588c5670a0a1dd4a994a01a93e3ddc2548f810d724f9240fc6b9096d1d3e9be84a68d8b0f3c58e8e0d1402002c40f8803217a1b147ad84691eee280458e8e0d079e207c4018873192a32443a78d8b15e23dc423184cb0eea4d223a7ca01163a38341e7881f100642f4ad846c589f646e46c54469879e2c747068a0102d21b149a08003103e200c4028873225a45147c18c95192211a42b88f710e9e516240fcc9519224fec2348f708d8b2c747068a01192a324440f8819100a20949fd8f7115e2443c6c543cf963a38345008f6716223ddc91c90990d8a429c1e74b118ace40e47b18f67163a383450090990d8a20148968f671eb6109c0cd8b1125d3115c4a44f639ece2c747068a0104ea1b143ff8819079e3d8c7bb46c5992a32449fd92211ee22bc46c543cf94022c7470686c526820e4400183cf011a3d6c973c805225a4b962b094209ec72c747b152df8ace141442c852e9ec709d470685670a0a216429584cb09b250947b84b1d853a4ee2588c6cb096e15742b694211eed2806098813502663d9c1588e0c93fb009c04643dd82c202cc1ee8cc893f7073ca4e49f189f600523dbc5fb0e5e42ec371834f0bad180e30190588f631ec413e82791ec51ec67c582831ead0ece4f883b30f6227ec1d589fc8f630eec1d88a008f3f1ec43cf8b0d0f422d323cfc79f0f6e2c723d8c7b30f621e6458852d380820cec10240e981ce03a405252bda46226423a0c0a7083e02921c9c74107254ae63b4944aa5470124ab047098e121cca74dc4891d354a861928323051609aa937c05d08fd40ee01a903aa4db1dd4aec5261864a0c840208202a48b08941118b90a2770ab489d415782ae0ac291dc22120ad486e19283272a3d48660a18ae8a42f18949e9516986ae0d548b452158b2631f2868c2b5056e4342909c32316f147d619283210b6e080a8f1c48708dd46ee31591a8a2fb0ad4ae751698c560b6c8d4513b86460c843ba815b07f943ee192832325b1434619283232222349a85fcaf3031d42ce3c687d8a1572ba46134c33864604cc6648c32a09b09d481050278536408619283232809404e14a901186ae0d54192832304d609c431882da92d30c8c190896592ca25a41da89789ff72ee41108c9e9feb0c94191940695cb0efc1d78ae49a0f00fc8714c3986460c9c61c913b1a0d126e0198b98868f0c94191849a863705841a3412786aa0d641918327024e4e6c18d4ff3864a0c8c14894049fcf0ad488849eb847a27aa1a3c775068d39d6a4c8133001646ea5ccc325064e498257ec0571ce92bde0288b9895e7053c574c50b06352b8e191832115d22b8c57e83a915e52b8e1918321075e0efc5714ae986460c845748af7076a2c3a73ac03521c5393e06b837f01b9384e978876f0cd134660928b5a9a2b169c96d4cfb80ba33ea008c133002133eea3f897325bd26ae4d58e0a99d31ca43de40119032572c0089340873f02cc1cf94c299bb0a248724cdb8eaa439264dc28921a110162c285d686e306c40d58371080a404264bd4b1209531de14694d898a34e5c6984c4d8b4e4a8a61dc587040111a60b090d508d2462a614c38502191ee63ab90d10f72221c4554c258eea10f25fcc4452b692fc65de80dc97db404c457430f8eae0c3a5e4d2f31a492e6601c90e2966741f401a807501922d8a1e7c291079d2cb609b8471805a11c2578c03909261df2564c59112e12a9e3788776952b2a5451b81e1158121964329244953f0a241438f6295272f245e3836694b30b0c95c49eb806e186a4d5c77b1c25261671381351bf925c65648a390bca2b32461c0e725d9216632b84a690ab349c694836690431be488094468f9f1dec4c847c798d631bc1b3443d805e47ac438808708ca))) (q (ReplayFast.packedGroup 6 0x3d9e2b981fb1d2e27446d3804900ee3e449138b3f10de3f1c802903113ca3f324e8c48d0a8e3f1c259857700261ca4a9e4547892e45820fdcce119be45842a38da7092e07ea2a3d161091605fc9f2869d00ee3e447e3805d119e4f84a4f817b056a03f416685470906161c2eb84050dde49e413a90551eb5151e2b984e50a0e12f48b140fd8d121a2c25384830a0e139203bc0771f72151c91c80fd1eb5260e84a93fa8a8f01dc7dc84fb00f65404714407793063cc42429571214e1b4c36a8fc700261ca42a38da7007201dc41a454781fe151a4c1c4852ae258ac36980131f8e1ca432089828373142c02184d91062420c0dc89d09ecb002c93f4f5ba0ca38a2796c1511e613c5624595589dd30b5c9f59294831306241d090c09a2b0e044fa457d80ae402a0ecc59b1a29072e0ec857d03953b4e01590bd10e64a0494e4e93862a199a73dc61f26f622120f4c27b03d138b634a828f23b9389635e96429b470a54a7a4cd5802e362c2364cd3885e004a649c8ad27ae4792420c61f1081298e3588e2c8c8341642d691888c27494c40591ee8933436431882d5003e129c0548125222107ee9f28573093104ae0fd8f2d0ae612cc245812b1d2607ec79693e50ae6335466986131b4612660839113226e474490e817b02fa0e0c11884988c273efc0958e9303f63cb49f2869d02a238943208fb50c263e349778f65119e4f8415a905505023f045bc8125207d19060fd8f2d05cb15cc649412b83f63cb40a88e2502aa15cc09582e5095a3f0c80790a91b463e344f28fbf14c6089c02486410fea43ca4f2c48b2309190601391eb10e2587c88594bf094a09d47e08e7b0c810b960fd8f2d05ca403c6d142e583f63cb40a88e2505ca13647da802f099605542b980492cbd0b960fd8f2d02a238940aa857328a614b44f28da305ca55bc7da42e5809212943aa81fb1e5a04ac01786131f1a39ec40387ff1006222480290bd10e6494c04f929d2162489c7e182e305ca13dc27a914d0f7a428273dd10b269a09d47b28e0d839e0c524f2c57302aa14b4283810729a258ec4fa461383f63cb42b9817920723f020fdd06513ca07ec9058fb483f7279471281fb1d2604ac774816702664fec3ff90050c26368c01a805727d2406c7e18f8d188f12b49b9461382563ba471281fb1d2604cc30993fa93cb27947124c3d8d9e01ea4f2cfbf03f63a4c0958ee902ce066c0c881331de23ed401793fb2636200c7e09319217a164c7b28041263a368c02b848d13ca11f440e802312e640f435c851b096107ee0fd8a639de23ed20fdccd519a607ec6d1841b891a58420fdc12b1dd204cc9fd8805225a07ec7c6841b1f7e585c009883f885e03fc41f441b82563ba4099958127f507ee0958ee902664fec4018873217a00bc22e8cd519a659147df931b203a4c644508fc11eca163426586cf0546311c61e93e1277e384c0fd80a5058e02d420d48758d16529a27fd5a91905050e2c0865926b104ae0a4850b19a633540a1812b1f6a1d442468da309163efc79680ff207e44947e08fc32096163c43b8875115a2204b1087550a6214bc265855d0ae213fc39480128ea3142c2538e0d025a1d445314e0d91b2007405c84e508f9298e46c850b094e39ec531847f0b0a383429684bd26dd38362b88e0c94c7007402e8a629cf72364a3f847d003a298e31f8a629c1b142c81f8e0c91b3017c05b847d01e6298a095c50b094e1214649857102561d4446c8019002e298c23e903f01e6383694984e5235a14c246cc48508de5294389858111b104ae285812b025a006400e80ed2729362e23d8cdda8364a4a649c4850965050e0a18c92992b122c3a3917b27aa1dda649c50b0ae633544608cc89923152c9494697851a1a5a647c29323692ab6144827d1f612aae5558ab509d22ab2612cc251fb63f8c3588f9a984b30947cc86ab1f3d309635786ad1fbd2d86016808896bb3b6c7cb81711d092c6e3468b0388421e1a4f8d44f1c11243686f943a8f4310641384799868a1e4e3c98b5d121a27c23c9c7990f421e4c58d4a01883e0b6a486c7b30f3a24324f8c7990f222c5a486c7a916c1223e5818b068df30d6437c84e48af715eca1a473d850e0a047ab457b8b1e164c707453daa2a027a24cc2ff2b65012e02590651c1905ae24f880e8097012c0178027266a3dc2025c04b1cf605ac5008d8b0092126404e816519ba3ddc1e3890c893328046c589f11ee2117424c8573009639ec03f8cdd1eee05ac6478c93101a203c408881523d621c485e888f2c3e005491390b10a023d6c26684eb09ea220c29e94bf0e7a15ea500d00f093127c664890d4893333747bb804b1cf63c540b6816b0932552c6c544999e2a324450089f1093128067ad8cdd1eee012c73d816d1922158402b847d09be30945008498984b33747bb816b101a22349b9853f2aa63e02500cf5b192202148f58a0101123dfc13a8c25213132460258e7b19ba3ddc0b5848d090a362c7b88c912b5e3c52648c04b002a3d6c73d8049010a05ac2b98155242247ac438961f221652fc23284a504ea42647bf858d1a4924364188ed28097012c7b88cdd0d8b12141ead47f00ba11fc25a88cf014e03cc96a93f08097012c1ea804b02623254648817f0ae63b4c09b8f6706e301749f088cf0e820b3489190d3009b10fc0e3404ba7f6) (q (ReplayFast.packedGroup 6 0xb6a38bc045039e48d414595d70c66492c4f986fb0e2e08125a7c02f17da57b20f6c5750ed214ca0f3c62b04dd00160f6800503cd2ab63a9927894ff124482f483d907a3ce2165c45f2aba20f47a442c7a7c20b1c02e88cf0596152c2a48483080a129a2f1c5e314f529de0b681671df917862f08a7714f2177453f4a778bd617945a745e18bda17842f38a76907b20f478b85931e7520f62c785911e2111e640e847900451d860f0804a85631b5436990ba82bb0574158465580564e0a24ad37d267101be832806e842f057424a406f9996333410b806f0836367a1b8c651094d01be1b88fa7042e507c77285051c4219547cf802f293e129c794861d0266520444b8803099621cc9a493211c521d543b0806f209643947d6869d023501be6658ccd1f6201bc979421786e23e9c2b385051c4219547cf802f1d1e20f479482171b3e0124a5b421786e23e9c2b385051c4219547cf802f091a12c434e821709964d249cd93210a5a1d543b08131094e18743288aac842f0dc47d385671c42141432a8f9f042e14bc46cc131112d085e2468e21107a3ca41b88fa70ace141432a8f9f1996333446c8897026204cc02b94fd09c214b477284db2662085a46cc3711f4e159c25885050aae15542118743219920f61b88fa70496134c2658155218642042828e210caa3e7c6658ccd284a1d847bf84a68cab0dc47d38505231613649909349094e1c343a386550eed127e021957486e30dc47d6849f1e521bbe2b9868d891612ca1b8c49f1e52403c7788d9f1f3e0dc434693e486e3127c794900f1b3e3bc47cf883d1c42009c2b981551996333446c84cb09a6136c91392db25e621e437784a71012142c28e8ee51f02004c67d8f61256a0dc47474f819996333409b8b2d011a3d8413a94df0ccd236631b849f1e52403c6cf8ef11f3e20f471080270ae605546658ccd277a514c2968ee500de1dd43a384a523f2004c3b08137011a200c43990cb1ec2074414b9278907b3e0424fc49f1f6620f48e58ee4907b3bc47cf88d91b3e03fc2b08f8d107923660cd853519963334246841b0c7e3ee4772463f906233240a488d90c7d3ee6666819b1996106c747816d091a14d40878191123d3ed60998fb49f2351d4387449f907a3334665853503363e443a88ee51de23e7c099849f1b3e58447478fb591b61ffca40449f999a332c29a819b1f221d447728ef11f3e00bca4094991006002c24f4751829253143a84f919de23e7c254848d1b3e00ac07f856120ca38847c68ee5106233242858165094e320c747826727c13e360b48f838266425ca404f8182a23ca27bfc6330781019e033961f0fe92b9eaaf93bc955b43847d84761802609d41418aad1ec21d8408fc62b023d2b8694e87f510e24072346cae11f62412c43790050bb21b5c13a8ae71c422ab414380131ec218c488d89c718f63a3c15a868d1dca50cc98081652a363e9a573c27527712b867d88899107b4194710437d86fa54fa37fc32106fa0d9a2fbc42125350f262fb86dc87730f241dc8ae087771bfc84e883c87570eac1e183bb15cd3dde1a7836102193dc63659138891300e4244805700f13d9e7b38f698442089c0254f679b4a088c6c24f5b8b2e012a3c9c7790f25102614684089e631af49884f2d891a583a435c29f29091006200886a91a312b44684eed81664da2619c1391865102e02291f48727102c1c94e9795ee2bc2714c50d268d1c6624b960c80a7014ca4546978c621a5a1bcc3790e3132460798c90842f2ba410b4da7895248da67dc2ad29a90cf6a75833c99c301049c248c1894a4dba362c74b094d08462b194f283f74f849378875096901b6113806c80ef07ec7dc821100ee00fc23686c520ee23ca362c0771182369c07f8f2c842307ec2428fb880ef23046d381fb1f7201dc7c88e29004e084467085b11f8e089cabd80771f2223046d381fb1f7233842d88fc7044e38a4108802701fe3cc40448803217a4a7474b949f0d893386670858d1c5208444608da7004e01dc7c88f6904424d349bc8ffe99c338a403b8ce1056607ec7dc95551182369c03b8f9119c23da4110821104a624aa670c1fb1f72337e24291e4842323040fd8fb900ee09d448685b1008a073c66f8473040208141be8257042203140114cdf83f63ee403b890d0b62011413a8ce119be16e42d28eed1d2e446c242947f294a33ec25e94bc9ddb01dc48681fb1f7216942dc8f911182369c2d88fc7044e073c0228275004e338466f929d00921fcc80290311f9a449431894a5097e09c43a986fa918307ec8a08fb8914353f401992bb0bfe51ea0fdc1fb1e6201dc7c890651c5200bc4608eed09764fec3ff8803217a228474b88db263a04ac6d385670a0a1234a7e84b1094e1a742e3861d0d0a4d8c7e648a183f63cc403b8f9120ca38a422e88c1097622849fd8805225a200c85e93190b1a132c7768ce119be106c6d380ff232a443cb0391ef043e04ac7b48fc70ace4d240208c9513a31c44a449622918333844e881310a16332446081fb0a1601dc7c885710026115ca4191990d5244947e649d183f63cc403b8f9120ca38a422e93fb11422014265912d273620c42b3857102ca04ac8a2801283f73d6c2b981fb1d2e27446d3802b02aa3d9c265824b273614b40958eed0a0212ac0b883c71906204427a84eb23bd) (ReplayFast.packedGroup 6 0x264e01b94ea92d30c84193903a925b32041108b96877731f42cb8caa822304443ae436f86de0eea24ec49d1fea336424e86bd0dee1b9c1ab834b064a0c8c4968ca31a261b0c3608cbf04ae1cc411389690b7a4444345893c925b0d1c4964969864244f2496ccd90d7a1274360899306960d5c12b86f70dce24b44a995110b7a31f492285911275254e03786f30dce0d541a583230642114c3bb8ca50eae259c4b4492d86961b9c398835704ae1bcc1aa832113a65444229877712a6089c4a0892d1262250c1df87a90025274e37b86e716b216f449d89d3090a24ca4c9c49d0d820d2c1ab8cd90d7a095c37b86e71972264ca888b590b7a012c49d85972aa233c24c9c6f30dce1ddc61c4953977e2b9c5cb45e593a6264c4a98997060a179449e4cd98936127261cc2dd06960d542298d2115ce336261bc42b12d112761928323093a53f4345911096a70c9c464496ba97e2d840178c868cf300dca6d84930cf1229e868842f282605940b3816d1871127636086b90d8643ec35e869d12d612745f08d131946302c8689054893b0d2c1ab825706aa0d6461b849d04822dc45df917d21d2229c5c48b970526329a24ec325064612746028b53178512761928323093a2f748cf88070ffe22b48028e8f0c8d127602483250646089c7f3853d05e612749d48844986f3a0c61b8e158b1a0d5c1aa834b06b209042c8858f1712364c5ce4c37864a0c8c70a8bdd233e201c3ff88ad200a30dc747c49d1fce4292741c58d180a16442c78bef1b262ff261bd0050c921d5470a8d210eae33645798c37078e1f9c6814e158b1a1644930832506462f3c5a9cfe720a925ae1a583570d861af412b86b921f61a745f98cbf19722f445a980492216201c3ff8803115a4014439904b195625ac941864718fa16346c9c04529d525ae1928323093a25aa49ec941127a177449d4ca9ac9a1ca43aa8376994f43ec8084ca38d722eca5accf6906ae0d541a583590482088c5c44b578eae10a45284b55807a53aa5a9c6c3172125ae7f3809e914f1d5c21488a70c99259e4b383a912d52d4660c8bf715cf10a44b44a17900e285445684cb2b561932317d0dd002e121c933862f08da11bc25e9222892b16cc24a498f931a263c3c88990942b00bc856846694230d6c12845c3a51a170a507c11702992836209830108b1261669b8e1b044a381248bc0630219245648b89190f2224522f5ca3f0bd62b3a462c7a70f2a28520dbc1b7082a064a430c79b142d21765068a0f0f22284242cc0612b39214609c81371d811d6646287588fc715ec71847cf8516455a3e4c7c9130a37aa3e4c7c91dd604e476147c9826e04cc797477d8bb20d2410092910b0d1d4629988510a1214b22f1c79b0f4e2d622f0c0a100ed176e3c88a748ab728dc2f58ac486ef2d5c5aa879516810d262f085db16a6178c5a8434380b6029a184c72916950846a51827f0502388a0f9c1f304fa0a247d141f39c3209fc71d418583e60d0a065c0cb24f5044642e839280cf019c0c240fd8e522972033c211010a0c246c981111e3a019c0888f1d0ae60d2409583091b2605fc9f284b31db2017446793e1091605ec7c780fd1f260ddc03b86cb002653b422ac55f0f9d0dde254845d2b7e412a1a4c1111e3a527c0888f1d02a20d247c5830900ce364a1a4c11122b63c72184c05702223f4478e4111822206167788f8a82271214a604111822206146c941118422044c7418ca9194a0824088848d00ee1df43f480371ea9082624694c0822702640cd81851b2641940898e14839712942ad87c90d2210842b6878682df164c112903482273c747418113091a04ac74780771e521ffc7724113805e32a465285050ace1234a7e84a700ae11f42c284e1118204c49fd880310e64d5c9bf846500ee1bec2c685970b1e3d547c782450682510a088c48d247e0f5207dc1652545019e70a802b00ce11541848ed880cf3854015808904ea4fec0988e8300ce04ac07d87f310de42c494e846308ca03e410f84cb0b1a077c7b040fba00a0f1c7bf92a280cf4fec01580890ae611747418049194e328c28288612c3e019c43788730fea203494e837701f6420476c8111095a44947c941118102027404f811102de044c10487e30946072c1a443099d061ffc401900510e60f1c184812a88ab15cc401887315cd093602e845527c104860b68120830b0614108d0651c2906160cd802b195232940c28f8f091645ec07f80130aca0844a3f84df049a132c3a88ed91f1a3e0c09581652692556c5ad93df2a351d46a0f87508423122c8bd80131d06012481694c1096a3e4c095869d042106160158ca9194a3e0440190bd10e646e498e922708ca412c80e800b1d06132c2c680771eaa061476c949902564d242828e290ede0dc442c92f09f0303fc01594811db2142c6648831094e059431882671f264f840de8e829eff05944188ed89ec34aac7aa42478c560a5c5bc81cf0cc6091c3324f2990324014992800b2bbe4b8c76c4e8f805e11747478f8f0b1e4bd48078f1d091a32a4652841b1dcb18fca408ed89d1f403c78e812b091a015c23e84df195232949f4917b1f26004c254861f0ac652e43a88ed89c4300ac97a910a9b3f1cbc82c87050cc133360b68c4686fb0b148d941f583ea0df2665c74b0f0908a60b0822891b3132c46c4bed841e)))) (q (q (ReplayFast.packedGroup 6 0x26c5e8805d1a0d0a662c68377197e0a6482f8cab0b2e0eee89f8c7c85330a642c6860d09222d541dd43778dce0d5c1a586c70d960abc8808cb904ae1cc44ad8c7c8557331437986e706ae0d541a583230c3e32fc36386cb16f24084813910119721e1c037873104a231f432d865d194a114c59284af15c6256c2f18376813700f424e869d0dee1bcc373835706aa0d2c19182ab08162bdc04d8647197e1b1c3658b792042440465c878700de1cc412885c10cba2c94257872906ed026e57b8cab005e0d5c1aa834b0dda0c8445488af10e62024233808d099604c404d440b85561a745c8840b0d8e4e9c65f440b97220aac24e803d0d3a1bdc37383570696440465c8257081631f4922895d197e1b2c037873112a617043948a7a92bb41bc6558953890a49ba205c40b197e41bc65580452435102e013840b25ee32aa155c03d093a1b9c1ab834b06460aac65f86c70d96440465c873112a6095c4ad8b7918f9256e2c68b250b261214655495395ee484c90a8caa85570a642c682ab24c231f42cb955519550aae24e803d1872183493742998b1a0d5c1a58cb90b22163c63e8cab106a095c6c9403d893a1a74379835706aa0c94191832705b62b9c01e8cc517e612b41558cbf0c3e2bf45c880490532254c5e8910b004e201c3ff88031172401485e809d02ca09cc252812f185a4d7c1e38c49196215bc2ac87790f0e19ec3688cb90bbe4a724a9c58d197e2d5463e895b0b2e29fc6554299807a1a741558cbf093a331430f8afd17224e9c5e8901120260a644ad86d112a5256e5c88cbf0dee1b9c65c906f195616f4aa843eba20253f2155c49d22d100f601e94fd06ae0d5424e82db05560fac8dd8c0a87d70aac01e83eb06ae0d5424e82db0d3a0d2c1ac895b044e012466c91bb10a9256e155803d07d617641ab8355093a0b6c37986e706962ee45d982b70d961e1c3988bbf151a12bc4ae895f0f362582155c03d07d61764573835706aa127416d869d0556256c4c98bb91c2a2dc430f8647114a22bc8028809206200040444993864a0c8c11380490caa336467e8be52216201c24288ad08fe09cc00b861d24bd256e6098b751d062f0c45fd10b20022212155c03d07d62b9c80985d9093a1a745ac82ab117e164464f945d19b122fe31b85d90dce1bdc2de8b5912750aae31b85d90dce1bdc2de8c1316ea187c9c6955117f900f65738355093a1a7437991010bf617d436886c70f0e00f46098c1918160aac5ba88bf1826187c5e1802722164394403884b12b6229e110952b0f2e1ea454442ab8936264c41a8bc317de57944e9403d893a0d5c88086c70da217d42fe85c715ce0d5416d869d06960d6401e849b00ae264c41a847d055634ac5f088a70f8e0f9c37c42ab893a1a74192832305562f9464f8cfd12d6165c40388ad2612191a155c2b7095a187c33f88b323d642d44b58bcf1b562f5a01ec49d22021b1c36885f50bfa171c573835706aa0b6c34e803d17722efc5d982b7095a187c56b867f055622cc5b890b516aa417c5c48dab173900f61aa86f3093a440436887870d8e2b9c1ab82db0d3a0d2c1928359064600f442a8d2d14a22f94808827315b61874672842919452b6e885880710960d5c1aa82db064a0c8c8088273052618747fd8ca3172e0bca528d10106aa1b1c1ac8357069621542fa85fd16aa417c7fd8c9f19fa165c49d43eb893a1a741ab835506960d64a7e83eb0da2346c6028241056e12b492980490a7a20345ac91eb2216404c5ee43eb893a45a41f5849d1087122c36b403d80920adc66c884305ea088401e495ba4c22fba45fcc0b18321bcc373835506964044809829917de114c3bb8bf704422d5a155c61f1dca2b6a01ed253101a204c8f590b51172442c01e8ca1193210bc4688c410f4615cc4ae403d807a187c46882ab17d2468c5aa42ab8f2e591a01ecd2b17c210a401e80770556186a1f5c355093a53f41ab82db07d6346c60282b712b50fae1aa86f3093a1e1c573835705b61a74373834b064a0c8c19086c707d64044139861d16a20adc8688bb91a5a2e5c6518be5117e0a647fd84530eee33943ab8a5099472ee401390e501121d5c4038ce510960a4c7fd82f8972f0b8c2148ce505322f9401390e50f2e25125a8c35706aa127416d895a95b72e2401690e516c2201c42588b905ea1e5c4684ad797662efc37986e706aa0d2c5cb84530eee2b5a421c04906aa1bcc3c38843200a494ca19809f02ca12aca8d8d0a87d70d5424e835705b60d2c56d845308b20c94191901104e60fb41f58adf894a59ca56dc49d0d8e1a7460986f30dce40442598adb17de0a4c7474adba0222dd40148c0b0de61b9c56d8bc305323a3a56dc61f06460c8487280890eaa201c5a888ad05260fe44e988850a4a55da546cadb151a2b7c32d85dd15b12b9e24e8ae706960d5c12b8c3929f92b9e24e8c390de61b9c1aa834b0da21b1c6518ed9198a34b477284530eee2b9c6724ee58526404256bc4290eae2b5a76cc49d1872181c30686d10d8e328c12285b1064211fc9f68ed919562e440158293197e187c037869d194a1d5c872901317a13b6634e849d1872181c30686d10d8e328c190847f27da011c10f8cd906aa1bcc373834b0526114c747c77716a1336615b84ad0a79328e1ab834b29fa093a61cc5ff2201274e5f78dab17f9) (q (ReplayFast.packedGroup 6 0x9ac17f830105860a641fa8bef031e32846208c270a4e059c918892884ab1b3c369803d04ea0c941918255054b0a9414cc6f70dce0c9419081fd03fe01142dd4255933600f413a832506460c8404d83f7060209aa04dc09b050e0a24640409b979e0a145ea408f8886095201ec08f013600f424e86f70de61b9c1aa834b06421b4c36786d52202344c69587870e624f844a982ff05f616ec18281ff053217744b8430595622b4c56884af0f362b0a155c6f30dce1b3c36a877684ab0c8c190815b07e9023e01e86d3007a026c04782fb27c1023e31b803d0dee1b9c1928323011e16f42dd80450555023e1a586e7007a1b54398809b093a440427d835706422d9412a8299011e34845648ca085332b3451e8a9715a2177c3b0408f807a026c27d835706960c845b2825506aa1bcc24e86d50f0e023c5678a9b147e17ac3b0408f807a026c27d835706960c845b282550dce1b54398849d2202023c3bd879b05320c1459284af0ab50c16190804b1a06159c54a429986961b9c39889711582159c681409b807a127404d86d307d50906465910a8137090404d8045007a0c9419182990557186c152c2ff04d50a66145803c813700f4367809b0532019403d8be0853300f4369809b053233c40508bdc8533026c047861f048200f436a869d064a0c8c14c906f17ae2ff46808027221612b402487ff21ca40143ab809f199e0ad414f826a853300f4367809b173a01ec5b84241807a1b4c367809b011e1a7414c8241054a01941828c9918164ad45f042a5807a1b4c1a5849d22021b9c36a87310d9e1bdc2de869d011e026c14c85e504830d5c1aa834b06b2344c678824117ba335c0254299807a1b4c36780430dce1bdc2de848508dd026e04d92550079026e01e86d3007a127437b86f30dce0d5c1aa834b2202026c5ce8cf10d9e1b5415085bb19ee1e1c3988d0104aa321c5648b25044a0c1c15284af0eee0a6204dc03d0dee1b9c15581d70b861b3c1ab834b0556075c12a80310dce026c39883550de612743c39101011e00f434e849b0b262c944b8916f095e0c1c15283051a561ddc1128298893700c4aa08d12855700f4367849b05560a84025449b85423262182c6cf17650aae047803d0d3a187c83782a11711026e36a803c811f00f424e869d0de61b9c1aa834b0da61b3c36a87870e6234b4047809b05560c14145835506b20d5c1a588551a361bdc37385bd193e20d42c88ca919f90c161aa835906ae0d2c42a8d1b22021bdc37389eb0b7a2b2464f42ab893a00f4369808f09f61b3c37b86e7060a08f4a7a85bd17ca20d403d8cfc8137023c01e86d306961b9c1aa835906ae127436788551a361bdc257809b060a08f42de8c9f0b222aba04dc49d007a1b3c36a86d3095e023c696834b0dce1cc468d91010dee1bcc59285bd13d619e414f830718e633943bb8c36811f127401e86d50da60d2c37387310d9e346c88086f7064a0c8404784af05562c942de809b0b750aae01e832506460aaa047c49d177200f41928323011e0aae17f830504d5023e24e803d06aa0d641ab834b0d9e21543698d1b064a0c840478225193e0a845f280a119fa026e0229224811f127401e86d51a5a1b4c1a586e70e620d5437987870d9e023c1838a37147e1e6c51e408f9a5a0d5437987870dce293c14c8777051a28dc3da8a3c807b127404786c7220200f4a7e926f095e4f841a58357011e1b1c12b86e70d961cc41aa86f3093a1e1c04d869d06460ad47fa8b792042409c5ac865d08a60a645f48d2120aa2efa14cca4f150e1e5c3d487af1699023e04786ef0555023e04d808f05322f841aa835906ae0d2c3e3803d0d3a486c01282ab0da2122c695926f085e17d42ff8089100e212c17a82b5226e2ecca95926119310aae047829917c2026c01e849d0d3a440468994fd2a4e2eca14cc08f05560a621bbc02f22dd0aae24e86d12202026c01e82ab17ca2f7430f94fd12a62dc49c68bd685571274368809b05560ddc24d84b286ef026c24e86d1220200f434e86e706960d6430f921b00ba120c01280a7014a208439a8553297e439415a88070eaa212c1bb449b9a3655ac2428cfc86ef45243ed42ab8da200f42b684af07a90a6601e8299095e159c1bb429986960d5415584590532127436b86f30f0e026c01e869d09361bb46398719100e442c2058b808e33187c1a5835508b21b9c1ab8323064222b44258841193622143aa8c4f0b1a0fdc1498c41206e315c41a824f17021ccc45346ed864a0c8c190842f0dda201c456884b1eda0be415a821f226e46a4135861d094a328c324864719361d542c691a12a6624b2376d41116c2022c0988c332cb60a4c855449b813600f424e869d1a5a187c24d8bbf15ee1c646808ca112d6400481b449b89161274696861f007a1a7401390e50eaa51fc90d86f90a0a14bc068852a8817125c25942ab807a0aac257856f06ef1be4a3f42ab893a1a3436b4299893a1b5c377808f06aa1bcc24e878717d22f9436b809b069611645e5842f053212bca608bdb0ef62c2214ccbe9096610bca94412f86ae0d541a5835906460c9c097855915262f6c0b4877b0ac628b2047d3b920ea00f4047921a81371274155809b17a2126c24e82ab01362f447fa849d0556026c5e8829917221a7465f913f18fa00a41bb927719550dde24e803d0556) (ReplayFast.packedGroup 6 0x200c85e81e51d8e4e3c0348ec1008e43720f2c2a11d7a16f46ae82210d46415c15a910b100e212ca958403115a22142c68dab1d821ffc80292531c9a210440190bd107200b460e8c212c0e01a41b9800d008e1fc424281e5015621a48c4947f24de0efc648843109621ebc2ff8a548b7b4fa4763802d0b7a3b0401c82a11d7a478c2c695ea8b7b00b41508ebd2bd236aa2adc6250d762db22a9c28722150a86150855a879f4b8443b42a9906a15fc1e742a185523b142a986c31d8e187c1508ebb0da63b0c34e92828adb1a7c9414553aae20aa47628ec10142156a1cbd02b23fd0cce024904085430a849f38ec685430a846f082a91d8a0ccc2d880a11d810cce1548ec50c3e19ac1508de11846307c761869f261635740508ec1090a01148f2846d12e616349d3839708fe506c19982891d7d0cce14f8239264e06741999150872f011482d86dd0e2e130492642a98ab60aa472682c394b20b0c89842a9842a35741548ebb0d9e154cab88ec085530aa49858d5c85530aa49438e4c85530a846f08027054655b41548ec70d9e0e5c40790bd253a087c2b68ec109224cec02285b70b7a3b0a2b6cde1072e203443880270fda15b22dec3810ef915b66118c1f048d0aa62b68ec32a0a1b3cabe90391d8200546f082a9012a149c9ed456d8d9e15b48758d5c8adb541472693e71d76429c76092b50ab7266c6f04553a56a4adc76144fb848a50f2239c04308e638a424a449d8ec61bea1f5c0811a450f5623483d487d3241448982ed12110d5e02089fa86630cec02095908457107c93940f58f8a0fa422940ef81ea03ba0f0c70303c20cc4115432d87c64e22128cccb21361992097c251025e023c196835684a3023c01e83eb00f6126cb218250893700f425b42c784ea163450a4251811e0b1c12843eb9fe6023a1abcff317c104be047899b15fa023c01e812f031e0fac0508b71179600ac245835708ca21e43fe849d28fe126c37c449da63a2f0a1abc3210b1a165c1ab8bce8937233ca3f854b09710fae04780a10dce08cc31b86f70b762bf4047803d16e22f74015904b10f21ff41f58bc3229609421f5c04920824a745e7821f24c1063e01e93e4825f04bc13a808f07d600ac0508bdd22de063a1f5cafd011e02845b843bb8c3e12b44414357847e07fa196c99b011d0c960b68902860b401c95142aba00a0f1a152c9fd212a06a214cc13302ce240a128c35900ba43d4410418f868e2f92047c08f031e2e42047c08f18fa0c8c1288b79197d0956a4a808884a3023c63e8041011e31f411980630c6e04bc1ab834b04ae536a119c03d2ae1063e0478b5318f9023e57e808f197204be01e9642811f075c04786f70dce1764922812f0b7a170432f84850bb21b9c37b85bd0c6e0d5c1a5824f007a0c8c190818f046644043358a41148a296c52f8a5d0e021cec1da87a50d661d6c44588bc831f1b9ca16412f8bb20d5c0eb834b049e00f4373812f0b2632ac2428735164d04be92285d906ae075c1a5824f007a0d541918321148e290c0978cbf0c56409c3308ca50752292c22987d50fa20d2440f9100825f0d5c0eb834b049e491431b803d14f204bc34f8cc50d560c8c52385d90dce0c94888832d14fa1a4c0c7412f8642290c1918a47011e075c1aa834b074e0ea4159815108a2292a047c1d7007a1bdc37383570696023c65c8251204232fc2de859104aa491453c869f025d09560478cb9204232fc2c881d70dce1bdc2de94f517a20a1c2468aae831f1cd41a4408fa042023a097cca71989023e01e808f2aae32aa047d3b917a232fcb1f8287050a04ba01ec03d011e0a6412a8cbf031e31f4143828517a20aac033418f807a09d4192832117d6023c14c818f197200f413a83250642181c02081fc853300f413a9021054a0a6401e830504f609fc5e78c81055700f413a82aa860b0a9414c803d04ea32645f0827700ee0aae0b18094854b0a6401e828104f2413464c4299807a09d481082a5053200f413a832506420aac3038bea859311945958b2910ee1e44a5642ab854a0a64047803d04ea0c840ff86050bea49bc8084299811e00f413a83570696095c14c42a583ae063c01e8275006e186c12282551a260a041828bdc831f00f413a9021031e1764047803d04ea1bdc373835706960a9465f828718fa0a6412b803718ba404457b85ba854b063c2ec808f007a09d41ab834b050209e41648c98831f1764047803d04ea0d5c1a5818f04aa0a941558305179e0b2680882990592095a182c03d04fe023c13a8357069653d412b82992a263202155c08f07762f42152c08f007a09d41ab834b19322f8414c94f504ad0956826803c831f00f413a9021011e00f40c78cbf17c209dca898076831f023c01e828504f604be033951317a1023e01e82750dee1bcc373835506960c941ac83230d861b4c36786d522021e1c398899b031e075c2de8255054a2f845f28be90136023c135827117960bfc16184a5164a12bc85f812e854b00f436986cf1336063c12a86e70dee075c2de834b0daa1cc41aa86f30d861e1c8808275064a0c8c1438d2b04d60bfc1808b25095e48c449e899f0bbe266212acbdd050e344a0c7c6d30d9e00f413a83250646063c1528c98831f00f413a86cf0daa0954155808f0da60d2c373873106aa1bcc3618787064a0d64191832115e6))) (q (ReplayFast.packedGroup 6 0x117c37a803f0dca16ec13c82811e2e09f403b82170916117c37a86e50b7649bc2fc943c842f0a0401f8d7d08be1bd437285bb1cda00fc140858d09160124017846510de21e480287fd20624a747a782e90d7a26020fdd43d016208c20aec635073a323a049c0b50082058419d84d301b900fe13a90210c5600fc13e827902ba024c2db85b50b46316c9574093a04231147878f110b4216cc04981e5a3f24492049c0930b5218ac16e81e520b6121423f897300c209c41ca82da83cb16a462290210c5655cc0f3801f0b0e0e749b384a70986120a049d0210b52311431584a726fa024c4a9858720b655ca049c6b905aa4f6c8bc809326b9057613a803f04fa057431585a30b6a07ec0f2876b106d07ee810862b18a64aba0f2c58d263218ac4e385a30b5604c422f943d067651b433283ff070628320aec03f0b1a09d416e827904fa4c64098862b1e1e05740f2870d0e2a1c4c41b83ff07fa104422c838501b10796025858d005e119443b87eb08be18ac2e0857f029a1a743658f1b29fa35c4113923282bb09d436d40bd8d8e169c24e8664807f09d413c827d007d017e252931f26a500fe31586671a4a3c3c0e792e3062900e605e803f1d8600e413a82a11d7a378413c828104fa3aec7628ebf039e16ac969403f807209d41508ebd007e357402f8ec5050253d46f0405f807209d402f8ebb02ba37841508ebd04fa3afc0e7803f1aba54dc5bc908d083200dc6118c1f29fa19d410d80ef06cd057601c8275007e53d46ae405f85423af401c82791bc209ec762827700bd00fe01f8ec105423af403185d9007209d46118c1f017a3784ab5827904fa3b1475d8ebf16f20e740e7908d2696330c19d858d29be083c98c80b520f204c4a0c40bd80720a8475e80bd1d7e09fc13b81fb1d8902f61508ebd007202f475d827b02ba3b1205ed57f007100fe1508ebd007200fc762828104fe378410b8ebe807f0a8475e803904ea00fc75d827904ee378402fc15d1d7d00fe3158b79039e16dc022945a807300e4760805f1d8600fc762858f017a35747108de1227e079475d40bd817a3cb472640bd807e3b1401c8ec100be3b0c2c791f71bc2181c018802b0179181e1508ebd00723b0402f8ec3007e3b142c791f71bc21ab48b784651d8e21dc43c88ad0ffa1934303915f1ab9181e01f8ec529963afc3ab8ec908371b048fe403f8836393401c8ec100be3b0c1508ebd0c0e00fc763861b1aba1234a7d867512e620743178de125de232475d462f806611e201fc41b1c9a00fc01c8ec100be3b0c1508ebd206618bc6ae822700564a743fa91eb22160a746f0462f8d7243aa303d2170836393402f8ec305423af4763861b1aba12341508ebd00be3b0c20d8e4d1d8e186c6ae82b70d4e5284764872929f6181c3db90bb15ba0d34aa14607807e00e4760805f1d862ca43038ab48c371a9c11395168c0f164c14b8eba8bd712ac15b877b0d0514f63a08192883700fc01c8ec100be3b0c6118c1f0a7a37842f582971d76164c710841b1ab917ae315803f00be3b0c1508ebd0cc6199c34e85eb211a2de40e782b5177a081482a80371ab917ae01c8ec1005e00fc02f8ec305423af475d82230b2622dc51c85c729fa094a29ec62b053a4094333809504e20cb41ca8314807f00fc6f08b1d007e378401c805f227e116a154c0490ca900fe01c95d11d8100e602f8c23183e14f424285eb1d8e00fc41a803929f655a433a85d305521c4c25e86fb26fe16e60e78478807f12146ae92cf007e378429e8ec505423af48cf8803217a201c456805f1d861ab482a82b5044e17ac76384851846307c2c686470c3a44942dc8ebb1ffe003487945b9808a16942dc90ed08da1d4c82245eb890a0a8475e805f1d8614f476286ad007e378430f85eb1aba467c941880719263aea2f5c53d1d8a187c24282a11d7a017c76186ad1846307c578883529f639342c685c7056e12b467188848a7b308c29e8e9700be0a8475e8d5d1d86121496282532a6914f672682af1d8e14f49528eba8a7b12b41508ebd056e017c76186a7007e3784111802d2a2e14f41798d5d001a211441a883324b90abe35c957083f70abc75d40bd9aba368c75d403f807e017c76182a11d7a1214a52905f03f6393405e8d5d044e181c30d85eb0d5a3b149628253053a28d230dc04900be3b0c1508ebd044e1a743608cd91d8d181e6ae805f1d860a8475e82271d9216b43948a5d23d22ad22f5cab323d2296a2eac0610baa11fa05ec48500ae2cca02fc05f1d760a8475e85eb27d2123c01b824500ae3b1c03c85b111423b046f0802f0112201c80181cf119222b476280bd23ae22122f5c5eb00be44fc75d4605885246622f5d2b71d8a357402f8ebb0bb20a8475e8c1d184237848cf80270b62122c7609425099601042f58e4d01c240b476345eb891645ec7648d5d05423af48cf8807115a539ca3f8ec71082326c3aa8ebf269205844ec45e58d6a590a2eec58d253d017e02f92b71d89170e024930c8b7b173c6c543738d46545a02fc2a11d7a017c7608597208e21dc45688851d8e07949f48d5c83cb0a849c78ebc80bf07946f0805f1142357202fc1e51bc2121c82f8b6305423af4110805f1d8e1a8c0fd95171c99017e2438c23183e4034317926700be129c25e9265244507961508ebd005a16f46ae910b0442) (q (ReplayFast.packedGroup 6 0x3d21a1c2cd06850ee61e183b8949714149904a47805e1192522c59f2599153e261854e8b07105cadc40e1804e03821d1c29b0745103690c840c8247016c09141bf86a206fa06dc58301b505de90c81769487015cb014a4182e200e251ec54b032528d630585ac860f0c1c22b4a1587e230c2507c423211d27ee1a790668f631ec47118e1704ee38224f5c21f1985276615b861f1339274e01390c6938f089c2e149c38c3e18b493b499f8e1a16ea4ccc22515c107e60f881f90045264e1a890ae9303142c81e44d18a0a135c26881b692e31b9455341cb89c2072c5ad496b8b562f7c2d185b517ba3232069c52b01a614ba4b0c6cb2a91257e19380b929bd257681784e492b7012459f493d802609f403743158a160c52496ce89002a3a7a494c6a30502336415b800120a50b4e169863104e609b41ca82b28f7f121c93347438e861c143df8776836b10540da84509227063c097823318ad24260e782932a6d24164e184f509f22af246ed1b10042042a251d49b0945104e20a84130151234e96b854091971a249f041f587e207d245ec38306061142453c37b07ca1142445c5050a5d220e993848290a7089c54748178d8a4332197c75d11a6214c197480b805a0a0c04441b7a6fe4692073c0e7036d1fb6a6280768f5f134c26d91768cc71b2c331475b90164a7237bc42702724142316c58f1eb50c26312942323f240f205ac531022e1d6a02fc13100be0c249f2869d016a357c2b9862d1ac209e437b945304961d543d78d6b0b2e579432647af9ace1b1c36586b90cba19646b48d6f1ada426c2c9877b159d1bde9f2862d1ac21a7405a8d5f005a132c37b8d6b0d8e1b2c6b48d6f0b26088c3948765879e119a37bc4cb1abe18b46b082790b2e2852316c6cf02f235aa184cef11ac902d69f286f71ad602d46b1862d1ac209f45bd8b7d0ae60fe46b2802f00fe1a741849453049614b43aa8d670a021d946b686bd0c7635a2184c69d0dee35ac05a8d630c5a358413e8b7b16fa15cc1fc8d65005e01fc18496730eaa18ec6b486bd1ada187c872463b8b1e18ea184c5010a0a14746b387651ada1b0435e8d6f1ad216b43ab855f06111d9634e845d0c3e12a440b92d1115a1d5c8248d6f0da235a237bc0b51ac618b46b0827d16f62df42b983f91aca1bdc36386cb0d723f146b08d631ade10a46b6804116fa2deca29824b0a5a1dbc32e86591ace426c8fc877b03a22aa483482008def02d45bd8b7d048d18b65bd8b7d0ae60fe46b28179207235aa1fcd18b210648ac46e40b596fa2dec37b80931ad602d40bc8c351aca1d94925918a816b2df45bd86f71ad6024c19d85731ac202d434e86ad0d5e1a8c6b48d6f1ada31c43b684470fba18b426d909107f102d614980b4882300bca5f40b596fa2dec37b8d6b016a024c20887550eca0f043f681d11aca4b4c017858d0c751046049833b0ae659cca2983ff094a136c21f86ed269650f44e3859f2a1d017e5be8b7b026200e409c8d6300be0cec3d78d6b0eea0ab41ff83fd08221f1c36786cb08b20e0c1c295a48f8f1dd43e347afab1a3bc46b295ff01423582317c2ad1791017e6b18ef11aca2df45bd8d5f0f5e18bc2c985971ad235ac36387750cc2017c08b462f9de218bc6b2485589962852410d00d24ce005c4ec47af9abe35946b1858d0c5f00bc232887910121ebc5be8b7b014235ac36782a716da017c31747eda316024c92547d58a121d1c29847c7829a017c50747afa69a358205acb7d16f609d414082871ac2357c0bc934b02ba359492584d501691df619d829329c91d8e5a28b470f522c2a3b0c5752815003e802861f0fca003c818475b989a198239dc593116d1c662658b3e8e2f0ad414991188e2b1dd426595d88e0718ac14d814c8def1dd456f8cfa8ddb47e480a46db8e4a1c8c23d44fd8e52157c27e46d98eea1db436b46bb853618ac81f8c4d1a491ad691791ee887b09d421e46b3a7ce3b3a349c5d30b1519e68fc91868cbf0d441a681968c5f1dd450743dd808613641ee460780564e420e9c1d3059a55ca2fcc2210052170a2dbc747222d16ce1ad834d04ad16a60178775029a198413a96348a9f153ca5445a78bfe3ff22b6c3df276113ee31286b91b3d130624283d4893b187c2b644338502221445288af200a20248188001297d0e660a4850b10623bb40cb437380ae123c03c42a184f608841b94217862a1992072c145261d02d619d80432cca03749698cc3016a02c4925819d08660e641fa40ad82e20f1c28186d880a700fc13a8dff00a601dc13b90711e2d014e01f95131bfd00fe01f828104fa01dc13c8f1726960a0401f827d00ee09e478b815d18d631bc0298f3b008a16c49258485294a12f425f84c108f64494253924d0809014e10b8281007e09f403b82791e2e05740e78c6b18de0b7413a80ad0262039438986fb0b3e160464789c7072a0104a1e833b00a60e0c1ff826b8a3a129a029c20f18d631bc11587c704ae03bc02940e584ea0a0401f827d00ee09e478b80ad0262073c020833b265e0374072839504d6104c1fa40e5a87a03946358c6f03f6433a056c02f0b1a4fec3ff880310e6119c26594b500720ceca1e8041103231ac6378161265e08b406e83891e86007405688db267e39b40b283570155085e22f8281007e09e478b827d00ee1b9437a85bb09f6) (ReplayFast.packedGroup 6 0x3da460f4a89903a2c3c06e45758aea1db45444b498b22515258cc0ff10012c5e3478482961f03ac06a4affa2ea1a4a57dc1670be12be6131825b1a32129a2bec281044648f2247c48f0af91bb626d84d30dd9227624385cf19ba1efa207d3e91f49013e14086a30c3e0adc2568433125240c44688c472a3219fc10585c9009e103c44e4af592e611e2576c81507752bae01782811a3a52fa572c77b0abe1d8e3c78b492b42426c3708762956b56a46684aadac364254a404aa799961e143a684a68cd300bca3093fb04ea04c43348c2b28990a9e153831a9537059441887ac9307308c09c898292cb03e41b9490584fa4764a304305860a442a336c2910cd9079e94c94ed03cd22561e3879f912a190a3cdd0590f3110e6482896487631e7c1d884390f6a1e8c5af443987621e7c58c879b162905060a0843895331294284850729be1982543c62b052e1992509c0e12215281e846873194022fb2370c78b0f0a0d343708730940702c45f549ff982e579a4d4caf3172122f67b48aa68f8f141454d4303860622f218dc31b0f8d131e19184c692c741644b1421782ae085a4d3c7251569268e2528aac8a1b14349a2430787da0c1a07ac37b01e902f62cd80bc801f020400747c782c21f1a37bc27d0ded0f8e1f191c283971bc40e546bba04e1aea2f5c6a90bd50eee04083ba907b0b2c41e4967a4e206623a9cb472831131e3a984c70df52596a4689c48f5b1e9474e8f3702ce3bca3d2c6b71cce05a472a440188021e943d687b3134d1e964bb87a512f1258e849905d03fd0efe1df8940925f471491892bd0f6a26a2463c9a1134a1e444d147ab89ee2532200c9a313421ea44ba43bf8802250a1dcc3bf15f22bac1da8b168753281c50183a913fd0b661dc82d88ec71d8c3d58b4b0f662c3a3d5c7ad0f561e945864401925e100449845db950e176c53848c588462ac2430c02f118d217642e88c510c2284a1d7c3af12c5008601094dc92c7004c1a2d23106890efe5728af507522bfa1d7c96512ce0ebc1df89628d33073c14b82048773108c20f869887631e7c8448b450f3a2c2a1d5c3ab15320ee457683b115f50eae21283ab1531181e2c982770c0d31fe63f8a48887b10f48854c7f94e61e5c53a4c7d900642f494e4c6f9d960f1c7394c539eb209f40954c2382da04e4611483b84f2088c14d892a904b09e4b0096068a7b14f40524679904e209440d90051075135e26b8678989f27dc1b34c49806a2ef261cc42719a130de0b693a098630a0c6184c33a41e2ef2618c27900cd08c6020833b02a6040c944410b82aa041c01b850b016653bc776810b0461307e60f8d3e985b164c52a4c2794820b548bc90d91502451a4fbc03513ed085e14e8217027e0252611c56318fd2b5e22b891c9483189486c829b15ad28461aa8a108d6f05b4520430995ee1adc2d185b5061104f60ba813c818303040fc4c21885e459260fcc1d044634d23e1c7c327b1080e1128f5c82473d9c03340c583a2010409195e30406032c06080c516a130767b48984873f02cc1198045053e0cec1cf95e30b4a4fb25fbc2890502019a5f9c29f2a592fbe13a82892cce019a5f5c33b02a650625f4c16502ce20c477b439f873e4edca5a4bdba69601da5e8c13127f52f3e4188de6979305945934bbd8166008a5d9d3ab172f136c9a94b91812652d41cf94c8965305940b388311bd124260b28167165108ae28394de83f70ab469240f7867601040e786310526323c48494e9193a0e54167822b241e07eca3280ef01ed2bde35b8af69703054c1984b47803251ba314c629168d0a3e1478ab10d292b5e00f8ad696fb16345234b7b8a12129a5b2d271032d2d8688e8fdc96b344ac8bc4ae195c23b2a5abd1591c312b3e2268109038d26660158998829b18ac0a68ace8adb361c2c88db087c70f8c2b64b55853a18ac8128e92842f0a743159025042d2b7e56f8ee096a74f9c6ac4b51ab824e4a5a3c50f094d2cfe22b8ae312d92cce1569530909f08f4a1e884e965320c46f64b2790623792592c8311bdd2c26315829b1a492bde312929e95e3134c573c4db22fd2b8e56d806f0856019a570c50127ed2b7e059910d1f452b762ac936d0aa92b6e2138cd295af0b54136439d873a09ba38fc7230e3e185a569c39505a209ba568c59305062952118c23124ad2ab65568270800b16441118004959f18ac10b4acd850e0a146fb4ac99da6203a561c027005637e2002c64d000a0efc17c413d827a55322eec4a50bb9189e31384a6958300fca304abd8a2a45da55ac713235d122633a94fd106a55a479a80eb091104a60af93b90a1604a212fd22f208d04a6059803b02523bb40cb825f24e12ace292852307fd230e26f86748e03197c4618196865f1c041974ab1a3ba1b143c44aaf8c5a47da553cdc10446363a54dc567094e460488388c08aa315448ee4a978fd23e6254ac48508fa4c1c23d4a939ed23e8411382251eb12a3613983db04d92a2622387e094ff0d448c84a11869604bc16e8450917b0e0c45e81f7142129e69bb906b206d297e13f805294b724346fa435f86a60d7c22843078fa60c1a52cc5930b2e3ea252ac02f26a9294603b890d286e51aa527c35106c2095a500c41916f10dae1078a0083c30dac0f04761894a4f0a071c96901c506fe1ac81be8787056c3b040f5882e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109407c81c30572280c20e8a99063638dc593c4291c4510762b986cb1c6e258c394841d1d1d280e13a81550422280cb3387c70b6606624cbc82f201e3bc40aa89131ba22f4c69b8e17010212b42248e1d164e05dc6f28ebb153201bc4cb8ebd84962e5c9e94ebb8d9601bc20e8996964f34dc0158049130a381454780690b2605943fa8b2710e205c423382bb1c31265e70c855f112920be0aa8573280620bc6ec8ef1207245849f290d71baa376c34e82b11bbe163c30f87291d2e3aec84544498b1e1122417c4ad0102403c0aa8573132e34fc77890391c62390422e802b0c3e51dc41788711d2714049b54997895a403c0aa857328063bc481c916127ca435c15889971d2600aca3b887120963924394908b0abe393471d4997a7ca1a747788d411a8a34ec394858f1d36116c4cb4ebb8abe375a3b1c77b0ec51e7e2af879e83d33364179800d03d22112691cdfd0cd6435c36781730546380c1288dfb12c62b363529228913f41946fe8df30b2600c422e84ad010237fc30f869f208e270ca7f887710de2b346fa88ad0fca0584a6290d72c42140401c8e030eaa20cc29785671bf519666ef87290d3a15cc33585f3113e21c432c8466894712b4040845d0ae605548078d3716e635040bb861f1a623a5c69e8503094639ec265827518e2348a419c4ad1065112622e861f0892412a74dc45d095a05548078b731a8235140bb861f0b1e34c474b8d3d1067157c4194e97845a430c2658755295e1182749d3e502aa15cca0182b121ae419471b87291c9a3a3e71b866b1c5e1dec2af8b4d954e2d32726d3e5007a2d0e0aa8765845a134c3e346598996092ca298dd7154e19643bd855f1685190e2af86428ad7117430f9047089321dc43788ad0fca58842808448883b141472643398446164c3b242ffa796129c31a828b0ae61d8427184e10f8e06dc20e915716360c0417f82c1057e15ac1b381b30671107620e83a50ad53a0e74d93969c9b0dc48614e15941e1552071c15501c5228e2c982231146119a071c0e3243938369ab8dfa8d9b1b349d64de182ca059c4188ece9a5b09e40f18ed4943f026403d48dd82d2287a0a3c14711b920ce2818d2c8a7704a476e41e9906607a227ec72909fa14ec3dd4daba84e50725f9cdf51bfa56f46fb485f82c22fca3bfc85f0efd368e0b395fc872b53840d8437d851a0e541be4d93a5a63cd46614b5b831a0b445ad4d8b8ada088c536400fa00a003a6aecda50b223612592ce3d25522c9234dc6310d35167616e8f690b3933162e7926728361392482c42712092a8ea40816719891d6e099805e8e7f0a6c58486bb03a61b72030c62b003e018413893132ae51c765bc908d207e10649604657a70e06a20ddc1cf037650f22ccc657154508ae584903f02ba08aa170c2e105d21d6c85245798e36188441786810cfe1cfc2bc85988e371c6c38e86829a5b020430f92d70c851f3e3b381b68617575c3e793e3061517862f08d389a5704dc02f4d2382aa514c9dd8e0c9a43134c68ec4db036d346e0338bf702723c922fec4830bfa11f234cc041211a1a6419b83569a33064c079947e977b01045de4b3182ba4d2c04990b8913b51144d147bf826e019a392d00518dd121e86e87bf090e005c392846d1ec6227258fd4c51b4127365988b1f1399344e144812a9a1704cc77d46c9a7ce3822336c6c90cd9341e3b486cd0619340e9168b6f22a1143644a8de688d70d84a674019890e13449bf846d08d6006428692229a030a1c1448f6a81db54bc0f182c101d91206392848099f71364af940ed81da065a611c6b725452bfe4f9924b09ba2bfc9db462981fe3c92313c6b718450c36315830c88e718a42398627276d33c60ea826c99cb087cb3349a7a6fe269a671d3e71ced0ede22283b6993b36ac85b8c4691bb0cec46e90f11dda327418c8366942f0a1c50b4cdd82ee3b6a66bc2871131334e13e828100ed333e25e852a99970a040278088998b401c623485990b22074926479f8f3e4c02027c807009e1ffa63dc4291209103613e91d9011506ee315829b26290506149815b0a1657141cd814118f6103431981bb1181285e2cb8a168fbb2804aa14435887e10d41b343b98fba1f845408381077132fe07c8373806e0dca52ac58f14a932e615b86a304fa203440990b5109621041e282f4996318c4a349128995700b4aa74a998ed22a6497d4669a3d621c43344a07940e4b0a2eec7692c32177452a45398a7242ca5a5c149169532a6015932889031c8c2404a17942e5182027c84b117240140274ca785aa56ec8bc4ca58116328c428c13310a23b9a651cdf910a23caa650ce671d2204d472a4c9984f60a047044c938166578c4d44b6596ca20c2646d48f0ffe4732643c3c71da932060ad8114984735240b48d46851f173c318828e813b1adc04e433182c20cc260fc5610be12e56285814f172a20c25f6c02f02da09f421381390112201489691428efb1db43be4b959dda2e548f94b658a1601040a48eed16c919e635682f88be312ac28181350be10dce12283728be319e42f84b918c3e29e24fbc36513ed2d2e83f8eed29a2065a002c6ad0009259ea18896695db117457692528fb311745768ccc8a731f8420b87d8801f14e40074b498d5a2d22002c27f000914e64688539188d07a6111859103d12c7e2788b1e961f) (ReplayFast.packedGroup 6 0x6f405b8d2f01fe1b3c0cd93571a0e375c6e78d2f1bb208943358ddf0d4a1ca43bd89df210e2994541450d9c5e143471b43d18242320c142c1671bd106f614280ff016e12b49ab8315005206f218ace0b19523bc47044285816e2dc45b9866d26ae1b3c0cd82851a0e34fc69e866b1a8a1a94394877b13be51d4532878b16bd0a1607c8ef10d9e0a440ed8b6b061a18ac81f80db062906f60908b29190502de0cd866b037a373c6978ddb01fe0f446eb80b70da6122c8bd8ddf0d421dec4ef94750f162cd205bc1bd1b9e376c69783d11bae187c0148bc51bb216447788dd508ba45bc8258275050a21dc4378dd3115a572cb1080b71b950f4669780ff07a221f46ec43d19a5e08947788c971ba906f60de848b0da612c42ae917b07a22b6402480ff15de097c904816d1952204c4088e331c6e22e4896861f112a1a8490f81af1bce0ad42158c771c45097e7178e3b04be382a577d20b03792b660cd8d411a7a3514905863f1a7634c422e883293bf2a9c4ef41bd87a22b6477881bc95b334fc5b98d411a6a34f42c8861f1de234ec22e803122de411c13a828510ee21bc2f088ad2b96588469880b78eaa02da1e8c3d110fb1b4c08d43d19de2159c22983d1037b114c01480ff263a06f43fa816502ce21c44849047179d0f4669f8d4103ba34ec2c88031208e270c43b8285115a1784b10875507a1114e0258d351c12383c43e904a84bf097c93f41dd9a7e1a7c6a040cb8012114c06581dd17862f1456c8aed8d8e205256cc1dd1ba2376c6e780cb1533562c9058dd483bb032c24b81dd0d8e556c33a94fd0db6227e37c873a902b53f439dc5cd086f18ac81f8c4d2561077606581dd056e12b424b866b0cea53f444f917b0db6171c2e684370e76392435488151c7633349b085ea902b12b45f082b70ace4f4c27088c10c3a19fc9b188bb1bda21340a793f500ed1cee30f827b0d4619fc45988bb216a213481b8f6d1c6d10de15b84ad1c1e187c351867f153222ec4268815237a311c21b8e0683bb032c24b819b0cd6387444f917b1c2e01bc22e94c11c3218fc4198de48197032c6e88dcf1bb21a9c111914129fa37542e381dc87f31344ab441e984461a9c13d81e900023362065c66b01960dae01a867529fa12344b983f883bb00c439d40cba28219aca7e8057091a25cc2e38c490196012c7188e1b1c8237ac0b38c9c8197312422d866b01961a9c15b8a99044607742bd958b14ae2b64484836b1441077671981dd1bcd2a667078de303bb187c9b140cb806a116c70e8e051c2e296430f869f006222dc0ee821f019601e24b5c4b30ae21b5a0f4c223056e1a9c13d81e88dbf142c5a54453916219ac1fd43fd8ace222a1fdc035061719d4a7e848d12e6530423c41dda4ee2bbc0ee88b6857f073c14591b106160b0415f8c4e8617073c145830a839b31244188cc9039a524205bc39b029e54bc63b81e307fa0fec20a82bf016e1b7a004c00908a625aa521c567045a16dc4454a0f8d462e424b5d06512d5280e690822c933b2d8c292907c92d72f2c5e6848b12d637fc363917b1c06280c354866d1be925ae2458dcd241637e430f917b1c061a844b58d330092280c3698df5056e53044ce877b1bf5280e701866b2ab637ec4cbcaa72b3d25ae30f84ad29fa171c4588df5056e53fc33f8df3116622ec1228871102a40c400084650b1a290ca21489f892220d424494fd0ace17d4258482f8d520bd2229c6ef001103ae020815509a620bc54480eb09ca0cdc19d835d01e6114c0e1482f8db611ec2e686ec8aaf38542ab47158f3e34c232cc55f154e2c8a30dce190bf2382a251c5732ce6283c2c181c488cf385c2fc8e08819f033c0fe42f79c6e2c9c70b407580ae123403a8973018d002600482f6883b1da441b42f7a0ca37f46e682f71a6610746fa82270b863bc4561441d9b9a37f417b8d331de22b0c20e84671a4637ca233c049095a410411287f3151e40140b288311846383220ecdf908ba2b0c02484ad010237f46ff861f209645bc437887913321f9413a87fd1be614040348041043e0c6e8c08d0285ef373425680810cd60bdc6fa82b700ae53f4246847d12e645046fc8035063637fc1fcd35708f10c6e22e85c71bfa37d4353866b0c3e19fca7f9249116637cc2809181216a3ff4a1e8bf285ef37348a08df9091a4c2cab6889e8013054441780091bb2386c5ef8bdd02aa15cc8078d3f0bf2012c02083f91c6200ac2e1821f05ee39044b592c285ef00ac929880d10e23a4c5764009905e05542b9866b201e3bc44cb82f717862f146978dd5044e00246ed831b08ce377c394841d1bae157c3bd8b4d20ba418ca7b86e118fd10765e28bc31d790c6e0aa8d2f1de237540048ddb0056089c35385730cd6094c6e7859326ae40fc6eb85090636377c32c855f14dd0c6e2b986cb0ed207b429c84cb0e4e0ce2004c6a70c3e19542c780091d2e11242548dd685ef403c17b831b044e00ac2e1431b856e05542b98b7316e20c6c20e8d3502ee34c42338d450f3e3af469e44678d962a6220ec2b7095a1a9c11180310b264d5c81f8d3d0a1634c49808171101a4e8c438827708ce1c5469c431b8d4e350430f858f29fe34d42518e9a85ef0adc3538ef1201e05542b98bd717b234ec30d9253044e17e413a8813101e170c704884b217a00940bb82f700d6)) (q (ReplayFast.packedGroup 6 0x3bc433583fb1aee2dac81f8d750a1634ac56841e98cd60fec6b841b9801207a477881b90f764ad424e8f3a83d33bc4004866b00f60fec6bb41b980f63c42071c009095a05540718ef10372009c0f4843d135615ac7cc93570c563e84253850b1dbe05c41e38ac9060915ae0138225256a2a3c0b2935710622d7221ec02713563d5c31584a7134e142c4068ecb23d610f49fd87750f7d07a60f485f90ad62a5c7d4456ba56a12747cd41e9804e12b4040804b13b211244d58f5c83733bc40dc81e9201e102620482b704f215ac6d794610ffe4d5c81f90051b6e142ca0a456b84f20adc25692ef04461a9c9d19357207e36b428581711ac910266cc8d950b26291c437887910b620249ab862b094e365c2858d61165a019c3ba829b106e190c03741e9a01e360c6c382b726ae40fc6c4850b1abe1e7c9808d91101a1da4365866883733bc40aa81b9005a403c20481e9175e2eac6658dbe83d34bbc0f48db0881312b40408d991b2a366c2c9856a83733bc48078d87005e265a071c57302aa002425682dd122606e40f580e308124f94013807b28ee24240324409804e01eca3b8f7323d6022454f844321ee071407c816515dd038e80781b908b6038c2b98155280612b4040807b174236bc6d8856d0c3e0a1c34f93cd115221fc9f290d7056236d439488e10bde4f1c2e3886d0dd9038e2b980e3187a4f92071cd871916038a0dcc57302aa13648c591410372456c9f290d70ea2110c87b81c528ce42142044aef804e320a56cc16510621ada54cd0930b5a0362514c5d9001200546bb4a27850e2002501c4330b2e316462a8cca93bf3c342198f1693b332246428f5719963dca0a6c291029926ae7b485c2934f4d5c81f8f590a1631ba4cbcd831b1a2e2c5c38cca921347ac2a948958a161ada3ecccef19963f6a3ddc0151e711e2e0958d9f00261a94394855f16891c56144808c8c27419405b453b9336057c0cd8c2f1db632a429d85051405161607784e48a1b05b40b38d6687a3059c76e43b78d4e187c13f906e862b1a7c01889c28543123433a8af529f905ae024816a837f16148f2411999aa11fa05bc009016e0c5408c82a1037e0edc95b8dd8876f34bc6e880ff044e01ac3fd888926ae375c0ee822f1bbd0a8608c92b7062a04640df9357054203fc1db92a50a190ede07f8ca91c32184c71c42a19a7e34dc69e8ccd102622240ee8d45045f1b2c8fe41dd8ac21a9c15041bf82322dac38e4119862a19ac0df8d2f1bb603fc0ee8dd10232375c117848b2c2e377c0d1caa7034508be6ec822700d61fd4438904b0c36375208ccd2f1ba2066c07f8567298204646ec96171bbe10bc2b2896f11ee264c6144119844e01ac3fa8119090a37520eec1bf1bb619ac0ee8dd7045e1b4c245917b1bbe1a844cb422f837e07746eb8ddb0c3e0c54697819b0cd6376430d8dd508ba412c43795cb04d2372a0eec87d0ace06fc5e1866b1de206220dfc315037e077411785b10916590cb0b84b30d3a15741db8d411a6e34f46a2861f056e5974666422f862a06fc0ee866b0c3612b40cd822f01fe1434015826907a108be0cd8d411a6e34f469d87d90a0609a469841dda982452c24584850d3a077402484ad01fe08bc286ce170c2638c20eec4ad1a8234fc69b8d3b0c3e046415b880d11661a04623877902ca546a0dfc315037e07742d8848b0da645ec2588ad90aba0ede07f84ad033609a41e8802b0a1907760df84ad033619ac30d81dd01fe09a41e88003005638bc6f38561265a22540568131026a38dc1c88e23053e0eda0eec66b037e186c18a819b1a82077469e8d3b02da158422e8269032234c44198d450daa15c451442698a162d941348cc88c3712148f28045152a52942d284bd09ca175e1b085d7283506fe43e82dd0c3606fc2b3866b031108be015927f19061fd40b28167121204644188dea837f04bc5eb41198b1e42d443881192c4106260208505220e0a2c0e7937f0196460411d822f1ffa06fc11c82c10312455c1d28a81224106fe0df83668c3719ac24285b123ca011454a94a5046616162d289a682d705ac92944c5a8ca0432247c7990756004a18ac48f06290f4e2b883d288cf19d4a7e80570637123412f4315806e084e335867529fa161c1098478850b05b41424213891a1b6c02b94fd0cea19ac2708212854310bc394877b0f75097e2c3802308f21314109c5670a0a161c88084a7080a16141a7835b0426230406394168403073c8a88b6f0401046623087550231032e145831a816f002406580b704be0a8495b8d2f1b9e374411082531bb21a9c499859d26ae12bc6eb856112710a8612f92b7016e097c15080ff062a00a423381210c35119e129856722961b2c2fc898500de159449c4315a6ae0c52150d2b71a6e0adc69a82531a7e088c353893f26ae40fc3658d3d0a161c546a2425f816e097c6e88dcf1bb62a646e88dcf04f6187c69780291bb2481c7788dd484bf1e2c02484672c86122cb0b869d298226ac905825f1952385c1508e329357383c70289ab13b1119e33589df08ce25ac25a4467890a17e423389991c35277e229811306291e2e2568d411a6e34d413d86a3056e07a469f848b2c2e53046a28d3d085e30da0dec6d11a8902de0cd866b016e1b3c0de878b0916556c8bd8dd71bbe1dec31f8dcb032205a45538a268f17) (q (ReplayFast.packedGroup 6 0x4fc3d091c326e22d52007c00f019e066c04c8009010a038c726866b0c560a5c5bc908d00c2129c20c87dd09060b6c261836109c905068458b20819f07ac007409f892e4f52007c151062a003c0cd809901c6075c067845d1c9a12b40408009005e027c1f5814100920b84929831d063e2f8a0a0c0cf0336026407181d7001e0c5400484ad1c9a027c1f5833d09161b6c15b917b05fa371c34e8c7b0f3e01dc0a08d6a867b033c0cd809901c6075c0078315001212b4726809f07d60adc017866b067a0b844e38d10867b026403d802f176a15cc0e7804102ee35ac980880d23d621c4b0f946108ca1294283850904ea334c2c6931506790fae04c807b1982366c0aa829f02ee3b8214fc049005e05c4182932315de2a3c13a813701f2087cb338076813f02646dc8d0505c201ec7d1400f833602640718315053e033c0cd8099001200bc2218449001e033c22184490132066c0048575019e063c30f8e4d0cd615cc0aa83eb013e01bc2af877b091603ac2278b2287d711745fb847d284a1ffc26593b307d515d60678443089211745c9848b02ee45ec6b0883300dd112604c819b001200bc72684ad08920adc1408241174e2e8c66544499c9a02640cd80090bb2075c0c78d97196632bc65a86f08887033c04c819b001200bc2218449001f52fc40387ff1172003a224c443019e02640cd80090c3e11742ba8049258e075c256808102aa112465d8cbd196e038476f814108f915d622180cf0132066c004861f08ba36645c9858f06ee291c5fb886f2b9605046b044438132066c00480cf1c9a12b422182b7050222642c24443895a02046cb8fa102aa112214fc0cf033602640bc8008819f05440cd80990bee033c03293e4813f1b442bb84470e4251441e185750e5a45ec25286010c12162c8fc400197ee12b45cf8b9b1b4236540dc804f056e00040458cb9013d033e377819b013217dc8078e4d0cd60024067829f0ae6110c2fc86d7184a190c6da87bf00dd190e3358ae48bf3066c04c877d01c5110e807819b013217dc004829f17ee033c07184430f7e32b40338c8d19b9110e5d08da11b2a05dc15b8d651a561caa14fc0cf0132066c00480e30bee403c2fc829f21ae258c2218e4d095a19ac2b9815b21ee071407c816515de36bc3ef8db48bf3033c04c819b0012403c86b819b013217dc726866b0ae6055423b86430bf23edc00987df8ef6157c3948b4c8c8705540cd809901c617dc256888d0fbe2e840bb8db50c8635923efc02728ed17e685a91eb0512326c8858db4819f02640cd800901c617dc8078e4d0cd636b47e985730f7e3e5c9f286d505163f644b18729019e344c4ab43158336026407185f90336026407180371c9a19ac15042e1805e117415b84ad0102494c4e3824105c2203440988711172119418a92268fb3187c68447bf804e271c3ddccf30fb11d4607c8ce48de3038423e859f9662167c9a546eb8512284a007c4ad001d1ba601888a2867300c419c459d80c6167204ec4ab013919b67f9866c828348640a045579862314a251c35913ed06062b1818082bb1bc40ae447794ca2a6208cc4850231047e14b811e875f0b74a1c4301894a38b217dc6b9184d08762c68348833b1f6c1d740bd817a40a2062c6eb01890606354959482bb1ba455e40cf839e110c0ae82390f0e24ba010c0410ade4f9428294c121ae055412591072ce6500c25185572a36138c23a847703020d9c0ce8021043a0c0417d80cf038d0bfe2b78505220e435c145937f094e258c3b082ff09c2056c3e3474da696091a2fcc2452cad11f65fb910a889f426c3c2874d0a550c462bb844f0daa11f418845f781c616c4335915b0c3511ce9be84728bd7427c8144585848236da236c48512e62a54021846d097a16122bcc77b14e915b635287290ef626849f989a48ad71ca4845447d8fbe17dc3f0431b8f6e262a071c00901c6176490586ef063611f42b5856d0bf21fa495b8f248adb3c346218c3f01c22b022b5cf110bf23c7a23ec0e306361bbc90580090ad615b42bc86c70bd62b043ff90052062011c24586db08fe11f4aad889e8bd7482c2bc86c71226312c40a8d728af300bc2568579056e280c5608d7d100e125c45c94fd22f6171c7a885eb0d523d0c33f86698c3a4f4a2bcc7e91e4915b60178d711e1a31146218c3f1882332c5768f168ad7482c7888d771e3e00b401a849704f207a4363955b0ad6203454d8c468ad73c4401691eb011a04c43818ca30a1602cc4188eed0cbe065c96492ec86371bbc90585d9001212b4369831b002a3c442b587ff0aa63cec5b5880b1e5515ae9059005234e0594418811b82361eb218dc8b10dde482c5144315899a133c2bc41b99b2a2e6c5cf8ccb1b61038e00484ad01c606e418a8ef10ada0c6c01389ab0ad63c322b6cf391e462b043ff93570c5640147a084a7112a311a18dcef1062a19ac2b68409006a0c6c9778c4b08cd0c6e01a866b18b63c7c13c82230d4e33640238675063653f22b6c3150cd60dac6b843159de220f44ef802d062a10f66328c611e92332c7914315907a277c01681e925de3c94143831483d3316462a8f3b19963c7a0dcc0091de21eec00481b903d23bc401384ad087a089495a8a8f26ae2a6a21ec6cf0cd64d5c1488d070c563c4c1288d9f159a3c6a0f4c0091de21eec00481b903d2) (ReplayFast.packedGroup 6 0x20c466480b302920e843b2870081cb435424984911b36360c24e8d9881c3038404c81f101c202bc076866b0132033c07140e181c2012493f87f510e247ac07f816b01da02bc04c8157016e03940c4415790024fec523922704ea04e42c684cb0452019a076c15703d2003c2568099056e03b400441e982ae02640f481f1810a00220f4c0e1001e055c0578f250c3e312c047802b08ba012404c80e31bea06fc01c92c71e4253043b2813109164c6c21e41bf839e33240a4851116c9055e070804924fe1fd443891eb005612b407f8c8302ce05943fe8ca902d602bc00781571062062604c80af01c205ac01584ad01fe320c0b3808f08be14ea0abc02b08ba026405b93fb221604c413a8d1b15be04548238ae107750536773918d1ded03860c280af001e12b404c8085004e053407181d702ae3c7c62d8c5518b207a462b82b7007e271c2e180e10082274c4fe8f39043e03e409886c70b562ccc3a982b92296384c65181f116c9055e042809901c64a94042809901c616c401380af001e19ac21e89c7011e01120a6c0af004e12b407f931d0242274c64187f5056e05940b391eb029a3e5c76d914b26ae54bc23e8064829b02bc905814d090a4b14031825329822a4c499414d890a02bc3359571241625aa076c03f048102be11e844301da055c0578185037e003c04c81cf031201ec61e935716ca05320c4c1cf051601042ec82dd031219ac5d082c1047236c49e58da10c3e1a7c09c828906c6022c2c68807040a22b464d86491b6a1d542b880d284730a2c020823902c2217c19d8d930eca08ec5448882847b02bc020815701da110c0c281bf01320a2c00a8daf047e598493e9151245a4f2c6d08db10652163409c82890c3e08f40458db5100e15c4456926b01a506260978b9c82373f5477b8133265903b60df80ff030a009c057800f095a19ac04c811b02ae274c64182b5211a4a8403d80ed0f5a159c0c44157874602ba08dc1bf01fe02bc0c2800f095a02642ec801501da1b4c608809902362bba076c185037e03fc22440af837e055c07f8185004e12b404c8ef1089e02bc076801519522664641807b02ce4d5c76840ed837e03fc0c28027001e12b404c8c8302ce1eb49ab8ef6815f02bc2278ef102ae06140df84ad01420e740b38ecf093a3bd2057c44f1de2055c0c281bf0132176400a80ed08e602bc67b8ef702664cb47ea84c582c21d92239c099030a055c2ec8015089e3bc40df800f095a1b4c08d839d804e01248d39323101a04cc8f585531d9d03b604c818502ae176400a844f1de206fc07f800f10a24cb407686d3073a2edc7f993570b3633b421b444f837e055c07f81850893009c25684fe873b009c7b9807705064cdc91040ed953e200205cc14f03c603b405c87c681db03b463b429d890a2a54a5286db12e611bc07784bd0e260a72146c28d0739110e031930b02ad0e8e119839f8cd601121b1c08b067b40049e641fd95fa07f218fc13905120c763ab90e0857f04e484b8714847b0a244328c9a82af055c0c280990cd608f415f86d31162122caad917b0db62a9c336920b002a00b46d88db51b5a187c14386a10ef6439456a8757051a368215fc157057e18ac14886cf16d60c343b78215094e2ec4285889c857f055c0c28099002a06140ab823d057e3bc46d742bf895a12349cb94fd21ae12d47ed94c10b8e3f7c34e861f27a23f4c3bd8771100d08f60ab823d03090946aad863e847b012c04c80151162482c6c34157847a0afc2ec8185037e19ac31582911a0e4d5c367821503b62dac1868d9f04a2459c2c6878b25fe055a18acd25172e08a215fc23d0bb219ac1198485152a010ca52846f09aa0afc08c84e506c21b7215fc04308de1b6c239423d8bb2061404c866b00f60afc1fd823c857f17643358043090a2a54a52846f09aa498c2bf8581283613942538545096508f66c3849d1b6106fe0c28085001e026407181bf057e005479c823d24fa3cea11ec00f037e0afc04c8185047a005479c808501c6316462a81d72cc21bac79542bf830a08f4042809901c606fc0078315057d07fe2ec858d187607fa18ac5d905ba244c256908d03b60ad42c690a5101a21c45238c5b05810afe11e85d9030a012403180850132038c02081bf001e12b403d8f3b0c3e1a7c0e782bf043e08ec8799243098a1fd43f9813123d6401488590a505120ad4795923506764d2c319907b01b10afe020943d245a3cac2c68289274d08f60df8185010a0264071800f062a005415f41fd847a07f44274315830a021404c80e3037e0b74489800f0bb20c549858b8505834c2c3678041039e091c160886b09890c560df8185010a0264071800f00f60afe9858d76837f0614042809901c616c416e8913057d01162d88045037d0b86289851529be4efa160c0410d9e18ac0ed8b79211a091c18682c1094e16d42d183a3098e18f2086c39f23e60d941a9810c857f011433581bf890a529430d81bf15290a768bf895c843b23ec10bc8f3095e23da0fec6d3092e18640fe41ff8b1a08741c081fe83fb08f4020828b039e50f415f8639236230ca0c2c0990c25055e6d78db5159a36b209fc86f244d033e020862b052e2de484681cf140e106439885a30b6a0b6ca1e81fd06c60d3c10c8185098e129a030c1570c560a74812821714d60254ab982710d8e)))) (q (q (ReplayFast.packedGroup 6 0x2e600080811f3a023c04c80b8810302049f380e081c748ac242956f02ba1b6c26a8afe81c3000404c80e119fe06fa070c0010132043405e8bbb037d02f6000809901fe20041448ce7037d02068e580808173010c07640af80861214ab786db08de137426a933126ca0462040c0010132020405780ff10020a1c6808c9f017102be6d98bb900860a72040c09909161b4c128407584ea051c5fb404f8aa647b4199400f81fe289a000c0010132002404280e3015e19ac06780010132002404280e301c202bc007866b00ea020405e804f00820c2a027c497056e12b436d94fd00ae0dcc8bd85c721fe04140278ac1100e22e43ec8c6b1ea21aa463d859f00ed013e01f80851e76315462c8c57009e07342cf8ca4817b003c00080af1896026400480e1010a038c03a8081008219ac24694fd00ae19d412f800f015e038400080990012021407180750102123402b90ff1e3e11747928c4b011e45ec1b9806f020a073401c8833039e167c79080c7148502066b98b7f170635f46bb804f158101d68a08d731afa10cc2c68cde8077480c01d88a100e900060408b1d000205ac04c80b71546020407080af0cd606140ab829b019e065c14d90270c5653f424680570cea120481f84c3017a161cab987a12a85065e6af805f02c209e44834157830a00040b58099016e2a8c04080af0cd6033c0ab8035032e15840b68ccd101a20448f5912d269a30e47664197856e19aca7e848d00ae19d42408b9926ae04ac23c890503aa161c34e843682af000404c80b71546020422f80e1015e055c6af4185a5c602020b5c099016e05aca6280af011e0204000845f001e19ac04c862b0536033c3ba81610e061d9458488370d8e180c0c8937100de1e1448a81331dba3b7c0b6877b0e5228ca0b5c099016e05ac04080af0cd6065c067808126ae02bc000808100ce04e401a800f030a30c40cf806f0d9615c42ee419f82724fec402912d13060f4411a4197813202bc040866b019e05ac0578035011e003c0c4c09901d905ae057808101c219ac04c8d3702d6033c6c1416b81c202bc000808108be055e95b8408810302640c480010102026405b8aa302d603843358197033e35ac0e7815715460adc03b89050d3a1aa49ad85711e11067e4188165188e20348f594611092334a0cbc0010102026405b8aa302d60adc07081971ad63b549778279269a3c0c403884b01ca3c24217882e832f20c40598165188e20348f594611a5a334a0b5c09902d60626042861282d7000404086a30c3e0adc2568099016e00bc2088433050224a448290e50312201c2ca87d911a2212c2e487391eda226a040d065010208240b540818102026405b816b000202bc0078fa31f6a3b84285883102923bb40cb80f30ce90206057808f0102067c0988764833f02bc04085670c3e05ac04c80b7000200bc0cf84cb14964d245fb875521ca1a749ad419f912e0002040c099016e000430f816b006a1174057800f095a02040cf81310272019c0f081850b2e0a1c9e893cf100e1ffc26588ad0fca192c2808f9483c300d40dcc33b151219d20cfc099016e000430f816b006a1174057800f095a020498d93fb100e1ffc40288ad0fca44b428087e9030a06e42658b4b033e15840b68fb5035632fc76f419f811e32d47d0859f00ce067c64d806e8373000404c8897016d067e0cf8fb501ca3b7a0cfc0e51f41061604780991eb23ed40768eca82d70384057800f013234dc6cd8b9302d603bc6b0416b81c202bc6cd800102663ed498d8d971b32053624594c081df53140a481bf00ce2fdc1598139120d039624b917a80034194000803501de084a000c00101de039404c80b701c202bc3358409019e361a077d2b70001039633580432aea1214a528a952ae225cc36d846f09aa03bc01e8495252502ee0af92028003039405d80e1015e003c33580991de202dc0b58041000236c467c846717d2311c409884b19f2019412284972ab63f5415b8099287a06fc108814d10a21caa000c16b0082026405b82b7095a1a8c1408433125206242c6821f0e361f64a7585c70bbe00040c28cef19ea06fca1e804f1949061624b86150c2e1b449659182800300045d0859f1b5d05ae04c80b702d600d40c28cf71ee62fa40168279188e20348f580ed2a3a02320c2c099016e0adc25686a3193210cc49481890fb206142ef804b005a1eea0c2c099016e24a425682b70d4632640c487d90416171c10f84330b1a05ac01a85d9092e061430a861703c200f436892cb02c2026407687650f5a0644a0989e3085e342a0c4c8b3117622e48f5884d27fa067c045418582d6125c2ec8929043e10cc2c68c99056e12b415981850fb2171c10586150c2e0784368931715b6115c5484185895a22cc45c91eb27fa4f446f0416b9a76361c01681b882af0a4c6c994fc8177419405d40e5810a061205dc0af0cd6026405d80cf015e038405d8099016e3bc46ca8035195a003c33584671eae00b401a808f0132125c363955b1f2e03b43818edb0f62214412a40bb815e0384007866b013202dc072804102ae36546568f9b037e3b6c2338cad011e167c0338c8d1f2e0dcc46480bb0ec9055e057808f073d0396047809901ca36547cd8f57006a12749e88f99100e1ffc24b88ad01da3b6c09988db1f2e1d948bd816100de326c03340eda98a) (q (ReplayFast.packedGroup 6 0x644014800102520584481815d039a0a6478081211e15073671e8e4b0243158435781208053026400782dd017653140c48001025206440b0876d0ae233ec2b889231206585c2b08029026638f20c4c16107fa1db4a608843229506167858ff11f6a3f920b5cef911323c120aece4702663c1a094c16702da3c02070c5650d5e479a05dd15920ca003c07081290256109c16e81f30176472c00780990322038c58c828481c7018c16e891d23a6038a094c0bb001e03fc070856102da4824408912d035e106c56d40bb9de205ac0078185017606246dc8dad1b12165c16e809902be04a408981911ace094c22d8db702ce05720c4c1850176038400780990ac205b40c480770be204a46b541898ac205ac0c280bb01c2003c0b682dd0132057c09481130322094c22d81890be235946b48d5f0b1e05720c4c2531aba048c50d418582d6038400782dd075e0acc0c281891a7a36e46d687e91b11062604c816d1236472c0c84185801e0b7407082b3075e12340c2416b9de203840a280e102d601dc00781891b7236c45f68d4082d73bc4070816b028b0a540e7912f224a05144d1419f82ce307a0cbc2dd17ee09fc69c416b801e0b7404c818901c2472c0c8816b224a146c8648adb08ae143448e416b81320644077819702d503be14c80ee82d705ac69d418581c2061400741899f9e19d20c2c2dd11ae2b6c22b8aa081c3544c070415d8446286a08dcafd01ed038677880e081df017c1928d6681c303bc8e58161001e065c070815d030a01946d8914b023506168e5816122b202640c882991dfe32a46b5415d9c663504720818500921c6452540e1813205840cb815d050206240cf816701c204cc5ce8ba11206064428287af1495067e58c8d6483130a04208889910060c4c0c44197828e044a0c4cd69175a3ed43b28db682bb058404c915903220a14089891f02d638c471786ad02b905ae04c8191050a065c48f82a90d5a34f40aec5610231053e2a784a6805300a47794121923e046649184af124903be0b0803529fa19d424687230ba603bc1fe84e12ab600f41e040ef82c22a2437c833f03c902e62b2821c815f44b4a5d40758ace02e2014cde91dfe55ac77e400fa0ca00a400780011c3e01d469b80ff015e38649e98567238e452c037869d0d7a1a1c2b2821d2a362644532844b246102be6548ef11c2d01d6007802900ea00048ac8e1e80eb00a400780011c3e387404c8e1902da01d470b91cb032212349f488d71c3601bc2c781190e5228843018a2480eb000470f8bd3011e20d4ab484d70b4a03ba014c99b0052003c00080af0242000472380751a86521c3fa8871209621f472140758002391c2b388b121ae390c725858f0aca1ca403a40af800202bc090cef11c6902be0008e3d195202bc6a14029872e45640868029001e02648e581910d7e0482089c48b02262082090c185050a1b0c0cb812102320622090c185029e04840b5815c832f34fc6548e38831335146548e3e82331ca408c41218d8615c409041859a8232a471d416b826a117c9f38453208e21bc46d8e39133234f20aec5e1195204aa0a7cd31195237a2090c44517f251642e28d1e8233163c3558a3120b228ba089c48b0b7900a64cd802881c703fc4724029821a003c7788d3b01fe4564717812100521b2205ec0930781020610f947a80eb263482c8988801f003c04080bd1f3601d40008faf091a53f408c80991f4618fc7da8ee080eb003c04080bd1f3600047d78cc1011e366c65480e11f4601d477040bda28202040078d9b01fe009c09081131f45020604c807b001e0004040848d11623a0cabc8fe0810302040078ef101c236c2040c00f00023bc467b8cf91fc23bdc6d880ff004e04847ea80758ace142c3d7939a801f0004007808101c601d409994811f6a4c6c402912d017a3e847d5856727a61234a7e8685096102f60008497081e159caad80e5017201bc2b294fd006a368c2e685a712c901d6007808101c6000405e815d00ea04bc24686db23963b7c0a7889880eb04bc6638ee31f56142c03a889882bb117c22d862d07dd055e7af8cd71f5502f604093e902ae038c0008ee3001e0204071850b0002331c24b812f005e53f433a84a701ca173430e806f02ba159caad84e10d3a230418f80bc82bb026413441578102003c071800127d21fa47af4081801e0004040813329023ed498d8803217a038ca438d9d1b32365c0a3c6bd229502060078081143e18c489293d30a163b746548d6081c7287c0074081801e000450f8ee31b3a142c024927f19521fd4b0f85671f49003e0718ef1001e2bf4040810d195a051c39e814f81ee2fda0a3c13301161ffc24694fd11b63e5c08cd55b0d0a4f4a040c00f1de2038c0408edb021b1b0c875400f9de2038c040800f021a03846ca410d81c64f9c07180811de2003c09980e11b0e4f443ff88db22b236b2007cedb1aca003c35940efa7d24e5a071c08100023bc477c8f9d000203840578db281c304cc0139337010d02f60a780668173125c8c240818132020405c80bd01c2038c65681be81c707f4070cafd01c502f6040803515fa062205cc081000245047ce80af91620fea040c0850132020405c80af017a32b407740bd811e038a057c0b9010202bc6ca873d163102beabe808f015d02e604080011f3a367405c83dd0179) (ReplayFast.packedGroup 6 0x3804013809f0ace1414b0f87f5253a31cc63a80990bb2089c95a8f271e320b0403d409f8052003c0008f45001e00a4000809f1de23cf204fc4ab0002003c0148e01013a35fc013809915b24a8c1828a8f101a203c13a803f043e21c47698f27148e3c6461e8015008207fa04ec001001e00a46398c75013a027c1fc8f3c813f0274000800f005202ec7a58e011162125caad869d0ace027c7938ac1100e22b401f8f4f0ace1414b0c87550cd2192205dc001001e00a404e8e0118ea02642ec80bb1e4e4bbc78c803708cd02ee0b9807a813b000400780290176000400780291c0202746398c7529fa036c7a585cd01de3d3c363843681df00a400780011e8a02747938e0115821ffc06d8f4b01ca3d4c2af8675103a137c42d8807115a12ac04c86af11923c649e790370996128436f86b70a7d036e000800f1e4e00fc04c92ef11323c640678f4e813b000400780291c02027405dd1411e79027604c821500f500a6778915900521af44f28571051d00a604c800f013a036c8e580291af63ce47a080150d6e3c8c01f83048053026404e80db001e472c0c880ef0d7200a48fe84fb0176009c07b8f211e8e046e39486b1134103de25586b7151e24942f68926817702640c88d791ae6360435b86b1124900a601c855b01ee02ec79b812b256a04dc7898029263102ee01384ab0d6e308c547880d044a21c405d871d1e2102ee1828a4704ea02ea07bc55b1aee35d46958ad10e3a35c2077c00f01de03dc08d8f371e860aa4790411b804e12ac35b8c23151e2bbc406822710e23c7c825862881ef35dc6be956b1ae503be0078039013201ec6bb8f370f5a3cec01384ab191a2a3c795821f044a217c78840db9de2036c90b80ef01b61ae431289e50ae2059a077c0db242e003c6fe91cb013a34cc5618dfb09561adc07788531be903be007809d1a66472c06d8dfb0d6e12ac6fe8ac30ab62a3c112871d1be5036e712800f239602746999159001e37e46ff8dfd209621bc8028c231bf502768a093e9013a472c06d92170d72003c04c8191042a03bc78f8f390f5a003c24688d714461ac479f40ef842a1ae43129423001e123433a94fd11ae1be42e984fb01de00fc18b91f681df02640c8800f1e463c8403786b701c71ca451240db813a003c6fe9217001e027435c91cb013206446fd86b7042a37d424688d714461ac4701409da7d24564071810d001e472c01c80db1e3e316c79d8f391e6e3234795811b1e224f442be87ff001a401404e40db81c604348e5800f0072036c01f8ac123ee1ffc41e80ef0b1e319c6318f4111b603dc3e440ef806a003c01c8f4311b604c40dc84ba81b702640c8800f1e4a3c8c790858f0d6e449428380da81c7472c00780991bfe37e46fe858f0c6244949e98507032237ec35b80db806a123433a816b144209240e780da801f3bc40079357001e2c740ea80e3001e049c0b68001025202640c881e502ba03bc28d8185096d03be000829901de3be46548f0083cb05b401a82a083ab4adc00741858d9606142b28922830b0614725416d801e207c2b3800f163a3bc40b641af8a36129a0b6ce25001e207c0d78099024e064400786b90ae213ec0ea845715c624744ba897702da0a143d68a77025604e42f3931883c3459c33041d58d7218940e6d167061906be00781a78d721c0a0cfc6250a92129a0c4c70d0afe17020b5c67508f253f20b3c48b1fed05760008d431c6a32a471e41278a16038e81f800e8177163481940798bce2c12014c58d251d003e832800f0052049c669816b00f202ec000815d084e04e40718f071b8a059c07f82a481c7049c00780bb005201e40ae813919a6022c402912d01c614148a594c10d3a19a40c440e3801e109c093816b013201e401480bb000206440948cd101c615846dd416b801e01e401480bb0002142c0938cd302ba04e40b5902f2296530430e869d03122c646e241898ace00040458b19100e22b43248755090a58646d9416b824e003c05d802900f2057409c842719a600040458805225a2ad42b08b191b7505766698001163236a2093c00f05ba01e401480bb0002391c6a18e2b01fe109c13f81271c7a159c8a5869d02ba159472596171c86089c8c791ee82bb25bc8e988f6824f03fc2b0816d24124cac0d74079824e00a405d800f000205742b38035228201e46698189084e04e40b58f071fc2059ca408807100a212c896848d00ae4d6c57d81a7035105ae09c84270116201c425819f02d61234aad8057034f1a740d3416b8272022c402912d100e2224213800115f606b40b5816501ca546c78587792b4d067e0458805225a00040d494bb02ce05ac0728f0a8313334c0008eef00ee3eec0b38133282222644028fc9225a039456d919d002501e601a85670a0a00047238def1c56109c13f818923021234a7e805726b6169c03c4189826a059c5f285670a0a03e40d48827216a1d9425380c926b618749a4869d21b5057609380290176003c0008129228205746698189084e04e40458805225a45c40d4856109ea225c7eb41899dde04ac7da8fba82bb00046f78e2b033e38f2093c15d01320524093415d82ba00a404c80350166052441883990dbe035432f80f125d64a2c039415d813204140a48399024f049c3b2412185ba248c2b88adb15ad00a6a8980bb001e0b7404c94c50312))) (q (ReplayFast.packedGroup 6 0x15cc04c8001000601ec07b82fd007a04a45a180d681ef003c0aa80990002000c03d802f0ae6122c094804901ae1414125961f09961fd4a1290b100d20a0407c821f17de055a06bc0030002035c07b8fa481af0a0406b8aae81ef000c0078001198e3eac0ab904b02ee21bc1558ee28147000c0008e471c6a03ac05180010006387c007900f1a86012432a86ef1c85028e3aa80010006003c2b98e3508ba2f94093900f1e2a435c34e8d431c86392c024858f20961ca443b886f115a1fac32285f30c3a0894ac18e11014637ba075c0f7024e05740758065007a000c00780011f7a403c77c8db3004e04547ce94bf0ffe40141e381411fad04560008003001e403c6d98fbd1df23c547ee804f1eea008461a8fd7191a3eea075c15d01ee03ac007900f0002000c0078fbd1e0e00bc6e2945302aa132c86184631fda0aac43740eb81ee049c0ae80eb111623649a440eb801e05e4807803d0006000408a848b0da21fa40bc945301d6132c4668f5e82bb000c0008e471c6a049c07b80010006057470f803d001e403c6a182a91c864e3c24586d11c22514c0aa90c301d505760018001001e3c5472186d51c961ca42c7845d007a1a747de900f1bde350c024904b10ee21bc3f585f3044a3844051c0a305fe38f2051d005095605c40518b688283055444541158006003c0009453099650941408bf7031e331c0ab833b16860452094cd9d2ad63702093d3e5001d04560e7804102a60a4ca1e8a8907fe364c2d983831105000e001881f01ef15cc00740ef8e521ac45414003801e0544001409d8e52157c4c640039de2456400140298abe4802001c0030052003c2b9900f2152279404e8db11faa3e6c7ed8227004e12ac547817123963bda04ec00f0ae62794854900f000600a407b8c2501de049c04e81151b5a36d48e5855f0e5235946468da102b611dc0a041279b5e3f4c024919f0ffe401495491cb1de904560078573013a36b46da855f0e522d142d694f728a503be007900f0ae636546568f971f3201bc02780ef0abe1ca47ab827512c62632077c00f1b2a3e5c7cc80492216013c3ff8f57200a05dc9548eda815b29bc82e8b44800700a40b6800f0ae6403c4f280ad22b2000a056cd3b1c2e38c41138e3313e2116c129893a800700a40b68e17001e403c69d857313ca38c41138e2f095638cc3568bd917ae05dc6f383c702e22034409880f151e206c42590bd000647bc43380ad01f203bc7118211075a0be2077c15500820ae4118932f17d61394376801d2881036e09488790056012403492430fea04c48f58115221500a60148e4d001d00a604c802901de01ec00780db02ba049c01580490ae627947b480690fea1fcc8f5961f200a4d342858c871ef1049e03187e905520a0402581271c4104a64048bd102510576007857313ca035e015800f008205540948879244e132c2968507022a200407c80d701b202c468a411584ea04546694129805620243fe910b253a42c413a875119a5036e04c802901de01ec031812902ba3d7495a80db1f510576094809900f6003c3f48f590fd202642b989e50c5a291c43791cb0e4904a6007809900f6018c0948fa309560faa094c00f005615cc4f28129101a47ac438910b08fa09d46404129825221e48258fa1197a0f1c0bb8ede825300ac02488090ffa442c23e8069039e09d44f540f7a29a003a077c029009204a40778e0f02da387492d87f30c6240140b993d31c7503be094802900c6003c07782dd05524e3c07b804a81df04a40148049001e03bc2b789e5005615ec23288790ffa05740b540ef825200a403181850d7e036e24580db01de33120c2c129005200ac2bd846510f21ff40078049215205ae70290411c3504a6014812902d600ac024800f1c8205b470e822700d21fcc80281731c760aec4ad4173878e472c6f6416da152003a094c12902d7122c00786bd05f904a60148129055201045ee8bdf001e15cc0bb8deb16860aa4024800f02aa00ac71c84ab078e05c4406880f190621c485e80f9229a118c89a82b908ee132c05889f4825304a401441678e5226320aec6c32ca104a600790a91c362d5c825886f200a003c85492a3078e2f22093c58d01b503de24580db01de33142b789e481df1b9493440db891617542e786bd1e624064308402981b600a405d800f0ae642a44f280ef1b1a188c6cd40ef8052003c2b989e508b6036c05d9159001e15cc4f2862d2bfe15cc4f2862d2152360c6cc8d97050e4534616806f02621ca42af84771681036e01480bb001e350469a8597006215cc8548d3713ca09ec69f845b04a6481c1118b490c3a29b49e986c11a7a157c6a240bba01e003a014c0bb005218c406d93d31b71036e0078573229a27946e38dbf0abe1ca40aa8477131900a605d802922b200bc06d94bf0ffe40141408899001e15cc8e589e51ad236dc64693010e2e369206dc00f02f2365c0e7800f013215cc8e5914d13ca35840378d9902e2157c394804102aa11dc06d40298176073c0208b710c62003c04c857302aa472c5a1914d224a34c469e8d4502e2157c0148d3f08ee1ca406dc967145502ee00781cf006e12341f3816a813f422c59b409d804e467c1138c7c80531af42e7848b08f61a54a0d854c801f4194778809f0002003c014809d029a3d2a04ec00f0052000404e8d7f1e7a) (q (ReplayFast.packedGroup 6 0x135e05b83a2862b0c5452e40fd80620e7c23d80ff07420a7c11284850c820e7407e8729062b421c4e740fd8742121432080fd073900c614f848d29f6171c05b90d507460d1cabc93e911ae00c41cb83a1073a088c2c986b1116d082e1408bf727ee107a049c20b062a024c2da92da89ab15943578c208003000467144c38002328225dc00116a512b6000892c8957000459744a180022cea24ac0011819124e0008c088923000460544898002303a240c001180111ee0008dcc88e7000472f44718002355a237c0011ab1119e0008ea088cb00047454463800239b2229c0011a99113e0008bfe889700045fe444980023a62222c0011ca5110e0008e54887b00046e544338002397220fc0011ca1103e0008d46881b000472c44098002395a200c0011d110fe60008c0687df000473943eb8002353a1f3c00116ed0f7e0008e7687a300046a543c7800235221ddc0011ce10ebe0008e62875b000473343a3800237721d0c0011bb10e7e0008d2e873b00046ef4397800237421bec00117890dce0008e5a868f00046ea433d8002376a199c0011bad0cb60008eaa864b0004746431780023ae2189c0011cdd0c460008e94861f0004748430b80023992182c0011d490bfe0008ea285df00046a842e380023a12170c0011d0d0b1e0008e68858b000475342c18002354a15ec0011d390aee0008ea88573000475642b780023ad2155c0011d610aa60008d54854b000475942a380023a7a150c0011cd50a7e0008dce853b000473f4299800239f214ac0011cc10a460008e80851b000475b428b8002356a142c0011cf109fe0008b7484bf000460a42598002300a12ac00117f509460008bc28497000460242498002304a122d2e7195509062548140847f0d045a3423d85025514326423b957e2aec27584e9138a29945624239827211c206ac01d002e03520b6c28102d902d601d869d0972000434e955b0d4e1a8c35485711d663adc75684a9016a17a405b40b5800215c49828ea52ab63ab417e8e71016a04c4292852702824a9c72f40b5800215c49828ea51836306417e8e71047202d43ba801308ae2b8c09c8a04847300042b88c1b1832132c2918b970cc20b1c332403bac1e530401d42358eda1f9a01dc03b201e18fa01dc03b00de15c480780011d0e394473181910ac223720d7cbf7169d00ee0008e870ef61e3c254866b0abe00ec33a900f0912374426f82591d0a117431f80011cc63a1c0c88e51026605a4a5c89e9145a18740d742318b1e39ea114c66b0a6a158c3b141fd83fa129a065c04101950866ac9906b08c5084e45a854284171bd437185a30c5d07fe20f937505b507f63b081e90aa907c6504862b061a0cb413841e98a1e1b120b9d06d02e50576350877b02b90796129806914ea1b8484d95a114e229cc3d48a4883ab1b2c0c741b98d52491a0c7c62b05360af20a1c6cb0c5642345bc8297150e2804331876b0ebe470c020895f0285061688a82910d9e0c340ed870d2c560c444ea86cc82d7187c0b541738b1e58820b8d17f19e21bea0b6c08b200221020a1d08d039e2804011821905b50116141813713f9006624286db003213449e980452ab646240a1934882d71a8490f415dab462694212909b27e610020abd3c90fb5052e0008eae828315840b493fb0ffe201442d912d02964d4444b4127805a0a1c2c8833d0119045613e922081f70ad44ff40f782ca493c20640eb8d464382027c2ef0cde0be200dc6c3224e18c4162943f068e472c0278a8122ba444426b801b2949013e3618631009e121446b40db84fe19e205dc3910175035e35c8064817704e418740a38d62549204ccdab14a101a6587898480c3018c2bd845b04a624ec0318c1c809f449c162837d051a1e22024c2a305c100863818d38801f0f7c4f640039ade1d5c6b140018042000424f80430006003c242956f152a1b6c23784d50b42175c272964f007a193c3a740018132018402780690092000c000800f0ae63dd4010917325c63f7477c83330fe640149ab83c71fad0126007857300920084001800122e6028c95f8f69009643cc92192e312b61fcc76b84cb200a04dc125926d255204aa051c00300023d7c95a8faa80c30084001800f000201a405180611c69028e034809900920084001800f000200ac02781511c22387c110929d0fe64d5c8028e3d01f62c9204cc003001e054400080bb1a8636cc0348d8f004215cc0f58d9d25de45cc6e040698042000c04c80cf009f003c0f580219de200840a8800e8043028c05d8001000603ac0348db3004e3f843aa81270d3a00847ce8281297e442487287ff0c3a4014ac193d3234e3be40b88fd68043000c0008db319fa003c2b98f1521ae3f747f294f7009e02747ba80211fad01a604c8001001e000c03d80691a4e3ebc6e28049257e3e145a18fed095600040018d29001e055414f81771e0d01a600780f705fa00f45a18755001e15cc04c8001000601ec07b86db05fa1a7401e80d70da201a40aa8a171b763e947bd8aeb01b601042cf858d043e3254388918280d3003c0aa8a17005e000c00084ab022a10441408aeb100e1ffc40194250b1a222480290bd09964ef40a08049100209041e3806909ee13d417187bd1e15050600180011b1e35b49a58c8d1b510456001800f00023d7c0bb859f1dc6323403340d7801e) (ReplayFast.packedGroup 6 0x25e16b951301ae025c122d3e50425025e6d88d3b048a36b404b8d6505ae035c0128db305de2e845ce819b02d204cc0b083c31b2a5044402912d2c3636d43b6857128b214bc37684a50ac21e0c4f381930a9e50aa04bcdb105ae00946d982ef0c620b5434b8097275e0e6c6ca8d3b1b0e09cc0e4801f0afa1c2c6d740d7804a36cc177824d095e1af43608db5048a2e845ce80d704264fac7748ab105ae10fc18ac315125d0b5e1778025093236ca06bc0251b660bbc12682d7095e1b0c6ca86c11b6a035c1228dad17422e742b183671a7644fc12684af004a36cc3618d950d7a36bc35c8d8728e2541c6c54367885e066c140896f12a2115c4c9841307da0d9c5588387131d09360128db3049a0bba122c2ef004a36cc9e988cb2295060e3bd837c804b00948328d3a804b0bbc0c18d6502fe00920c1c2451b420f0c6ca81831b622e845ce8137073a36b4282816d0eaa34849a4439d830636c430f83c31b2a0e74109941100221ffa1cec18305de2e845ce857308aa0e741e380a702aa2b3c8ea44558ae612dc0c183c30cd610f637786d6848b060c1e1866b048a15cc25b86ef02ad09160c18db10c3e0f0c6ca8213004a3594a0887ff048a00446d642458426060c6d883c31b2a00946b2813302da1d543f341b98ae212dcb0b815683070f0c6ca8183207e4d5c2858d65087a368438e8d2b037215c44b08245042506e66d08dad078636543358db5154e1dec21484550d8e4f9422b81b888ab36546d08db50852361c6d782530446294c4f7815508ad10f69ab8dad207e141c28483c31b2a19ac5d08b9d0d760a6c0ea8b091b5e079c6da94df0ef6361c1298223147d09161e18d95026619ac9ab8dad087a368438e82451b0d10f69ab87030eea0a6c0ea8b0902c2079c6da860310b9060e5d08b9d050209e413e8db11b0e08ac6d04025878636542858025050240fc6d8402585de560c1098ba125c636c421e8807011602249e88139004a361c4188da123e60cec0c18c931352433c2c09332887b4b8c6d883c31b2a22b44208755087a36d464d8b1e887b142c2b891be879f0a048f590b5011a210409893b4878f36c430f84a9078636541778ba1173a0d441ae836100b24a54052821323f635942818561010636c48328d3b2822237c96e43c385de0e7480f439f8abe369a1cec05d05dd08de11b827528c2586440184a510e62df433042d3963a0e7a109c15d068e35e41ce8d7f05a612dc36586c71b0235ec3bd855f04250b4e0ae83471af20e746bf82d30ef608bc6c042d38aba05741698213873a35fc1a38d7909520f1c2ec805d27c2233c15a81650746224445c82130b8e120c2a784a70c3a1a0435386a51ae6435c6c043a38a82150c28084df162e129a109c3c727c20ad41ce8d7f068e35e425486830d4e48e46b941a38f6e2d320b5c21302d505766be81a3090a0e746bf81a302ba12dc1d186d51ae61b446bd869d0c3e35dcab594ff1a6644fc6b843a3873a35fc1a38d791b022a9c22a415d873a35fc1a38d79095e15c40ae8d8083470d1c6bc839d1afe12cc2b881a31b010d1ea608347073a35fc8328d3326ae35f4a60914b0d3a4f4c30e85670a0a00bc0508d73007e53fcb0c916f1ae21d546bd90e10da21834098943d14850e8628285672c310e76318839d27a635e21cec3c70a6a44941cbc2d521b202a400f80592862503c0c942d3a56e35ea0c6c787031a0b4a1bec991130e12bc4d24347890a35da0d6c807100a212c89682f5298e06b219ec42f08b206e2199c6a92475055e0ad85730dae1b641e1939d088e1424259831502ae071218ac15b0e6e071c53285bf18e10b9617282fe860710845584301a7921e34169c42101510a7e4cd82e284a31ad4825416f8ac2159415c40fd826252ea071c69f0d420a9205bc151052902b683280318062135a02bd4f70b5a4d22018d159016e0e840188333015a0e7c807848d00ae11ec8e588d721fe10f40c8839d02d242ec07140ad816e0e8407e83971de20d1c20d839d0d62089c0188041015a1ca435c833d0b1e0f3c82540ad872e02dc1d0822700c60ccc018839d0d62157c39480ad0ae611ec07f88fb127e216483c40fda7ce00c2077c5af0ee6274205bc48b016e40b41d140618e522c1a018c0fd068e00c41cf829f00c215cc12883a1044a164c26b90a9072e094c077833d08b6411c13d86ad14da2d240b788772c9a1b040e487eb224a0b4c3aa839d0be6141428487890bc503be14f806104a200c426b90a904a60e5c1cf83a1044a453435c83a1073a13ec07742518ae6122c8c284d680c303f41a38031073e0a7c23d80b707460184245917b0e16173c35e94c1008e0c0493f903d0fea574c19e4061816e0e8c07e834700620e7c1d08251072e018435c91fd0b3a1ac41ce4251853e03f41a383a10b2600c41cf8225016e0e8c23d80ff0d8609441be839d062a1ca42b28a67210a421c4ee89db08b6485c81e8ab10c4a2db428c8c2b13c20c0c3c9437d88f603fc1a3806b0fea21c48258d0706790c5605b83a30d860a7c07e83470742164c018839f044a11ec07f837d073a1ca42b29061062a26f453d947508b640f415394cd28fa14643cc431594ca41644dd4251853e00c41cf83a1044a02dc1d1847b01fe235c1ce8729062a299482e89b481fb094424280b70746121c46b82e501f9))))) (q (q (q (ReplayFast.packedGroup 6 0x73602782a904720a0c0eb81cd0346094c11182770426393405d815525c62a9c69589ee84ef0a2c0d18429033604e402f892a839b013c14582a908de1a943678277058207ac10982290c56073213bc04f05160aa423786a51c9a0d1c2b287290ace015c5a24239a0ca013c0184175aa0a0462027c04f01ae0092027c1d720ca013c69f859326ae34f491c81a30232094c03482771a861a9c0ba86cb12c2084c2b0857114dd05d68328d431a7a3514553877b147e2a1432d8a7c809f0a0c02782391c9a36dc02e94011a5630b2027c04f2472068a027c175009d08e61098283027230b49ab8db6809f0b7408c8213084e08e4403886310961ffc09c828300fe117498c8c2d0b1a3704254862b094e14043f2804f1f0e1d5433086670d96017a0bac1d705ba094c08c813d827a25841ec8e4d154e09e40eb80d7004a4f942b981751b76372445e855f146d05d613c802f00fe11740ba82230b26432c51c8a3f116e21cc32786730cee559c25341759c9a36dc6e1877b0abe2b1a09ec15503464adc08c8961048a194c32e80d7004a09e409e88cf02f6129c1ec8e4d0a0e15cc29984cb10c234ac02e84e50906171c14d86e91b4904f60ba80a904b604f20cfc245095e197413a80d7004a34ac43084cb28a5017e95b8119048a194c21f819f042611546dd8563094e10dc257850b00bd115695b8119087e067c8328455090e34f222ad2b7023210fc0cf84551b6e121e3bd8aa712f654e448c447b954e0df222ac245087e068c95b8653033e084c13a808b100e2014425912d14c6088cac180032c360a5c6c4419f9b8641946a2827501ae0094616819e887f091432993d2886f25bca9c8910848b091425b43d987b2370c3538dc887d30a6c56d42458ace09121ecc6a90d623702122c24502320fa46e481a3256e370c35383d905362b8c4ba43e982324adc0d193e5042610bc21f8dbb1b8215843588aa707d210da21fc1a327ca084c2178119256e1aa455383e90aca10de8cc8b0a87d3418c22b83ed118d0f660cd829b08ad0c26a12802483b3046495b81a308de02ec15486a71349067e14b8d9082371d1c82141198d724adc0d181191ee213ec08d8119103e067c46741198d724f9408c411b8552046c145411983b20f640ec8119207a084c35c862528464adc8328b711a7a15842b892b915ee2604184805d23d2000c03481691432153c7c8944114d226e48fc84f10e0e29c21ecc0d7004a0bee35c82d98ae21da411b41d982324adc27d903d0426189435c81a320ca207c02e82d9130214f48b385090a361e240018a4f13260fa43cc81331a8904661098625256e068c16082a920121584117828b2b061ac408c41a383b2084c22989610c56129cac193e50ae60bec3638d991c9a365c0378d9d0ef6114c02e88cf0a9e157c39481a30905076631584a7011e2e4c8328d3701ae0094ac185070eb60f6413a82971b0630b46cc86c703b21d1421b43d988a6419469b80d7004a18acac1805d0eb6129c2848507011e2e4c2f58d99263216342c986991b050f1e02e8397014a14f42a78ff90e7e161c4d1411985820644313811884df163c012426d8a021294136826f003e0e44acb80aa86370c6c84543c381be012a1cec07b08cd025e0178027012d0e6e2829107045a12f4460437186e216621b1c28122da439215cc4e103f9080e4b88cce83933da41014179807a1f8205dc28b05821dec237409380de0c943bd82e080db4fec036880280870ae46878d0d1e5a36f405d815127c238fc15a8179256e3fac0218fd927ca07ac0aa869d00de415406f8275127a024c7be41799fde02ec0a88e3f0572010c7ec86ef02f23facab5806e835b01042dc40bb857201743a088cf2b363d1c7968dbd01fe02ec0d690651c7d06b603782b91e5a36f402e960722063df205dd2390571010e02184c112a655c42fa91e280bf18dc25981ad0176009402f92c504a61b2c0e4845305520f441458729044610bc4a09063126107260cd800e835b02ec012869d000616c436386d11b1a366c2388dc7096610bc2ae81ad133a35020d6c133005a09e40d6808c817702ec363805f80be11c205dc0bb0ae212ca05dc0bb0392000c0cd805f08e200c4154828b026610bc48592ef167e25b41ec8b7907a1017e0cd805e8393066c02f8452817702ec58e8d9a81772c7489f8dbf08be094c22d94291b1a164c52b40038006066c207805f8966003e02e88cf28fe1d040798a3c8007000c6b09239081d000e007848b00be02ec01293fb100a44b46b480031ade10bc207856522d6233a05dc40f0336017424288cf0e8211a468c400fa0ca34c2001c0031ad6001636585710ed212c411b84850049000e001805f0502022c4038839109622b435682dd0bb2103c05d8d5f04a6049c111857d000a35b40e48d630d82470400792d88177000c02f82810116201c4568637010a0b7420780bb1ada0d8caf6858d2316009205dc6c105aa4ebc658400380be0a04045880710c6212c2078d6f1eda298c15a821f0446357c0018d6d275e46ac05d8d628007017c140808b100e22b40b683632bda000c2c690e70049035e06b839b26ae0b021cdc2af0a6a127c236436797822eec126c55f04990bbe1b8852a85af1ae427d8b44812315cc048424d8ef61a741be40d7aae21b1c260402585de00946d982d71482) (q (ReplayFast.packedGroup 6 0x34fc2c7846110ee22b4444904f03ba065c1e98d44803741940028d41099621bc077815d22c21214245801b004903be83284cb000a350406b80691a8613640128a0f1a6a11740248d3d0ac221bc254861f0062134c077947f0916006e00d846081df010402490651a7a2dc45b9803109be207427294b9249a0d4462840d7899600840028d9b00d2367430f80491b2e12a426c802501ae084c22e90651a6e023c5c9922710de572c0018af12b05035e22e9065004234dc22980491b2e05fc6b08b69027d01a626c806901ae132c18440d78042001413a80d708e2366c88d82791b19035e13a802105020a1caee84528117012401080051b3636e45568dc680d341948518030809314148929065011614145b88b7300923474269804980d2585c024906501164d245b88005098a25c2024ce4d068e0124034906501164d243aa85052302035c0108d371a861a8c5b88b73000a0f040db8d39032e109cac988af109a0be410f804101dd01a6726834720ca022c9a4850523024dfc02480d7004234dc6a186a316e22dcc0028d3f00d2351436b842f02460f0408d89f308ae09bc58941238ace141415c4069a0ca022c9a493d316e22dcc3b38e2922fd012606b90650042022c69b8d430d4614140028d3504f6012469f806904a616448c08123027a4d243b69359056628e209ed06501164f4c30e80211a6e2dc45b980d70996134453c80248247419404585051c9a0d1c0108d371a8634d4024918104a601a406b827b0d464f4c2b38b71000a35140fe86d7085e0e6c51d95391499012602490650042022c69b80d71a6a562c6a1408b8042035c045828117ee023c262408ba982122c04540e7896644cc25b408b811639341a3841b00ae048c15494c10516039c8a541238116106c2b380d7004200149e9861d119612c42428025012e22641d08d991b861d5435790e4811700840458d991b3a035c1bb8ef10049022e06b8123269208b43aa813102da022c6e0880727a61ab445694e28247132ca12805e82330d441ae8361102e2b7207bce290f9d035e7268347004200146cd90651a8211c48a585670a0a1a74a0f8d6b0eb6035c012961f112e209c265822d02c201dc21380f72b09039e2b2856a81af0014238848508d1008691c802080bf136401240219de20084012404f84264194018807f0006189c28188d28093482c0124021a0ca00c4002807a8037163c69f4005800a012494380050c560a5c20e80d70092001484682d10346013c00d93570042084c02f835317822eec19e8ba881af001484681a3009e006c9ab802104261b2c02f835317822eec5d48a0d085e02463bd897a80bf017c0028297204218aca6984a680bf001414b862b0cce1dd438e4049809e006c00293570042084c1f3908d16f2106402481a302860b6c14580bb03b20d3c2178a0d12f501260028b79052e073c13f83e70d9e0c345db80410e1a1d242d194df207e012426384bf048e07c45f8404f800a19ac08c81750975006e002935725322de2002c0050042084c1e881751b1e0b0c0d192b700961a9c9ab8d89003607545538d910ef6158c1be401b800a008410983d10586068c8328d351b0a04e4213827d045e006c974404d92c62a92010c005009a0f44010866b09760462010c04d000a0f441f38021051606140a14021809a11bc01083eb1c9a0b0400283d105a61e3c3bd8297211a2de40f3841903d6068c16d827d085227ec554404d92c239340ba8aa720ca4f940268d431a8a093469e404d82ea4f944b08e4d154e0084026804f1b520934009404f82fe458406b93e50d8e0174012804d014a15cc81c81a312c200840028d2b04fa218426582ef024a153c5bc8d910abe067c11d404d80423934002871d1b1100867268005004236245d28ba90455008672689610eea15cc04884a50a0e142481c81190f0a008489d82ad03f630ac1b394de804315cc04884a502b600141e88b8d17120a6c0e98ad3252a448c0264005a56e001200dc21303460fa402f40058036075c832804f042604f40ba8189034600146a18dc11b5222f4016827903aa3724531884523d60234a30875b07ba0092002c01b20ca039c3658021000a039e0c481a3027a05d4027821307b2048c07381cd0c5609e40169583094e1d6c001808d100e1ffc425881903b610bc6e18223252e09b20edc2f5056a09b20e6c2130346194c1f4805f2b061d6a073c01b20ca34e414d9065003634e40c481a3027a05d4027862b042641946a2842f03ae01a412993d32b06129c5538d3d00061dec2b1816903ca294c50e8ad30a2e1164073837b28ad048e0c481a3027a05d41ec82450036062438181d704a6419469c8c31024628ea0c4c2c3027b006c1f58b6b00360fac15482d303ae068c129883a809f075c726804f03d6068c08c8253027a0b4c15482790446075414d81e7017628fa09ec1d7009e02440f582530232068c2b9926d099614243ba80d7004a3934832896127ca458418083d9146a04f469f8d431a7a01a46a283390ef62a2c3d385da827b075c0f58253023204f40d1404f8ae6006c0eb906507d634e40ba90390346094c09e401b809e006c1548239050606241098139185a0094365857124e9062600d804f055208e414180d7004a164c2bb876910aa514a00dc1d7039a1ae408c921703b60fcc00d81890619) (ReplayFast.packedGroup 6 0x6c18b80490abe112402782b7093e0aac3208166809f10a413e86af23b6482c1554049804200a677882fe804b422c014402182a60b7406f829d004206ec15b402182a6037c14e825f04920a04ab594250556132caec93bb148a02f200dc01b056e1b2c93a82d905fd006e7268003233e200c439800705fe464c2364007a0960016b0b82aa800700942b8800320ca00c400284710042114c140807f00920b0400d80fb27360fac695804f02aa514c3aa914d08de187c35184a921c2001c9e3404f804a15c400d939b01f60084001845300920b041098627032215840904025800a4194001803101ae025c012806907d611c4010845305161abc1408049058209fc1f3801b009e18c489291cb0a0e103c556815d0ae6056caec87550ee60f04a228a1501b20424081863b059e0aa42e5869a809f035c012845d000601a41f5800508e20084229828b0d5e4194018828100fe0124160801b08de187c254804f02c24f1a027c04900060b0423784a9000a11c430f80bb01ae009422e90650062025c03483eb0042114c14586af0502006c2ae8573009e336c675406980060014238828b00d2187c237808305521af4024828e8107000c0028471051601a430f846f0eae008422986af20ca00c414080d7004a025c2c7864d239622bc69588090e2901a6002800308e21d5c010845308521abc83280310502012416086491156221c03482a90abe33a2034c00320ca00c400284710eae008422982810d5e1924457880900fe006c034920b004a025c22e8715063e04c40ae8573278d01a60248003058212a4712846e80bf0cdc8d04003800a035c012808b01de000c9f2817f010601a402f8da91b8a34ac52a86ef1b8101a6010800519a62fdc6cd405f81ae009404580ef00064f940bf8083000a025c02f80771a5601a4b0b8dbf185a36340028bb500064f9401e801b00ba4f844678741059a434c084815516a101a600280210879017e9f2817f01061a7422e80490c3e01a4368805f0256010c695831c80bf187c03f8573003612a402f406986ee187c22e80491b6e35a403495cb026e1ffc38a408388ba0124010800520ca350469e8d371a8634e469881970952020c2818e7b022e163c3ab81bd1a7d000e077808b01ae0124010800520ca084c062855d0ae22a9c57184570236000c6a08d371a86351469c81970d461dec3dc40038ae2046c0128021000a025c0488da91b8a36746e48aad0d5e0c7c001861d2b05024601080050122366c033806f0c3e1a8418f409180422b8c00281230122371a091c6a32331046e0248021000a419469e8db91b2e04ac6dd8043012e187c351831e818b03bc04580d700360124010800520ca0314253852d0a5604c43aa811b1a7a36e46cb816d1b75046e00d852b0eaa14b4109811b2736000a08dc1310c3a084c012845d000a020c2818123022e025c669808d0ffe2014ae5912d0251045e22e800520ca35046a181972b8d031610980ef0116035c280850b0006045c08d80c5024504a69728da88247020c012845d004200148328d371b36019c6ce80970266187c25492dd0e29031606b808b01de084c280850b0006045c08d8083094a0094010800520ca048c258917b24de25cc34e85c7134609d457c82b321de0ad416682d110ea4fc4094813329e2087c062412988ba00148328d411a8612a4ae141238106009422e800520ca122c0918d411a8634fc0cb84a90461048e0128005012e04cc669808d0ffe048c1208dc48247117401095cd0251046e0128049004200148328d3d1b7236ec09981af2c2e36da08bc0ef004200142598843096d044e3ab816c81df1264045c01b02c21f54045857327ca57649dd852d007a305c2838773288a2854a2b8109020603ba045c01b01f60584a6280d7004a012401090650426000c041808b02262dcc69e8d370a06048c09e8531022e046c99794571a6a0cfca228a8d05aa57246a1411b80ba012408d413da0ca008469b80491a7a2dc45b98519224a46046a180bd09524ab469a4123a98a006c089804920ca2dcc02e81610a664eec2968773288a2854a2b811b9f220292077d1d501de0f840b84113803603eca6281610236084c001813301ae00940458049004201740898d971b7a0a04a088807100a212c89684d48227084c001813301ae0094045801b0faa01240918281155a29540a08dc30952044c6e44123804201bc024800f2146122c25783011b3a11dc5668d98823753141098003003603ec0b087d501ae00940108533277614b43aa87730a0e046c60b9445142a515c07c812300de158c7c64123982e04cc0458049155a05b45df8dc90df60b542e9869a8237058400d85330eaa5314001813301ae009407d808b009200846cb8dbd0d5e05b450b8dbb275e3622045c00520ca022c6a040fb8ae25162077c507288a47548db40d7803655ba02fc155278d006e002805f00360572034cda922de369200dd1610036122c06b8069004200140778cd303721b5c9f240ef8036132c242830880bf017c00d80d70996233400d84cb000a225c3ad81390fd9006e02f801b10f641940348d43009234f425480051a82187c5b8803101ae1174ae58d3101de49bca3f85c7097a13943ec835106c203ea077d065006200146a080491a7a01a46a1861f00361174ae58d3102fe084c06b84cb0916))) (q (ReplayFast.packedGroup 6 0x442c40388ad0ffe509426684cf0996388422e8019000a0034044857302aa037c05b94530eaa21042498495057657e41b940bb85ba09d41408cd301de4044244859f029502de2b980b3277a132ca1281e319a50226017845d058e118c560803f0952187c35187ff284a43945b484cb0eaa015e9538038801b001400c80ad0006066c07f9607001a0b1402585611f1a09a4206400d81fe066c16e800d106233240a4839903fe4a6496488eb120219c410e88fb0da205ba006c0ff001a0aec204919f0266201489694bb2c2e010a006c0ff033600bc03f845d05ba15842548f8d06e60a048cf861f0d46122ca1287ff21ca585c26587e50eaa2d9c59f4009801a015c004900f0111027e2b9921d02aa041c0e0841512d2393401a810b218a0664251920f016207bc18c409d8ae648740aa8107038210544b48e4d006a514c7de90c50332128c1b280b101e21bb4af1930281134194018807b08c60ebc83280bc8013003402b8003017602241d78463209621e4404919f0062002406580c5028a4e3c05b4089800602ec2ec8e4d0ae6055404e82bb013e0224146409f82aa054401880bb08ca037c14c8041091212442b98e4d013e5184a128e211006132c2c690bd28a614b407d939b277647bc3b391f900ee0dcc27a84eb03a2162c09b84791415027e13a815919a502760a880311c9a000c82588791012467c170809d00de226423e827502b2036a04ec1550ae617643c7808988ee0272006c0570bb2119c1d68481089e09540278e4d0ae605440aa8031201e000c04482e30d5a0a04113919f20aa476c3ff88030806109440c90bd23de43cc07c8101001a002c3f881c30afa21a40b283df02ee110c862933f026e0c3c218932f285e0272044c1550ae6500c9f290d7056202741824081900a44b43ff885b0ac2586cb02830511ae0bfa02bc08100ae4194018807b08ca576c0444091891a000a044c41f0a16472c10583770649015e040844b08ce0224048829f00620b8c14485670336176486b914b00ae0c143ab85650e5210ac04f8ac5060e2c32044c081053e00c423382e30336176415e856101120c3c09c81030f5a045408683fa822b000c04b80ff057d040e23391cb05fe049c13483de8113020414f803108ce05840cd808908861eb40c88133120502268e58b9505fe12741ef4081a0ca00c4044956b0902112c356810300060b740cd85d90102058408a81171496452c1fe84d309b61d5436c9331047a04cc2214117806a0af42b088c3022e116c4bf8995095e262208bc16103360cec5ca8a89088604cc487411582c200d4255833b04120af45ca8a8911861e940c889208103419401880892ad61ab40818003006a0c3c04086f68113040c001803508ce419401892ef005e0a6408a8089284a201c40188050996212c439912d148e163408b821f066200c40448805225a201c4318077230604e42138329079a0f5c1c8875519924d241b992e50575045e2658a63051a15c407d939b00ee0dcc37b92e52b0a1a9c15d8165223a0ada08ac4890336334c0df934b2c160dca081c5d9232e1fd48f588710206119c8328031148e04542c68bdb0955040e8cb87f523d6467c05640ef88ca09e414c40bb933602ea06dc281050e0fba06bc31705fe2ab4219401b963a00c410a801a819700149028312818b058c90180032a224e3c14a40bdaad600c205dc07b006100ee01d832481430044942408b95621e6202ac5731c9a01541ad836102aa041c8e781c1041a31240cc4083826604e4222407d8e0a1cd2027c3ad1c9a0af200dcef100fa006a00ac0150579006e001800500321b3c00d82dd095a013c12c80ff1a0e05bc02187290d4a0a9c10e812b28ea51f4532842b1629013e16e86cf095a158407f8d070ada0c147c692e308e5006e36782c7075a006c16c856d0775006605680191c9a013c9ab8462809f013c00c94c1090a159c282800301fe020c9ab846708ca587c8f84083890a4d5c1ce4019810608cc00c4083809e001424e85670a0a000c2ec8e4d0116020c05083ad07be02ec40190bd232a087c31b80ca8177112c885828901231314187408b804e55ac11383cf075a1fd48ca4083810a17641d782e309424c6c099820a809f3bc402782dd10fa12b4056404f800a000c0a68401054602b42b38505005612dc34e804f00d3187c1b1404fa6ae052a024c04900de1b4c15240498daa1b442004021850a393414a401b802a0eb2003c22723de211c06d4005800600140188ef105fe266c192815f163a0adc9c7912f053900160028325000e01ec0144007800a0c940018007062600a436780ff004e097c16c8317054e1594224813908560e52003c005064a07ac002832500f60b92002c00500420c4a002c005065a000c07f801b056e467c4018805217a21cc89691ef0556122c0248317000e1b44ab882fe8093066c196961b0c7e10ca00dc56101fe4adc15591ef0ff61fe4444912d110208bc18b842f2bc21ac427e4005800a112400180490fea47ac00d40499c9a0c4c07f91ef029a0aaa00dd19f16220ada002c00304fa01242ae801b0626488407f856510060c5c85e91ef0009012613e800300420c4c2139221027220148969152804315cc00dce4d065a000c02482ff0042112413e94250996055400d93bd062e10cc2af813712210126726832d0006) (q (ReplayFast.packedGroup 6 0xb69ab801b803600a691c80008037005483280198032122c00080190112000c01585050ace441c72684b122f600f40fe8119003600a47008df51bfe380c9c5958b0b1a37cc0e7805d16b6138410381b7047e4902014c01b0ace12c401e93d30c66141400c917b03fa0e6c098869d0112000c015861d1c9a023440388ad07421d543248f51284a131464a845729061c14447401b8002159c258803d0a0a00648bd81fd220e393413a84c5040606dc26d805d08fe4d2400d85ff14be588c52d40198032452c01e84c48033000400493d30032097405340198002117c9e98633004a14142b391070052073c020802104020814028805b00b20062014c45f27a618cc012861d1c9a20f401487650262452c34e802d0063243404c402d88be20f40168dff1e2e30b47a4402d8c8e22bc404802d1e4e37d45a78f22805b4fec6fe94b31be500a601e8c73025e31ac04d86a3159500860e7804118ba0082012c99f20f64d22010cce10ec9006e9e9861d1c9a4d24525822d0eaa3ccc6fb807700ce04c40178bf701d500662d986fe802b428c0004011807a10d418a400980ba0002002cca70003000400880051de20a8a002c0110012001435c862500022c74018845f2b060054001848d201e12b446b955b016d005600a801100020024002862508be092c35c9423163a00c425693190b1a1984892874d0a420f0a00ac0110002002400286252b06103435c8b1d006204cc09b82a1062215cc3ba8236802300242f28005800200247788005256e0a8a002c009163a00c4002857302aa403c8b990390006100406783c2800b002400d8005256e002458e803108024b8c9ab80b6800b08bc00440018022001401480050002066c2b990a91de20b8c027914d0bb2002418287290abe1ac416b400180121894ac18005163a00c400a855b0836006422183ad060a0c3c26182150aca10ac00180ff0362209c8f58045000100661578008802b106c00486252b061ae400285d909f6452c778819105c60c143d686b10e5228c2002c009000a1ae49f28015000a0064004855b0c4a560c35c8b1d006200840418ab6804300242ad86252b062c740188039061604dc568871d0529006600180090c4a560c35c8b1d006200bc17d85a9103e157400c83af06160eec01f80a28033002458e803101fe020c5718394802b002400286b927ca001400486252b061ae42ec8b1d0062123410a88d709f616a422b8015075e01bc5718060802b005418583bb0852018200ac009163a00c40418adb263201e45834005802217641fd800480230024008857320723bc4008900f000605542b98e4d033619ac2ec8009163a00c400c801503da4bec365876909b6142428582d90a720b8c39a86a7031e0e1c1dc830e802b19ac2ec8009163a00c423b8015060a01bc06f80cf052100663358009163a00c415e82e101be033c01040158d4a1ca42ec86430abe0092008c66b0012006c7788011045e005435286a700dd0056031866b003200541d7809302de11ea00ac66b00c600642ec8009163a00c41138015075a4bbc0678294802b018c07f816f043a3ddc83c893f2a1624ca008c0090cd617641b5800280133bc4004400d850222fa004c0ad001a002400884ad1162125c9f4803a802300440068009000612b403d8015009200b41704049875e03fc29a85611f1a122c31f841e802b01ec726857305c2122c71282fd22f6012404986588023003400482a3053e0b8c4588031012e1bbc15188b10006004400a802d8ace279400c4011875a14d4245863f1cea110a006c0ad00120034151848108ce112c05d80110006442c4038805115a44b4016857302aa389417f8841110a1d542c694532ce61d1426d91f8805b000c1d680ff091645eca608305057a18fc3d295e0802312042258547075a004401682ff01ca0c140df859f061e2144089402d8a8e0eb424b91cb00ea110c15e941111860202008c3ad092e0f7c9e88805225a004417f91cb00ea235c22182bd2c360c12008c2dd07be4f443ff802d075a125c01a844b01ca02d430f8305063e0c3c07684c50886004415e400d85ba002400680690ae605542a3810700aa48741fc809d013e4c0c5c780d5239d01a6006800900d201fc24691cb015a235c81680b785420b141528aad081901fe034800d001202b403f80b7018a123406382b706260cb418b80d70d5e032a063c48d018a02dc03f80ad05ba02d406580c708c60dcc1468aad0575031e03f80b7091a0b7405a80ad2c86031a065c8310dbe0e6432f8c910e1204144e640c78c3e00bc15082c5054a2ab418f840d298a0c42062c0b700fe12e424b814b05420b1415582a501c608a205ec0c7153a14b205bc07f0ae24d6a03fc0ad017600bc03f845d0d3a02dc2b886d102960a8416282ab0822187c25487ff21ca00443f28755081a14048df40b7806a0b7436b94fd0b9a169ca3c4069801a01a4044c567081501a600491590ace1414056802f02960aac3518068801b002405680bb05ba000c7109425221616342658803100a42f4896800d01124e3c05b91cb017a106c07f927f008e002c0628147045a03f415240c5805e1c2c1629499081902f671282a0816f0024726857302aa14b49dd8e2504960fe4025804110b202dc8c183410d2647e205bc5b320f22d42044ce250295003605680030176) (ReplayFast.packedGroup 6 0x298206bc02716560b243bd8138818702bc00a863502b21a3c3688b1b00de122c252903f014221d430e869d004e00ac0a28597059102be34e814b004e017c2e380af21fa00540a5805f015e17642c380a102b2086c2e3869d00420ad40b18027011e038c06186cb01d60224253904b2c5a187c257817310ee09d43aa88b904e219fc33e812509521de407280d7088205ba061c0210296017c05785d900de1ca404480db0abe159406140db895e00542e3831a8187036c72680e4815f052c02f8021001202bc06180fd009502be00a81590b8e1a7415a814b02ca00240ba8063256e40fc36580890246154403784af015e04bc3bd84a90abe1a0c45a83a28187052c34e8009018603f60a785fc8187005401080270056048c09f80c31385028634e80150042009c01587b70d9602842fd8123009604fc30f9259018709d414393b9018d028600a87b70d96056439388750b8e1a740108063004e176407680c301d602840d1893a81871764316904b21f217ba02fc0090185008601092b702b2052c0b18009011e017c40f80fd0a9e120c82d81c081fb40fc01040f7a07e052c0b180090a9e142424181c3023d017e01092b700bb0224257856727ca005497184af256e052c235805c8043052c010848b02da03140e7805f0a9603da02fc021001205d40ac810d011e052c245816d26da090c06284b90bea017a07bc04108f1008600a80208187053c241402182b20024013845f01864f4c282918104ba009401040d78fb60d1403740c3839e00245de80c281a315c429384af00de040c04540c3839e0564086814b02c60024047804102e249c403f857327ca05540848142816316042dd407580ea0772041c01d016206f203dc1e90319019e013804b208e04fa013cef1002a056415a814b02ca030c08c8009022e12a4068848b01fa009c971822f022601bc281855f0ef61a940a885410c3a224425388b90a9e4be43414027822e050430f9065024e059c00180270186046406b8067298a044c281807b00de06e4041812081af0564086814101860344245814b02ca419409381670232046c04780d70ae203dc09080d502aa042621d805a81ef158408a40d7822e03f40a0869f0c3e419409381670006009c0378143063e4f9409040d1801205d40a59161096605b4044959b0ae2000407984e52526535c0f18971254d030e00493d30a0a030c054951b031e551c0ad81e90f0e141408d808f01a234749a440d18a0a046c04787ce818739340908209000603fc28280090236023c0b280d70226419409380270266021c402912d035606a42b2842500de08d4033937f0eca0e94061852901ed030e28293d30ace4d2406983ab01860344130802280b758c40e281c7019e042489180b700b6029a0f2c1670005078619b81708343066c0f281a112de078447b41e5923a23940f0c185070a0402014c19b036a040c498401981fe066c0da81031365003e0148018800b00a40024001801e00020eec3010001076e1cb8000831b063400041578052055a0dcc0290371076601490ee83ab0f1c00041d396b600020e8c02905ed073657c80008397507c00041c98cae00020e1c73f0001070634c8000837f00a42ab41bd8a7a00020ddcb59000106d60148ae283674ebc00041af80522a4a0d1c02914b1067e0148a7e833300a41af4197805206d20c8d1c90001063e0e58000831700a44c9418980521b620c3c029114d0616209800081eb00a407a408f8052023a0c1d401000105fe1a1800082fb00a40f940678052019a0bdc029229d01be014806e81d303a40004177a43600020bac741000105c61ab800082df4d3c000416da8fe00020b3cf2d0001058e60b800082bf4a54000415d82fe00020add105000105669f0800082a700a4a384071805201c20a8cda70001052e4678000828f1fdc000414580523eba0a1c0290dad02ae055800080b7016c000414180523e6a09fc0291f5104f60148f24827300a47d1412f80523e82094c0291e41049e0148e16824700a47d5412180523c7a08dc029195904660148f96822f00a47ce411380523b6a086c2cd0001042e16a8000820b00a422841038052115a080c02908b103f60148f9881f700a415940f985a20002078c02904ad03be014824e80a3014400040ed8052094a075c0291eb903960148f5881c700a47af40db80523c32054c0a9000102960528000814f029c00040d7830e000206ac17b0001033e0be8000819700a46fa40c78052386a062d26f000102ee49b893509ce13ac274893911ce25042bb8a64809300a402440b7a3aa000205ac5730ace3d02057c001005201bc0018e4d03163c8c07f856511ee0df45328c29246102b62af8578814709e449540a180523da40e48fa8813f027c4df89b1076a26ba04fc9c1137226dc4d885370efe0e4a018c02900610276000805b041e029a04dc001118a0c0c054409991fa23dc27688f4812f00a478f803f1bf1024e2b29380811b146c0d984ee81130f5400040838266028202ec00100ba233c29e808301e63fe2041c3c9080a0782040c225127501fe1a8934280f7000430f805d0ef61a841cf40798f1a01d63a58b7a80d3238c47b81a511e101862af818280b30004ac1840517e901569598000809f23ec47882ed11cd01266fa82271bf9011617582ed12fa27f201dc0ff015d)))) (q (q (ReplayFast.packedGroup 6 0xf40b180250cd61bbc01993e50ae6050c0bf80cb0093055402d403d82b20ad400481830296058c012866b0dde00ac019896127ca15cc077869d207e3da403984a50a12153c02f85870f6e036c93c808d13ae09d426580b100b5009600a8e3d0dde00240ba8079029603540ac80091c8602045f38033016e05fc0ba857327ca0554891805b0876418c1c1837b1c96009406c855f0a3a176a01bcbcd006600dc01e848b0d8e1cec062403d807a380401b802d1bf601243658aa7049a380a024c03d006e0024052903f0a9e01bc2c3804920b612dc28c811c809318acab982730536073201ecdfd009200dc0108055034e37cc3038df6806f00240108dff006e38940c886311bfa1ab405085c700bd00de6ff802d1bf6008470084a90d46187c01b8dfd091603142e3803d1be640dc452887b0cf61dec8bd8e02807b380401b8dfd091603140b6802d035900de6ff861f001200b46fd845d2c5a412c033886f039e572c5de8038800b06cc0024033807a12dc01e93e50de61b9c1aa834b06b20c8c19085670ae21e243998101011e014401990e3037a00dc2858ae915e640fc29380fb01d5023e01e93e50ae20d542b3834b06b20404373873306420c9c0478c790116149c29180cc811f00f49f2857106aa159c1a58359122e040437c808f01fe05b424580c9009d00ce028803321c5033606c80dd122e00d2065c185089a057a064c09d00c502fe357919a816310941789399108901f61c1806280e31bbc9f2801b02ad00c679d86a31e790096253903f0d12050a00dc15902961a2c344805e801f072c0078e4d0a0a01c4778856727a6441c012801b01fe01f406484db09a6032c578808f17aa00c421389c880fb003c038801b01fe4d243a3807d017a23ba03ec3a51502546a00dd3d31de239346fc862b0035009628280710ace441c9e98ef11c9a08b401280ff179637e45cb801a804b08b49e9802500fa02fc0668009004605dc2c480e480fb4f4c2828567220e08b426d84d30196003c058807c81970c8c8bf407d845a159c77885051c9a272c4d689c900fa06947e5801b1bf1009611684d309b6159c4458505220e4f4c72693c10aaa03d497e85b70f021f043e280d322fd003e01284e3001d00962828567220e4f4c01280cb2692126c57840cb8a0a159c2aa80f50e85009628285670aaa02f401283911c9a13bc065852901ea16dc3c087c101a61d9207ad3d30a0a159c2aa874b224a1da43b040d38642023c5e58bd5178e2f845f281350d460ea2065c56709de4f4c28285550e96441c3188af102f21d8203ec5050ace441c9e98a4301ee2e5c19083b317a9003e00780cb029a01f4a179348819714149e9863126ae003c2b391071de201c401280d32c2e002406580b7014d032e5eb8bd517c22f940658bdc81a74dfc9e9863126ae14142b391071de200240e9878701ea122caad847f007a1742007c5050ace441c9e98ef100e200941a5834d26ae18c49bf8af12692034c3c3800f0eee1c1407a848b160103d60a183b11c6e004c7258e4901963912069d3d30a0a159c883834b15e24d243b384e1036d003e9ab8ef1036a003c0e840bda7a6159c282800902b2099405e407181225302012ce4d021a39340cf81091de202c4018807101a600941c18105032e105ca8d40d39c9a040c2b4850501a60dec07a811280e33934081838700e2044e0cb911e806328445eb40259c9a4f4c0818199176639340cf810927a6040c018804123061604b0b8024806339340818569033200c407d8af1087102c69e98ef11c9a040c2b485051f9608b444584db0fa61f143e8955b223e155420a848b08ea0414058838306f61d4c1a4803101f61f243f189f8821b014401a817502f604141c1800282130e1448b40f7a5be290a078c091011103be2b9815d103e03da031c06301e103b603180ee80e7018c076400380e6000a083c107000500ce0198002806b00d40014037806e000a028c051000503f60ea903e81e712941b840eb87ee123a045c78f0115001e0038020811b147c04640e58ace0e6a051c0a300410096778802480db01b401040e39126008206dc7230385035e8ed80208167094401040838166020a03dc07b154d0346040919481970edc01040c38422009a057d1ef00410286040907280a7014c09e407380a201ca040c227004101be004848280cf032c6ff827b1be501661c181008043019c0108015001205d40ac814b229647f425a9643096e01bc040848304361a3c9f7805922ce1b8c0de872f0316022a040c0f30a9e20742728193094e1b94133872f03c603440964067a7ca008601080270d3a02bc30e80a1018a122c06b80c30eaa19440d1808100ce52bc09f408181860284062848b015e194406b80270346117c01080db00c6054c04040db8c9e116a061c0a1018a12bc05784a50a560024241814b018613840b1808f15cd035e05784a5207e005401080e301420314245804b095e002424180af094a052c013814301d658b40b9875501ae039411a90650061035e29a80c3a95614aa050c0af094a00540108159056a052c0b280090d1e40fc24586d10bfa12cca60806f09be157405080e301d603943bd84a902d50286057863502b21a3c3688b1b00de122ca60825d0bfe129481f80a110ea187434e80270056030c01380d70b2e04e43bd8ab903be) (q (ReplayFast.packedGroup 6 0x22647974049805215c48fe89510012029427c895700b214bc299888b0a1601fca17403583ca00a40108095000600f466980350ae2585c4a8838100b900d60f2802900420254001803d19a600fc778810314864b2c4a4809b12ae25643ce8f3f09ee016a017c1e5012a00bc01a8049066a017c495809d067603b202fc94b06760794010848b1ed101260f28029012a00bc01e8021006a0e9c4a3805f0092075c11080a3013a0044076807312920ffc1a6838b0bb2255c1b784f90f3a25444ac85670f85017e2b891fd0eda12cc4a883ff0e6e017627c8956809302540178035120e00fc4a383a706da0cac42b88230276043c02483ff0ee60174399895709f2254455987aa80bb00a40f2805d12560e2c4ab84f912a2159c03f814a80bb2524010821f05da0e3c4aa894b0c161cba024c02900a20e1c4ab84f909e213dc4a8894f129a159ca55814a807f03fc0f2402f805e23a201ac02903ca00d401ec0ff006d00d60f28021005203fc01f402f82fe0e9c04a81e5004200a401782e905ce0b7c47d88f111d6012401f803d006a014201ec02105ce23c41748221010200f2024c8fb03ca0084110808102fe0e9c0148037006a283401ec38706f623f447680b9032900d62b884410fae002401a8098805f238c0bf809503ca008401488e7005e0a0401b803d0ae2585c03e8068807b00dc010801111e20bac0d2821c805f238c001809503ca00840148053005e01ac3fc912d007a37b40a383d32a5e38ec72481652bc100f60f28003004200cc3b28e3b02d21584af0821723fa3922017c0290006014c0f28021006609e409994c51daa0ceca0c8765010500a600193e5007a05fc00d85730066058c377815f028611340244019814e06f412e93d280070174010805d005e1b1c0b186cb00061ae431b815902964b8c315935701fa05fc14b829b04b6017c03f865d00c63da408187b700520efa001c02f0d8e000c02e80890102006401786b90d9615cc077807b00e640fc4a280b71271022600c8ef1005e1ae434e8fdd0d9601ec0308fde80333bc402e8b1d0032393401786b91fa61b2c2b980ef010201ec0218f6f00e6028c4a289390cba1e544a140198032017695b80f0803300bc363801900ba031c7788e31004a00bc3658e45085e000c07f8565042e25bc0748108803318acac193570112000c012802f0d96020400486b902b2052c0ba805f00fe1c3c06d808f00310226778802f0d9638dc040802101121ca4257808b006e10bc2b280e6811700bc04484af0d961ae403d8ef11c6e38d472680ef1c5e01cc056402f8e064d5c0174067a956153c295402f8142019c11781b50336040cb21802f0c6e42ec04584b501360244064897712ea25ec4bc89310dfa02341bc40a180ce066c1a8800925c606f2033c02f00ce590c05093e5229608bc04d81030f36010a033d64300ce12dc29a80b08117022c3cc8423084202a2058d3e50ae2040c017862b1b3e560c0458799084606ec5534067896e15c49f28ef1005e004c79f92b71e9a2c7403392e3007204dc5688a871e350286017811c806f3bc401b8df8805f00bc25b408f841e018a046c7390eb100be28c903e802b00b40018c5f002a3d0c0178129007e2c2435d858d1c4203c2017c003011a00547a1802f007204ac09b871d1e262b4495b8f40805f04a401f850b1302560c26496191e8a04ac3b4804302061aa421480f2802b00540018129007e02340178f4522de1a347a0408d805e000c01985710ace010c62f8129007e023c7a186af002a3d14ac5916f0c3e3c4c05a808d0eae167c095408f8ace000c04780151e89023e31585670ae2010c00181290d52023c09581030c09023e25385170006159c094803f0ae21c0c584829b095e180c03c8aaa811b000c094803f2c95015e0018ac1100e22b401f86a32b261d5430f942509961ffc22e95cb00ad019e2b88e0280b7000c012803f011901663e694f680ab076c8924051830a040201ac03302ea4db40524011830a0162001c57300220144083803502aa071c001809d006605d41c1808e8023016c58e819b0042009402d806725de4f94363857302ba00f481f850900220a5c5bc81cf0e3a01540508cc2802340fc01e817f010239344b0809b27ca1b1c2b9881f22c200cc0398939128a02c40b1815f06a2004402180b78a6e01e449b4011810201cc4a289390d3a39343d1877b002206fc06b40b192c239347c4855f1ef501c603a841b1561016e0cd802120ca00949f2807119a6016a050c0c907124782047c16302bd0236a12802480b7066c0109461100642f4403884b1c421634a1284cb010a00cc34e808f043e0204033808d00b605fc01e848b0e3e252c0af80a101f5016e0109461100642f4403884b0d3a023c040819b010a019c010801500b502360109461100642f4403884b0d3a023c10f8e210b1a509426586ef17023da202dc033028615dc0469425112e0a0466981311a2e111c02d408d811a01c4669408d8d3a5184403884b100642f4047821f1c42163426581430aee023401e817f0066058c0af80a1a24651ca047c2f321e60ad402380a6811b3da4039804b104a24e2033c02500424adc81f8067284a132c03c80ef1ed201cc05d40798a9e052a033d2b704f203bc0254055826251241f14025806e00840168024807b03e406780a8804b) (ReplayFast.packedGroup 6 0x794010800d02c200040f2800d0262001c00480110166585c00993fb0502006c402912d000a109c0958149221e3baa002c00700020794006813100264fec402912d100e212c00482810036585c00880b3271e012c83280030392455434e86a31fd205240024013800207940068131000e002400880b32c2e41940078e271c72109c0a49155003237aa004d617000207940089065000e00340988003002a01dc2138009001e390400980af10564552004c0010006005403b84272c2e058c00481e5000e0044006813100664fec03693192c0e200c402858d009642f48968041232a06a410f816523060784054401b800e00040f2800d02624fec40190bd24fe011c402912d112e132c00885710056000c9e98505269218743aa90e1008a06c40d484f302ca02ac2ac911d04ba1d0c2c18aa48033209c414881b217a3d949a04011807e0002003c00d02c200040f28011001a04c477880030032419471981b501fe009c778800f1c4638dc717800701261d5c718882d111206047128e34803300040f280ff0022009c77880030ae200648328e23084e001cb0b8e3080333bc403284b6802300040f28027001a04c47788003010a004400a80c313fa200c40290bd225a034441f8fdb2c2e3f8a00ac161001900460068161001a052401381e5233e20148968803217a201c4258281000204c477880ff107e03440088fdf1f6e3bd421392e5039206a47e986a302ca2d82008c00d0262009c00081e5107e03fc7788e252c2e06d47f286a30391000600681490052079400880031de23cec8328037012e00847788159056a00042458b3d1e71000600084b2802300a40f2800d0262000c004801b20ca00dc98c80111e9e389400c82ca802300a400d8003003a00e4006813103ca0084832802b006e021c3ff800902c2016c26784cd26320054636805318d21174ae5861d00220ad40718f490c42585c1998f5080370794014801b20ca00da00dc1e500421fa4ab5801b010a00b401480030012007c78c8f4b0082073c2458023103a05b200fc0091c4a0064025401d8292003200cc10b0c6206cc008c0110155005e0f280ff0aca1584021917b002707940018e3b016638e2008c4a7024a0762006c02903ca003405e808301d2245c1bf835300660044ac18cc915e2099c06e8017014d004601481e5001a004c05e8083002203a448b8353006606f400b801f1c9e268c57884a68027004400681e5005203a448b837f069a042401983f507fe1d94a628083037a1c3c00b80a91c9e099c1354011802200340f2802901d2245c1bf834d021200cc3b294c500321c3c04180170152393c12e826b2b6d004600681e5005203a448b838d06fe0d348328109000603ec05e801300821c3c04180710152393c12e825b094e147428b819c801b00440f280ff004a419401481e5006e00cc778801d052600340178f3d0eca0152017c037004200b402a80df1e3100360f28021006600a4001866b0eca01d4006801b01be3c5a006c66b03ca00847788029000600c479b8f3b00c2003479f9617107900760129065005200cc00180fb0eca020ca0c800903f1006e02b80148027142cac1826304ba04b400e80a68023009413a8ef100520794001802f00221d543a3801311da0fc40fa871111ce1ddc040857123fa585c20d87cd1e723d2447b869d1e9623f401584f30431004e00888e3004a00a400983a7077a23c4081830723f9004e008802f004a07940108003006a006c521801300ee04ac357855f0439006e01e85d9006a079401083ed11e223cc00d88fd0c16183c027401b83ca008477880290006006c3d98f3f1ea24e3c0ca401b83ca00847788029000623ec10e801b0f6a13cc7a98f3f1ea2283c0ca403d806a00a4a7b88fd007a0fb447880491e9a1ed43d9821c8093079404088e700e607dc47c85e711f6006c0c4403d80261ca479740359de200a40f280032c2e1db403b8f2b01663cba008c8e3004a00a447f83fd006a23b41e580110ae212cc29785330012142c03c80a500de01fc59c8098802300a40f2809b120200f44788011020500f639c83690f2e0cba01ac3fd11fe00bc4718025005200f401a83a7078a040c478403d87fa00a42b89617083614bc00483810a1205d405293c9030e1f6a01ac09b2596240447e87910e721bf4009875d07ca235447887ef06ea101a017c02503ca0084014802f007a0e9c01a88f70ace026c480801111e210bc02488ff0e7201441ed92cb11de23f437e811080a300bc01a88f70ace026c480804911fe1ce40f280210052009401e801111e210b421783a7065e23b2024c029004a00bc01e803511ee0fc429180d880230e9c010801100a20e1c1f283ed11ce23f447688ff010208849284035805200bc01e88e3004a15740d284b700d2068418380511116584c03f402f804a00a40f2878f0ae247f4b0b88f700d2002418381850f96029c052852f1116019c0c38901094a142c47a819304b601fc29b819f191e03240d7809e804b07940108ef10052000c04a802f006a23a40618cd3004a003c01e857111ee15840be812a807b040c0da88f0806b00bc0f28029004202547788003007a334c483803f006a251c0249617020625241de8f2b27ba016a024c1e50052008404a8003007a334c01a8947120e00fc7788049020625241de80771e56))) (q (ReplayFast.packedGroup 3 0x40039065001e000c2458016800700040f28009000a03fc832800f000e00a408181b5001a04c400181b1104e20a440d90bd24fe002c00a80131c7605249a08dec802b0014000800d0262010c0a493411be1004e0da80bf12dd00460008009000a00a40018015036a040c0089065002639040708e44802700040f28009000a005400880ff000e00a408181b5001a04c400193fb2632581c6698897100620142c6804b008242f4896919524fe06c410f804709e6460c060804c802300040f28007001a04c400880ff00d9004600081e500120014003800d0262000c07f80af20ca02cc3fc803b1c91002601081e4800b) (q (ReplayFast.packedGroup 1 0x7940048005000e003409881b501fe000c44b93fb0996200c40290bd225a49fc41f91550352011c021816527a64d24055951b0e8e1a4458140038022) (ReplayFast.packedGroup 0 0x681610002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40272 : (runProg 6 (evenMask 217) (s40272,get4 s40272 0) p40272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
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
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h72 h74 h85 h99 h102 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s40272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z5127,Z932,Z932⟩,⟨(R u27 Z1554 27),Z6132,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2681,Z6944,Z2681,Z2681⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3668,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,Z5409,Z1111,Z1111⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6358,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2830,Z7094,Z2830,Z2830⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4750 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1236,(R Z5708 u36 36),Z1236,Z1236⟩,⟨Z2276,Z6566,Z2276,Z2276⟩,⟨(R u57 Z2953 57),Z7390,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z760,(R (R (R Z4864 u8 8) u36 36) u72 72),Z760,Z760⟩,⟨(R u91 Z1424 91),Z5970,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),Z6792,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3245,Z7562,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z5271 u36 36),Z1001,Z1001⟩,⟨(R u91 Z1597 91),Z6235,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2712 37),Z6981,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3795,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1133,(R Z5454 u36 36),Z1133,Z1133⟩,⟨(R u37 Z1885 37),Z6398,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2861,Z7134,Z2861,Z2861⟩⟩,⟨⟨Z647,(R (R Z4776 u8 8) u72 72),Z647,Z647⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5771 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2365 110),Z6698,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7429,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,(R (R Z4898 u8 8) u72 72),Z781,Z781⟩,⟨(R u85 Z1487 85),Z5992,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2573,Z6829,Z2573,Z2573⟩,⟨Z3273,Z7678,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3536,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1029,(R Z5342 u36 36),Z1029,Z1029⟩,⟨Z1645,Z6294,Z1645,Z1645⟩,⟨Z2768,Z7031,Z2768,Z2768⟩⟩,⟨⟨(R u74 Z491 74),Z3839,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u85 Z1176 85),Z5488,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2100 121),Z6484,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u104 Z2893 104),Z7297,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z700,(R (R Z4796 u8 8) u72 72),Z700,Z700⟩,⟨(R u74 Z1353 74),Z5840,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2406,Z6728,Z2406,Z2406⟩,⟨(R u57 Z3118 57),Z7479,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4951,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1514,Z6028,Z1514,Z1514⟩,⟨Z2591,Z6879,Z2591,Z2591⟩,⟨Z3292,Z7724,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3602,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1075 85),(R Z5381 u36 36),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6333,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2800 u102 102),Z7068,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u27 Z518 27),Z4683,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1205,Z5587,Z1205,Z1205⟩,⟨(R u99 Z2207 99),Z6524,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2931 121),Z7340,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R Z4825 u8 8) u72 72),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u91 Z1390 91),Z5871,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2442 44),Z6767,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u110 Z3192 110),Z7511,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z898,Z5055,Z898,Z898⟩,⟨Z1535,Z6090,Z1535,Z1535⟩,⟨Z2652,Z6917,Z2652,Z2652⟩,⟨Z3316,Z7766,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z941 27),(R Z5153 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1564 27),Z6157,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2687,Z6949,Z2687,Z2687⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3729,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,Z5416,Z1115,Z1115⟩,⟨(R u99 Z1848 99),Z6363,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2836,Z7114,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4757 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1245,(R Z5716 u36 36),Z1245,Z1245⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6681,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z2975 121),Z7396,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,(R (R Z4883 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1428 91),Z5974,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2532 121),Z6801,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3260,Z7566,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1011,Z5294,Z1011,Z1011⟩,⟨Z1621,Z6239,Z1621,Z1621⟩,⟨(R u101 Z2734 101),Z6989,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3813,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1137,Z5463,Z1137,Z1137⟩,⟨(R u37 Z1972 37),Z6452,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2868,Z7164,Z2868,Z2868⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4783 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1307,(R Z5776 u36 36),Z1307,Z1307⟩,⟨(R u110 Z2374 110),Z6704,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u44 Z3069 44),Z7433,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4902 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1501,Z6012,Z1501,Z1501⟩,⟨Z2579,Z6837,Z2579,Z2579⟩,⟨Z3277,Z7682,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3548,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1033,Z5366,Z1033,Z1033⟩,⟨Z1649,Z6302,Z1649,Z1649⟩,⟨(R Z2777 u38 38),Z7035,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u74 Z498 74),Z3866,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1182,Z5494,Z1182,Z1182⟩,⟨(R Z2112 u97 97),Z6489,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2898,Z7306,Z2898,Z2898⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4802 u8 8) u72 72),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u27 Z1377 27),Z5849,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2412,Z6733,Z2412,Z2412⟩,⟨(R u121 Z3138 121),Z7483,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z830,Z4991,Z830,Z830⟩,⟨Z1518,Z6040,Z1518,Z1518⟩,⟨(R Z2618 u35 35),Z6883,(R Z2618 u35 35),(R Z2618 u35 35)⟩,⟨Z3298,Z7728,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3614,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1086 85),Z5390,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1752,Z6337,Z1752,Z1752⟩,⟨(R Z2805 u102 102),Z7077,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4736 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1214,Z5601,Z1214,Z1214⟩,⟨(R u44 Z2226 44),Z6530,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2935 121),Z7348,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,(R (R Z4838 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1395 27),Z5894,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2464 110),Z6775,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨(R u110 Z3198 110),Z7519,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z906,Z5072,Z906,Z906⟩,⟨Z1539,Z6098,Z1539,Z1539⟩,⟨Z2660,Z6927,Z2660,Z2660⟩,⟨Z3322,Z7844,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z5177,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1580 91),Z6161,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2694,Z6957,Z2694,Z2694⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3755,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1125 85),Z5432,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 Z1856 104),Z6386,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2847,Z7118,Z2847,Z2847⟩⟩,⟨⟨Z619,(R (R Z4761 u8 8) u72 72),Z619,Z619⟩,⟨(R Z1251 u72 72),Z5737,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2317 101),Z6689,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),Z7401,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,(R (R Z4888 u8 8) u72 72),Z772,Z772⟩,⟨Z1447,Z5982,Z1447,Z1447⟩,⟨Z2554,Z6805,Z2554,Z2554⟩,⟨Z3265,Z7640,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,Z5307,Z1018,Z1018⟩,⟨Z1629,Z6249,Z1629,Z1629⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6997,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3818,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1141,(R Z5468 u36 36),Z1141,Z1141⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6474,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z2877,Z7168,Z2877,Z2877⟩⟩,⟨⟨Z671,(R (R Z4788 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1331 u10 10),(R Z5783 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z6715,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3100,Z7441,Z3100,Z3100⟩⟩,⟨⟨(R Z803 u8 8),Z4940,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1505,Z6016,Z1505,Z1505⟩,⟨Z2583,Z6845,Z2583,Z2583⟩,⟨Z3281,Z7686,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,Z5371,Z1037,Z1037⟩,⟨Z1653,Z6307,Z1653,Z1653⟩,⟨Z2781,Z7056,Z2781,Z2781⟩⟩,⟨⟨(R u74 Z503 74),Z3875,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1188 85),Z5500,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u110 Z2148 110),Z6513,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u104 Z2902 104),Z7315,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4806 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1381 91),Z5854,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2424,Z6738,Z2424,Z2424⟩,⟨(R u121 Z3149 121),Z7487,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z866 65),Z5021,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1523,Z6054,Z1523,Z1523⟩,⟨(R u99 Z2630 99),Z6889,(R u99 Z2630 99),(R u99 Z2630 99)⟩,⟨Z3303,Z7732,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z187,Z3633,Z187,Z187⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5400,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1762 u97 97),Z6341,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2815,Z7081,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4740 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1223,(R Z5613 u36 36),Z1223,Z1223⟩,⟨(R u44 Z2233 44),Z6554,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),Z7352,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,(R (R Z4853 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1399 27),Z5954,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R u104 Z2475 104) 110),Z6779,(R u110 (R u104 Z2475 104) 110),(R u110 (R u104 Z2475 104) 110)⟩,⟨Z3202,Z7527,Z3202,Z3202⟩⟩,⟨⟨Z914,Z5089,Z914,Z914⟩,⟨Z1544,Z6121,Z1544,Z1544⟩,⟨(R Z2670 u36 36),Z6931,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3341,Z7848,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z5201,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1590 91),Z6166,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2698,Z6977,Z2698,Z2698⟩⟩,⟨⟨Z300,Z3780,Z300,Z300⟩,⟨(R u85 Z1129 85),Z5441,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1878 37),Z6390,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2856 u103 103),Z7126,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z640,(R (R Z4767 u8 8) u72 72),Z640,Z640⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5749,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 Z2358 110),Z6693,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7409,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z776,(R (R Z4893 u8 8) u72 72),Z776,Z776⟩,⟨Z1477,Z5988,Z1477,Z1477⟩,⟨Z2563,Z6825,Z2563,Z2563⟩,⟨Z3269,Z7648,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5321,Z1025,Z1025⟩,⟨Z1641,Z6282,Z1641,Z1641⟩,⟨Z2758,Z7027,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z450 65),Z3824,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1167,(R Z5472 u36 36),Z1167,Z1167⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6478,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u104 Z2888 104),Z7172,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z685,(R (R Z4792 u8 8) u72 72),Z685,Z685⟩,⟨Z1348,Z5789,Z1348,Z1348⟩,⟨Z2398,Z6720,Z2398,Z2398⟩,⟨(R u57 Z3106 57),Z7449,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z810,Z4945,Z810,Z810⟩,⟨Z1509,Z6022,Z1509,Z1509⟩,⟨Z2587,Z6875,Z2587,Z2587⟩,⟨Z3288,Z7694,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,(R Z5377 u36 36),Z1041,Z1041⟩,⟨Z1657,Z6311,Z1657,Z1657⟩,⟨Z2790,Z7064,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z508 74),Z3886,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1194,(R Z5545 u36 36),Z1194,Z1194⟩,⟨(R u110 (R u74 Z2161 74) 110),Z6518,(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R u57 Z2918 57),Z7332,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4812 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1385 91),Z5862,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2432 u103 103),Z6746,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3179 u46 46),Z7507,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z884,Z5033,Z884,Z884⟩,⟨Z1529,Z6064,Z1529,Z1529⟩,⟨Z2647,Z6897,Z2647,Z2647⟩,⟨Z3311,Z7762,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z191,Z3641,Z191,Z191⟩,⟨Z1107,Z5404,Z1107,Z1107⟩,⟨(R u99 Z1811 99),Z6346,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2824,Z7090,Z2824,Z2824⟩⟩,⟨⟨Z565,(R (R Z4745 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1227 u8 8),Z5659,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2242 44),Z6560,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2944 121),Z7360,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z754,(R (R Z4857 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1403 27),Z5965,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2490 57),Z6788,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3211,Z7558,Z3211,Z3211⟩⟩,⟨⟨Z926,Z5096,Z926,Z926⟩,⟨Z1549,Z6128,Z1549,Z1549⟩,⟨Z2677,Z6936,Z2677,Z2677⟩,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z5134,Z933,Z933⟩,⟨(R u27 Z1558 27),Z6152,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2684,Z6945,Z2684,Z2684⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3670,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1112,Z5412,Z1112,Z1112⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6360,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2831,Z7107,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4751 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1238,(R Z5710 u36 36),Z1238,Z1238⟩,⟨(R u37 Z2291 37),Z6674,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2955 57),Z7392,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,(R (R (R Z4865 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨(R u91 Z1425 91),Z5971,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),Z6794,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3246,Z7563,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3456,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1002,(R Z5273 u36 36),Z1002,Z1002⟩,⟨(R u91 Z1598 91),Z6236,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2714 37),Z6982,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z326,Z3799,Z326,Z326⟩,⟨Z1134,Z5460,Z1134,Z1134⟩,⟨(R (R u37 Z1888 37) u38 38),Z6449,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2863,Z7135,Z2863,Z2863⟩⟩,⟨⟨Z656,(R (R Z4777 u8 8) u72 72),Z656,Z656⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5773 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2367 110),Z6699,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7430,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z789,(R (R Z4899 u8 8) u72 72),Z789,Z789⟩,⟨(R u85 Z1493 85),Z6009,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2574,Z6834,Z2574,Z2574⟩,⟨Z3274,Z7679,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3545,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1030,Z5346,Z1030,Z1030⟩,⟨Z1646,Z6295,Z1646,Z1646⟩,⟨Z2771,Z7032,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z492 74),Z3854,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1177 85),Z5489,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2102 121),Z6485,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u104 Z2895 104),Z7303,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u110 Z701 110),(R (R Z4797 u8 8) u72 72),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1355,Z5842,Z1355,Z1355⟩,⟨Z2407,Z6729,Z2407,Z2407⟩,⟨(R u121 Z3132 121),Z7480,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z826,Z4957,Z826,Z826⟩,⟨Z1515,Z6030,Z1515,Z1515⟩,⟨Z2592,Z6880,Z2592,Z2592⟩,⟨Z3293,Z7725,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z141,Z3603,Z141,Z141⟩,⟨(R u85 Z1077 85),Z5382,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6334,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2802 u102 102),Z7070,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4733 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1206,Z5591,Z1206,Z1206⟩,⟨(R u99 Z2214 99),Z6525,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2932 121),Z7341,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4826 u8 8) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1391 91),Z5874,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2445,Z6768,Z2445,Z2445⟩,⟨Z3193,Z7512,Z3193,Z3193⟩⟩,⟨⟨Z901,Z5060,Z901,Z901⟩,⟨Z1536,Z6093,Z1536,Z1536⟩,⟨Z2654,Z6918,Z2654,Z2654⟩,⟨Z3317,Z7767,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z5165,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1566 27),Z6158,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2690,Z6954,Z2690,Z2690⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3750,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1122 85),Z5417,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R u99 Z1850 99) 104),Z6364,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,⟨Z2839,Z7115,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1248 u72 72),Z5734,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6682,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z2976 121),Z7397,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,(R (R Z4884 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1429 91),Z5975,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2537 u97 97),Z6802,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3262,Z7633,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3472,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1013,Z5295,Z1013,Z1013⟩,⟨Z1622,Z6245,Z1622,Z1622⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6990,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3814,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1138,(R Z5464 u36 36),Z1138,Z1138⟩,⟨(R u37 Z1973 37),Z6454,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2870,Z7165,Z2870,Z2870⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4784 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1328 u10 10),(R Z5778 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u110 (R Z2376 u102 102) 110),Z6706,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3074,Z7434,Z3074,Z3074⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4903 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1502,Z6013,Z1502,Z1502⟩,⟨Z2580,Z6838,Z2580,Z2580⟩,⟨Z3278,Z7683,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1034,Z5367,Z1034,Z1034⟩,⟨Z1650,Z6304,Z1650,Z1650⟩,⟨(R Z2778 u38 38),Z7036,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z499 74),Z3868,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1184,Z5495,Z1184,Z1184⟩,⟨Z2117,Z6490,Z2117,Z2117⟩,⟨(R u104 Z2899 104),Z7308,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z705,(R (R (R Z4803 u8 8) u36 36) u72 72),Z705,Z705⟩,⟨(R u91 Z1378 91),Z5850,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,Z6734,Z2415,Z2415⟩,⟨(R u121 Z3142 121),Z7484,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z852 u21 21),Z4995,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1519,Z6042,Z1519,Z1519⟩,⟨Z2621,Z6885,Z2621,Z2621⟩,⟨Z3299,Z7729,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3619,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5394,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6338,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2806,Z7078,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4737 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1216,Z5604,Z1216,Z1216⟩,⟨(R u44 Z2227 44),Z6532,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2936 121),Z7349,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z729,(R (R Z4847 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1396 27),Z5906,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2465 110),Z6776,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3199,Z7520,Z3199,Z3199⟩⟩,⟨⟨Z908,(R Z5078 u36 36),Z908,Z908⟩,⟨Z1540,Z6109,Z1540,Z1540⟩,⟨Z2662,Z6928,Z2662,Z2662⟩,⟨Z3326,Z7845,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z5190,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1584 91),Z6162,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2695,Z6958,Z2695,Z2695⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3756,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1126 85),(R Z5433 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 Z1857 104),Z6387,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2850,Z7123,Z2850,Z2850⟩⟩,⟨⟨Z622,(R (R Z4764 u8 8) u72 72),Z622,Z622⟩,⟨(R Z1252 u72 72),Z5739,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2320 101),Z6690,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),Z7406,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,(R (R Z4889 u8 8) u72 72),Z773,Z773⟩,⟨(R Z1469 u21 21),Z5984,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2557,Z6818,Z2557,Z2557⟩,⟨Z3266,Z7641,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z5311,Z1019,Z1019⟩,⟨Z1634,Z6250,Z1634,Z1634⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6998,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3820,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1147,(R Z5469 u36 36),Z1147,Z1147⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6475,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R Z2883 u40 40),Z7169,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z673,(R (R (R Z4789 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨Z1344,(R Z5784 u36 36),Z1344,Z1344⟩,⟨(R u110 (R Z2381 u102 102) 110),Z6716,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨(R Z3101 u108 108),Z7442,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z804,Z4941,Z804,Z804⟩,⟨Z1506,Z6018,Z1506,Z1506⟩,⟨Z2584,Z6846,Z2584,Z2584⟩,⟨Z3282,Z7687,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5372,Z1038,Z1038⟩,⟨Z1654,Z6308,Z1654,Z1654⟩,⟨Z2783,Z7057,Z2783,Z2783⟩⟩,⟨⟨(R u74 Z504 74),Z3876,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1189 85),Z5502,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u110 (R u74 Z2150 74) 110),Z6514,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u104 Z2904 104),Z7316,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4807 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1382 91),Z5857,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z6743,Z2427,Z2427⟩,⟨(R u121 Z3150 121),Z7488,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5022,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1524,Z6056,Z1524,Z1524⟩,⟨(R u99 Z2632 99),Z6890,(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3305,Z7759,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3635,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5401,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6342,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2817,Z7083,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1224 u8 8),Z5636,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2235 44),Z6555,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2941 121),Z7357,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z751,(R (R Z4854 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1400 27),Z5956,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R u104 Z2476 104) 110),Z6781,(R u110 (R u104 Z2476 104) 110),(R u110 (R u104 Z2476 104) 110)⟩,⟨(R u110 Z3203 110),Z7528,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z918,Z5090,Z918,Z918⟩,⟨Z1545,Z6122,Z1545,Z1545⟩,⟨(R Z2673 u36 36),Z6932,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3351,Z7849,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z5202,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1591 91),Z6168,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2699,Z6978,Z2699,Z2699⟩⟩,⟨⟨(R Z321 u8 8),Z3786,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1130 85),Z5442,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1879 37),Z6391,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2858 u103 103),Z7127,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z642,(R (R Z4769 u8 8) u72 72),Z642,Z642⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5750,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 Z2359 110),Z6694,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7410,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,(R (R Z4895 u8 8) u72 72),Z777,Z777⟩,⟨(R u85 Z1481 85),Z5989,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2568,Z6826,Z2568,Z2568⟩,⟨Z3270,Z7649,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3508,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1026,Z5323,Z1026,Z1026⟩,⟨Z1642,Z6285,Z1642,Z1642⟩,⟨Z2760,Z7028,Z2760,Z2760⟩⟩,⟨⟨(R u74 Z486 74),Z3825,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1168,Z5474,Z1168,Z1168⟩,⟨(R u57 Z2074 57),Z6479,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2889,Z7293,Z2889,Z2889⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z4793 u8 8) u72 72),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u74 Z1350 74),Z5793,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨(R u57 Z3112 57),Z7450,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z813,Z4946,Z813,Z813⟩,⟨Z1511,Z6024,Z1511,Z1511⟩,⟨Z2588,Z6876,Z2588,Z2588⟩,⟨Z3289,Z7695,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1070 85),(R Z5378 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1658,Z6312,Z1658,Z1658⟩,⟨Z2792,Z7065,Z2792,Z2792⟩⟩,⟨⟨(R u74 Z509 74),Z3890,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1199,(R Z5546 u36 36),Z1199,Z1199⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6519,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u57 Z2925 57),Z7333,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1387 91),Z5863,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),Z6747,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3180,Z7508,Z3180,Z3180⟩⟩,⟨⟨Z890,Z5039,Z890,Z890⟩,⟨Z1531,Z6082,Z1531,Z1531⟩,⟨Z2648,Z6898,Z2648,Z2648⟩,⟨Z3313,Z7763,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3661,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1108,Z5405,Z1108,Z1108⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6353,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2827,Z7091,Z2827,Z2827⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4747 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1231,Z5661,Z1231,Z1231⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6561,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2945 121),Z7361,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z755,(R (R Z4858 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1421 91),Z5966,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2493 57),Z6789,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3219,Z7559,Z3219,Z3219⟩⟩,⟨⟨Z929,Z5115,Z929,Z929⟩,⟨Z1550,Z6129,Z1550,Z1550⟩,⟨Z2678,Z6941,Z2678,Z2678⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,(R Z5138 u36 36),Z934,Z934⟩,⟨(R u27 Z1559 27),Z6154,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2685,Z6947,Z2685,Z2685⟩⟩,⟨⟨Z247,Z3726,Z247,Z247⟩,⟨Z1113,Z5414,Z1113,Z1113⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6361,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨Z2833,Z7108,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4752 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1240,(R Z5713 u36 36),Z1240,Z1240⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6677,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 Z2973 121),Z7393,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z764,(R (R (R Z4866 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨(R u91 Z1426 91),Z5972,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),Z6795,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3258,Z7564,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨Z1005,(R Z5274 u36 36),Z1005,Z1005⟩,⟨Z1606,Z6237,Z1606,Z1606⟩,⟨(R u101 Z2729 101),Z6987,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3810,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1135,Z5461,Z1135,Z1135⟩,⟨(R u101 Z1901 101),Z6450,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2864,Z7136,Z2864,Z2864⟩⟩,⟨⟨Z660,(R (R Z4780 u8 8) u72 72),Z660,Z660⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5774 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2368 110),Z6701,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7431,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z793,(R (R Z4900 u8 8) u72 72),Z793,Z793⟩,⟨Z1496,Z6010,Z1496,Z1496⟩,⟨Z2577,Z6835,Z2577,Z2577⟩,⟨Z3275,Z7680,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z5353 u36 36),Z1031,Z1031⟩,⟨Z1647,Z6296,Z1647,Z1647⟩,⟨(R Z2774 u38 38),Z7033,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u74 Z495 74),Z3859,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u85 Z1178 85),Z5491,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),Z6486,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,Z7304,Z2896,Z2896⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4798 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1362 27),Z5847,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2409,Z6730,Z2409,Z2409⟩,⟨(R u121 Z3136 121),Z7481,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4959,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1516,Z6032,Z1516,Z1516⟩,⟨Z2593,Z6881,Z2593,Z2593⟩,⟨Z3294,Z7726,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3604,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1081 85),Z5383,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6335,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2803 u102 102),Z7071,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4734 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1208,Z5594,Z1208,Z1208⟩,⟨(R Z2219 u108 108),Z6526,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2933 121),Z7342,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,(R (R Z4827 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1392 91),Z5882,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2454 44),Z6769,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u110 Z3194 110),Z7517,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z904,(R Z5063 u36 36),Z904,Z904⟩,⟨Z1537,Z6094,Z1537,Z1537⟩,⟨Z2656,Z6920,Z2656,Z2656⟩,⟨Z3319,Z7768,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3384,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z5175,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1570 27),Z6159,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2692,Z6955,Z2692,Z2692⟩⟩,⟨⟨(R Z272 u38 38),Z3752,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1123 85),(R Z5421 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6381,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2841,Z7116,Z2841,Z2841⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4759 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1249,Z5735,Z1249,Z1249⟩,⟨(R u101 Z2313 101),Z6686,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),Z7399,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,(R (R Z4886 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1430 91),Z5976,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z6803,Z2541,Z2541⟩,⟨Z3263,Z7638,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3473,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1014,Z5297,Z1014,Z1014⟩,⟨Z1623,Z6246,Z1623,Z1623⟩,⟨(R u101 Z2738 101),Z6991,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨Z1139,(R Z5465 u36 36),Z1139,Z1139⟩,⟨(R u37 Z1974 37),Z6456,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2872,Z7166,Z2872,Z2872⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4786 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1329,(R Z5779 u36 36),Z1329,Z1329⟩,⟨(R u110 (R Z2377 u102 102) 110),Z6710,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3089,Z7439,Z3089,Z3089⟩⟩,⟨⟨(R Z801 u8 8),Z4909,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1503,Z6014,Z1503,Z1503⟩,⟨Z2581,Z6843,Z2581,Z2581⟩,⟨Z3279,Z7684,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3551,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z5369,Z1035,Z1035⟩,⟨Z1651,Z6305,Z1651,Z1651⟩,⟨(R Z2779 u38 38),Z7053,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z500 74),Z3873,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1186 85),Z5496,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2119 44),Z6492,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2900,Z7309,Z2900,Z2900⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4804 u8 8) u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1379 91),Z5851,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2420,Z6736,Z2420,Z2420⟩,⟨(R u121 Z3143 121),Z7485,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z5017 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1521,Z6044,Z1521,Z1521⟩,⟨(R u99 Z2623 99),Z6886,(R u99 Z2623 99),(R u99 Z2623 99)⟩,⟨Z3301,Z7730,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3620,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5397,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6339,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2808,Z7079,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4738 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1219,Z5606,Z1219,Z1219⟩,⟨(R u44 Z2229 44),Z6552,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2938 121),Z7350,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,(R (R (R Z4849 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨(R u27 Z1397 27),Z5910,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u104 Z2469 104),Z6777,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u110 Z3200 110),Z7521,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z909,Z5084,Z909,Z909⟩,⟨Z1541,Z6113,Z1541,Z1541⟩,⟨Z2665,Z6929,Z2665,Z2665⟩,⟨Z3327,Z7846,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z973 91),Z5191,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1585 91),Z6164,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2696,Z6971,Z2696,Z2696⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3757,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1127 85),Z5436,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1860,Z6388,Z1860,Z1860⟩,⟨(R Z2853 u103 103),Z7124,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z637,(R (R Z4765 u8 8) u72 72),Z637,Z637⟩,⟨(R Z1253 u72 72),Z5747,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2322 101),Z6691,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2981 121),Z7407,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,(R (R Z4890 u8 8) u72 72),Z774,Z774⟩,⟨(R u85 Z1475 85),Z5985,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2558,Z6819,Z2558,Z2558⟩,⟨Z3267,Z7642,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3491,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1021,(R Z5317 u36 36),Z1021,Z1021⟩,⟨Z1635,Z6273,Z1635,Z1635⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6999,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3822,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1148,(R Z5470 u36 36),Z1148,Z1148⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6476,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨Z2886,Z7170,Z2886,Z2886⟩⟩,⟨⟨Z674,(R (R Z4790 u8 8) u72 72),Z674,Z674⟩,⟨(R u74 Z1345 74),(R Z5785 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2382,Z6717,Z2382,Z2382⟩,⟨(R Z3102 u108 108),Z7443,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z806,(R Z4942 u36 36),Z806,Z806⟩,⟨Z1507,Z6020,Z1507,Z1507⟩,⟨Z2585,Z6847,Z2585,Z2585⟩,⟨Z3283,Z7692,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,(R Z5375 u36 36),Z1039,Z1039⟩,⟨Z1655,Z6309,Z1655,Z1655⟩,⟨Z2784,Z7058,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z506 74),Z3879,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1190 85),Z5505,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u74 Z2152 74),Z6516,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u104 Z2905 104),Z7317,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R (R Z4809 u8 8) u72 72),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u91 Z1383 91),Z5860,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2429 u103 103),Z6744,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3158,Z7501,Z3158,Z3158⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5026,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1525,Z6058,Z1525,Z1525⟩,⟨(R u99 Z2639 99),Z6891,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3306,Z7760,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3637,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1095,Z5402,Z1095,Z1095⟩,⟨(R u99 Z1799 99),Z6344,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2821,Z7084,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4743 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1225 u8 8),Z5648,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2236 44),Z6556,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2942 121),Z7358,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z752,(R (R Z4855 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1401 27),Z5958,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 Z2477 110),Z6782,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨(R u110 Z3204 110),Z7529,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z920,Z5091,Z920,Z920⟩,⟨Z1547,Z6125,Z1547,Z1547⟩,⟨Z2674,Z6934,Z2674,Z2674⟩,⟨Z3352,Z7850,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5207,Z985,Z985⟩,⟨(R u91 Z1592 91),Z6233,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,Z6979,Z2700,Z2700⟩⟩,⟨⟨(R Z322 u8 8),Z3789,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1131 85),Z5443,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1880 37),Z6393,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2859,Z7132,Z2859,Z2859⟩⟩,⟨⟨Z643,(R (R Z4773 u8 8) u72 72),Z643,Z643⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5751,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 Z2361 110),Z6695,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7423,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,(R (R Z4896 u8 8) u72 72),Z778,Z778⟩,⟨(R u85 Z1482 85),Z5990,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2570,Z6827,Z2570,Z2570⟩,⟨Z3271,Z7650,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5324,Z1027,Z1027⟩,⟨Z1643,Z6289,Z1643,Z1643⟩,⟨Z2764,Z7029,Z2764,Z2764⟩⟩,⟨⟨(R u74 Z488 74),Z3827,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1170 u21 21),Z5478,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2093 121),Z6480,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2891 104),Z7295,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4794 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1351,Z5799,Z1351,Z1351⟩,⟨Z2403,Z6726,Z2403,Z2403⟩,⟨(R u57 Z3116 57),Z7451,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z822,Z4949,Z822,Z822⟩,⟨Z1512,Z6025,Z1512,Z1512⟩,⟨Z2589,Z6877,Z2589,Z2589⟩,⟨Z3290,Z7696,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3589,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1072 85),(R Z5379 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6329,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2794,Z7066,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z510 74),Z3891,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1201,(R Z5547 u36 36),Z1201,Z1201⟩,⟨(R u74 Z2163 74),Z6520,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2929 57),Z7338,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4819 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1388 91),Z5869,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z6764,Z2435,Z2435⟩,⟨(R Z3181 u46 46),Z7509,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z894,Z5044,Z894,Z894⟩,⟨Z1533,Z6086,Z1533,Z1533⟩,⟨Z2649,Z6899,Z2649,Z2649⟩,⟨Z3314,Z7764,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3663,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1109,Z5407,Z1109,Z1109⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6354,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2828,Z7092,Z2828,Z2828⟩⟩,⟨⟨Z582,(R (R Z4748 u8 8) u72 72),Z582,Z582⟩,⟨Z1232,Z5691,Z1232,Z1232⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6562,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2947 57),Z7388,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,(R (R (R Z4861 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨(R u91 Z1422 91),Z5968,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2506 57),Z6790,(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3233,Z7560,Z3233,Z3233⟩⟩,⟨⟨Z930,Z5116,Z930,Z930⟩,⟨Z1551,Z6130,Z1551,Z1551⟩,⟨Z2679,Z6942,Z2679,Z2679⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z5144,Z935,Z935⟩,⟨(R u27 Z1560 27),Z6156,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2686,Z6948,Z2686,Z2686⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3727,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,Z5415,Z1114,Z1114⟩,⟨(R u99 Z1847 99),Z6362,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2834,Z7113,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4753 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1242,(R Z5714 u36 36),Z1242,Z1242⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6678,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z2974 121),Z7395,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,(R (R (R Z4867 u8 8) u36 36) u72 72),Z765,Z765⟩,⟨(R u91 Z1427 91),Z5973,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),Z6796,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,Z7565,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z5276 u36 36),Z1008,Z1008⟩,⟨Z1620,Z6238,Z1620,Z1620⟩,⟨(R u101 Z2732 101),Z6988,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3811,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1136,Z5462,Z1136,Z1136⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6451,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2866,Z7163,Z2866,Z2866⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4781 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5775 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2371 110),Z6702,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3052,Z7432,Z3052,Z3052⟩⟩,⟨⟨Z796,(R (R Z4901 u8 8) u72 72),Z796,Z796⟩,⟨Z1500,Z6011,Z1500,Z1500⟩,⟨Z2578,Z6836,Z2578,Z2578⟩,⟨Z3276,Z7681,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨Z1032,Z5357,Z1032,Z1032⟩,⟨Z1648,Z6301,Z1648,Z1648⟩,⟨(R Z2776 u38 38),Z7034,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u74 Z496 74),Z3861,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1180,Z5493,Z1180,Z1180⟩,⟨(R u121 Z2109 121),Z6488,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u104 Z2897 104),Z7305,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4800 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1368 27),Z5848,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2411,Z6732,Z2411,Z2411⟩,⟨(R u121 Z3137 121),Z7482,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4963,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1517,Z6038,Z1517,Z1517⟩,⟨Z2594,Z6882,Z2594,Z2594⟩,⟨Z3297,Z7727,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3613,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1083 85),Z5387,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1737 u38 38),Z6336,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2804 u102 102),Z7072,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4735 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1212,Z5596,Z1212,Z1212⟩,⟨(R u44 Z2224 44),Z6528,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2934 121),Z7343,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z726,(R (R Z4836 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1393 91),Z5890,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R u104 Z2463 104) 110),Z6774,(R u110 (R u104 Z2463 104) 110),(R u110 (R u104 Z2463 104) 110)⟩,⟨(R u110 Z3196 110),Z7518,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z905,Z5066,Z905,Z905⟩,⟨Z1538,Z6096,Z1538,Z1538⟩,⟨Z2658,Z6922,Z2658,Z2658⟩,⟨Z3321,Z7843,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),Z5176,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1572 27),Z6160,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2693,Z6956,Z2693,Z2693⟩⟩,⟨⟨Z290,Z3754,Z290,Z290⟩,⟨(R u85 Z1124 85),Z5431,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u99 Z1854 99),Z6385,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2845,Z7117,Z2845,Z2845⟩⟩,⟨⟨Z618,(R (R Z4760 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1250 u72 72),Z5736,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2316 101),Z6688,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),Z7400,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,(R (R Z4887 u8 8) u72 72),Z771,Z771⟩,⟨Z1446,Z5981,Z1446,Z1446⟩,⟨Z2553,Z6804,Z2553,Z2553⟩,⟨Z3264,Z7639,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3483,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1016,Z5299,Z1016,Z1016⟩,⟨Z1626,Z6248,Z1626,Z1626⟩,⟨(R u101 Z2740 101),Z6996,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z429 u10 10),Z3817,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1140,(R Z5467 u36 36),Z1140,Z1140⟩,⟨(R u104 Z2054 104),Z6473,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2874,Z7167,Z2874,Z2874⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4787 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1330 u10 10),(R Z5780 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z6713,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨(R Z3099 u108 108),Z7440,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z802 u8 8),Z4939,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1504,Z6015,Z1504,Z1504⟩,⟨Z2582,Z6844,Z2582,Z2582⟩,⟨Z3280,Z7685,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1036,Z5370,Z1036,Z1036⟩,⟨Z1652,Z6306,Z1652,Z1652⟩,⟨Z2780,Z7054,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z501 74),Z3874,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1187 85),Z5498,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2131 44),Z6494,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u104 Z2901 104),Z7310,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4805 u8 8) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1380 91),Z5853,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2421,Z6737,Z2421,Z2421⟩,⟨(R u121 Z3144 121),Z7486,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5018 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1522,Z6046,Z1522,Z1522⟩,⟨(R u99 Z2626 99),Z6887,(R u99 Z2626 99),(R u99 Z2626 99)⟩,⟨Z3302,Z7731,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z181,Z3632,Z181,Z181⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5399,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6340,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2810,Z7080,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4739 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1222 u8 8),(R Z5611 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2230 44),Z6553,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),Z7351,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z738,(R (R Z4852 u8 8) u72 72),Z738,Z738⟩,⟨(R u27 Z1398 27),Z5946,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u104 Z2470 104),Z6778,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨(R u110 Z3201 110),Z7526,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z911,Z5087,Z911,Z911⟩,⟨Z1542,Z6114,Z1542,Z1542⟩,⟨(R Z2668 u36 36),Z6930,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3339,Z7847,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3401,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z5192,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1586 91),Z6165,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2697,Z6972,Z2697,Z2697⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3763,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1128 85),Z5440,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 Z1863 104),Z6389,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2855 u103 103),Z7125,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z639,(R (R Z4766 u8 8) u72 72),Z639,Z639⟩,⟨Z1254,Z5748,Z1254,Z1254⟩,⟨(R u110 Z2356 110),Z6692,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u121 Z2982 121),Z7408,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,(R (R Z4891 u8 8) u72 72),Z775,Z775⟩,⟨Z1476,Z5986,Z1476,Z1476⟩,⟨Z2560,Z6824,Z2560,Z2560⟩,⟨Z3268,Z7647,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1022,Z5320,Z1022,Z1022⟩,⟨Z1640,Z6278,Z1640,Z1640⟩,⟨Z2753,Z7000,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z443 65),Z3823,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,(R Z5471 u36 36),Z1158,Z1158⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6477,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨Z2887,Z7171,Z2887,Z2887⟩⟩,⟨⟨Z679,(R (R Z4791 u8 8) u72 72),Z679,Z679⟩,⟨(R u74 Z1347 74),(R Z5786 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2388,Z6719,Z2388,Z2388⟩,⟨(R Z3103 u108 108),Z7448,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z809,Z4944,Z809,Z809⟩,⟨Z1508,Z6021,Z1508,Z1508⟩,⟨Z2586,Z6874,Z2586,Z2586⟩,⟨Z3284,Z7693,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3569,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1040,(R Z5376 u36 36),Z1040,Z1040⟩,⟨Z1656,Z6310,Z1656,Z1656⟩,⟨Z2788,Z7063,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z507 74),Z3881,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1193,Z5540,Z1193,Z1193⟩,⟨(R u110 Z2160 110),Z6517,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z2907,Z7318,Z2907,Z2907⟩⟩,⟨⟨Z711,(R (R Z4810 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1384 91),Z5861,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2430 u103 103),Z6745,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3173,Z7502,Z3173,Z3173⟩⟩,⟨⟨Z883,Z5029,Z883,Z883⟩,⟨Z1526,Z6062,Z1526,Z1526⟩,⟨Z2642,Z6896,Z2642,Z2642⟩,⟨Z3308,Z7761,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3639,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1106,Z5403,Z1106,Z1106⟩,⟨(R u99 Z1800 99),Z6345,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2823,Z7085,Z2823,Z2823⟩⟩,⟨⟨Z560,(R (R Z4744 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1226 u8 8),Z5656,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2239 44),Z6558,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),Z7359,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z753,(R (R Z4856 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1402 27),Z5960,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2481 104),Z6783,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3206,Z7557,Z3206,Z3206⟩⟩,⟨⟨Z922,(R Z5092 u36 36),Z922,Z922⟩,⟨Z1548,Z6126,Z1548,Z1548⟩,⟨Z2676,Z6935,Z2676,Z2676⟩,⟨Z3353,Z7851,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5270 u36 36),Z989,Z989⟩,⟨(R u91 Z1596 91),Z6234,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2703 37),Z6980,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3794,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1132,Z5452,Z1132,Z1132⟩,⟨(R u37 Z1883 37),Z6394,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2860,Z7133,Z2860,Z2860⟩⟩,⟨⟨Z644,(R (R (R Z4774 u8 8) u36 36) u72 72),Z644,Z644⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5764 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2362 110),Z6697,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7424,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,(R (R Z4897 u8 8) u72 72),Z780,Z780⟩,⟨Z1483,Z5991,Z1483,Z1483⟩,⟨Z2571,Z6828,Z2571,Z2571⟩,⟨Z3272,Z7651,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,Z5326,Z1028,Z1028⟩,⟨Z1644,Z6293,Z1644,Z1644⟩,⟨Z2766,Z7030,Z2766,Z2766⟩⟩,⟨⟨(R u74 Z489 74),Z3830,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1175 85),Z5481,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2096 121),Z6482,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2892,Z7296,Z2892,Z2892⟩⟩,⟨⟨Z699,(R (R Z4795 u8 8) u72 72),Z699,Z699⟩,⟨(R u74 Z1352 74),Z5820,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2404,Z6727,Z2404,Z2404⟩,⟨(R u57 Z3117 57),Z7452,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4950,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1513,Z6026,Z1513,Z1513⟩,⟨Z2590,Z6878,Z2590,Z2590⟩,⟨Z3291,Z7723,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3596,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1073 85),(R Z5380 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1712,Z6332,Z1712,Z1712⟩,⟨Z2797,Z7067,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4023 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1202,(R Z5548 u36 36),Z1202,Z1202⟩,⟨Z2170,Z6522,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7339,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R (R Z4823 u8 8) u72 72),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u91 Z1389 91),Z5870,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2441 44),Z6765,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3186,Z7510,Z3186,Z3186⟩⟩,⟨⟨Z896,Z5053,Z896,Z896⟩,⟨Z1534,Z6088,Z1534,Z1534⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,⟨Z3315,Z7765,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3665,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1110,Z5408,Z1110,Z1110⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6357,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2829,Z7093,Z2829,Z2829⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4749 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1234,Z5703,Z1234,Z1234⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6564,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2950 57),Z7389,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z759,(R (R (R Z4862 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨(R u91 Z1423 91),Z5969,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),Z6791,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3234,Z7561,Z3234,Z3234⟩⟩,⟨⟨Z931,Z5123,Z931,Z931⟩,⟨Z1552,Z6131,Z1552,Z1552⟩,⟨Z2680,Z6943,Z2680,Z2680⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40272 ok40272)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 122056528871456) (lf 57349)) (node (lf 6912548903) (lf 6862963500321660567580) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567473) (lf 9372081021903331885156) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726115) (lf 6051171642093026263048) (lf 15906726115) (lf 15906726115))) (node (node (lf 756688309476966532) (lf 3408231) (lf 6493992588950267789338) (lf 756688309476966532)) (node (lf 12684992653) (lf 1026907583170740254) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 1071955127001006092) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 8117459179931387346952) (lf 1007733) (lf 1007733))) (node (node (lf 32437673631771) (lf 13087637548) (lf 9445624766435030515744) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 8412499018511429255212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057755) (lf 1112479278249050138) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 8707601870102859120652) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843072142) (lf 7084324427007554584600) (lf 8781713131959281877052) (lf 8191210140627843072142)) (node (lf 35738221977645) (lf 9298023806540972556346) (lf 35738221977645) (lf 35738221977645)) (node (lf 107598678076773038304280612) (lf 882808893070671932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14167680482238152835136) (lf 7305631307199385174030) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1204359) (lf 3195197) (lf 107763951239216) (lf 1204359)) (node (lf 57727649128485) (lf 105563585773596) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602263833815416992) (lf 738665109102297096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441399468076) (lf 108860778528776) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 8707745992987516633114) (lf 9961593105864873598986)) (node (lf 11879702695) (lf 7084333443002902364200) (lf 11879702695) (lf 11879702695)) (node (lf 134155184283858) (lf 1044913185855266830) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 9445795890026731372552) (lf 2056403) (lf 2056403))) (node (node (lf 981886983818403986) (lf 14362894422) (lf 7231916400593078714404) (lf 981886983818403986)) (node (lf 1564823) (lf 1116987273641721900) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 1112485875721568288) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 7305793435686459179020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756967207516209176) (lf 8486340027006813945880) (lf 9445723866517553774662) (lf 10625756967207516209176)) (node (lf 106115557187741) (lf 12885688384) (lf 106115557187741) (lf 106115557187741)) (node (lf 134705543946405) (lf 1071964475467087940) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326211) (lf 7231916388498450808846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 120959433146436) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 1144000075715575836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125358554259650) (lf 990866692798906376) (lf 125358554259650) (lf 125358554259650)) (node (lf 13503584176538450182222) (lf 6051252706886319079432) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1450121) (lf 3375485) (lf 6936714450018637217824) (lf 1450121)) (node (lf 1369129474381430828) (lf 9297996775047603634216) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510272597) (lf 11006828580) (lf 6510272597) (lf 6510272597)) (node (lf 16712114389) (lf 107761535320076) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186381) (lf 1144050657881211000) (lf 8781650068370359042084) (lf 103914386186381)) (node (lf 8120639513) (lf 8412553062806469427246) (lf 8120639513) (lf 8120639513)) (node (lf 122610177982622) (lf 1062937480237834272) (lf 122610177982622) (lf 122610177982622)) (node (lf 9445872513900345131196) (lf 8707863078881247084556) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15235063971) (lf 963853889584152600) (lf 8781713150650979549278) (lf 15235063971)) (node (lf 139100905971869) (lf 136353669906516) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143297191) (lf 1071977669606621276) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211535) (lf 8117459183229922230286) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 140752253354076) (lf 13355786375)) (node (lf 33538393350181) (lf 8412526032412612132894) (lf 33538393350181) (lf 33538393350181)) (node (lf 876611) (lf 12013633548) (lf 876611) (lf 876611)) (node (lf 16040960177) (lf 9445471630853560107016) (lf 16040960177) (lf 16040960177))) (node (node (lf 10671546515) (lf 107212585041944) (lf 8117414157129253093408) (lf 10671546515)) (node (lf 434227) (lf 9150539916047970631720) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 15570108467) (lf 8255152219) (lf 8255152219)) (node (lf 2023639) (lf 6493974566855176880140) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165839) (lf 86871619387416) (lf 8707854091473201627184) (lf 52229017165839)) (node (lf 12685107355) (lf 7084387492795500675124) (lf 12685107355) (lf 12685107355)) (node (lf 7181492323) (lf 1062947929356861476) (lf 7181492323) (lf 7181492323)) (node (lf 9445881518900173848766) (lf 127552879132686) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125906229436579) (lf 7895918118056491204636) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228243487) (lf 139654620758136) (lf 4228243487) (lf 4228243487)) (node (lf 136904835916005) (lf 5682227753418909384712) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277089) (lf 96767358402586) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548869) (lf 3522869) (lf 140748226822176) (lf 548869)) (node (lf 11342766215) (lf 9297933718055750565916) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288241712) (lf 135800423866400) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846282987) (lf 8117206978352254140424) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3211625) (lf 8707601877799440515098) (lf 1155085)) (node (lf 103915460010125) (lf 9150611968144450551838) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 12013649934) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 8191345235418162102280) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251082) (lf 107214061436974) (lf 8781641058972081029152) (lf 85232590957989897477251082)) (node (lf 466983) (lf 7084387488397454164012) (lf 466983) (lf 466983)) (node (lf 68725987057693) (lf 846761400327438362) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 7305703363693911605260) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793629) (lf 9150359763266782461976) (lf 8781641078763290329156) (lf 53328528793629)) (node (lf 68723839311917) (lf 139650460008506) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497681093) (lf 1112510066856788028) (lf 130307497681093) (lf 130307497681093)) (node (lf 17249067257) (lf 8781370833098833657870) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597587) (lf 3375425) (lf 127555160834096) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 9371810766343270563868) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 680003) (lf 806241099449761800) (lf 680003) (lf 680003)) (node (lf 139104127639781) (lf 129751499767816) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 95668115988614) (lf 3359091) (lf 8560181047596826542106) (lf 95668115988614)) (node (lf 11745419407) (lf 9297942731852075089960) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1152999578522771470) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 6493893502061884063756) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 16913031292) (lf 8707655926492527198244) (lf 33537319477275)) (node (lf 2023575) (lf 9371972904725949218860) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 882793492458659872) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 8707745985290935238668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910169) (lf 864774697781821464) (lf 8707908146763358076998) (lf 106113677910169)) (node (lf 139100906021045) (lf 954868680561950784) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003056068993060733092) (lf 1112510067527876678) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211529) (lf 8560081961807954444302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 882795696314450053) (lf 3342663) (lf 130855037943876) (lf 882795696314450053)) (node (lf 12550791341) (lf 9298194926834138529820) (lf 12550791341) (lf 12550791341)) (node (lf 1630279) (lf 1112511162878771208) (lf 1630279) (lf 1630279)) (node (lf 16040943847) (lf 8117288043145546956808) (lf 16040943847) (lf 16040943847))) (node (node (lf 10403111059) (lf 3359103) (lf 8191093047033168429088) (lf 10403111059)) (node (lf 11879702697) (lf 9150449844055423057960) (lf 11879702697) (lf 11879702697)) (node (lf 6510272537) (lf 11812134960) (lf 6510272537) (lf 6510272537)) (node (lf 16980549813) (lf 127552744914956) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719763613) (lf 6346382606463792283672) (lf 8781496952580097933360) (lf 121508719763613)) (node (lf 16711622837) (lf 8486367060699206123566) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 1153009474127421472) (lf 6510338141) (lf 6510338141)) (node (lf 9445872510601273245884) (lf 9445777877827245113356) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 55528088969251) (lf 1134990677303361560) (lf 9445804952201567518828) (lf 55528088969251)) (node (lf 9298023808194401697948) (lf 136353804124246) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266164902) (lf 1071978769118249054) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326223) (lf 9445624756539425865742) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 140752387571806) (lf 13355901063)) (node (lf 59927477755949) (lf 837756398552432670) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925315) (lf 1112477078286237708) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 8191147077034557440008) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 107212853477404) (lf 7305793446681575456800) (lf 14429642887)) (node (lf 1482931) (lf 1035920280117837864) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 15838576691) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 8117288045344570212364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614550765582) (lf 9150296712871999160344) (lf 8781650074967428808752) (lf 86441664369572614550765582)) (node (lf 9224227824150620029082) (lf 9150422829054728552500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 846775148047990832) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841377) (lf 5903651735997144842254) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125906229469349) (lf 9297870667660967264284) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 1117009263874277460) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915945) (lf 6936606350433440595976) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 120956614574106) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 108862657576996) (lf 286739)) (node (lf 15503581351) (lf 6862999529118679597084) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228420168508112928) (lf 806222407751811080) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1941613) (lf 8781289765007005958152) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3195245) (lf 8560081968405024210970) (lf 9887652997285959254020)) (node (lf 8707709976289488437388) (lf 7084324435803647606824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241820741) (lf 806234502782550030) (lf 6241820741) (lf 6241820741)) (node (lf 2007267) (lf 9445723832432693313544) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 13087752250) (lf 8781650066171335786528) (lf 102815008792731)) (node (lf 1564857) (lf 9150449846254446313516) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 1062947928685772826) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 8707655913298387664908) (lf 2072701) (lf 2072701))) (node (node (lf 35736342732825) (lf 7896017195049270280216) (lf 9445732872617296904260) (lf 35736342732825)) (node (lf 68723570810909) (lf 1035930175722487866) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132933) (lf 891820483057057843) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224751809) (lf 7231862345302922264590) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 872488965) (lf 3547567) (lf 107764756545596) (lf 872488965)) (node (lf 101716705222821) (lf 954848889352650780) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728707) (lf 882803942382665736) (lf 1728707) (lf 1728707)) (node (lf 16980484269) (lf 6051225685288554807304) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171593) (lf 3252619) (lf 8707854079378573721626) (lf 1171593)) (node (lf 131404458745999) (lf 8412526037910170271784) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631495) (lf 10335739930) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 8190993956846249820172) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569883) (lf 1117009268907638868) (lf 8117450188125295378468) (lf 51131384569883)) (node (lf 3825639465) (lf 6862999539014284247086) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 891811143248035872) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 8560181039900245147660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953329821) (lf 117657945423896) (lf 8781650099156684619868) (lf 12953329821)) (node (lf 106115557138605) (lf 1144019866924875840) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029942616135) (lf 1044943973187911750) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326217) (lf 8117414147233648443406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 127556637229126) (lf 2617319431)) (node (lf 15772115119) (lf 92369580261406) (lf 15772115119) (lf 15772115119)) (node (lf 127008023044231) (lf 1112516660436992008) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114718383) (lf 6493992579054663139336) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 3539327) (lf 9445471644047699640352) (lf 1237015)) (node (lf 11879686313) (lf 11275075624) (lf 11879686313) (lf 11879686313)) (node (lf 8120868889) (lf 13153894451) (lf 8120868889) (lf 8120868889)) (node (lf 9298276040562678857908) (lf 6051225687487578062860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 990895282853224602) (lf 7895909108658213191704) (lf 8707746005082144538672) (lf 990895282853224602)) (node (lf 12416524441) (lf 126455514972206) (lf 12416524441) (lf 12416524441)) (node (lf 6510338081) (lf 792723702357032996) (lf 6510338081) (lf 6510338081)) (node (lf 115457138711704186634616894) (lf 87970459942926) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894341157) (lf 9298194924635115274264) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 16912449632) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 1153049059969204328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326235) (lf 9445723835731228196878) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061028098481635332) (lf 3244383) (lf 130857722298476) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 7896071241543333707806) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 1112485874379390988) (lf 7449731143) (lf 7449731143)) (node (lf 15906709681) (lf 7305757404690416893960) (lf 15906709681) (lf 15906709681))) (node (node (lf 2214797321) (lf 954870333990141982) (lf 8707745996286051516448) (lf 2214797321)) (node (lf 1482805) (lf 9150611973642008690728) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 15973376110) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 9445453618654073847820) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 92369177608216) (lf 8117450201319434911804) (lf 122606218076303)) (node (lf 35738222026781) (lf 9298023803242437673012) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930162520133) (lf 1112511165563125808) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023611969) (lf 7231817309306648477710) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6641602578041397330052) (lf 92369446043676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 1135032458745249888) (lf 17114325179) (lf 17114325179)) (node (lf 16712016041) (lf 8190984947447971807240) (lf 16712016041) (lf 16712016041)) (node (lf 3522857) (lf 130852219371546) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 129753378816036) (lf 1106053)) (node (lf 26940786663461) (lf 8486313007608072929308) (lf 26940786663461) (lf 26940786663461)) (node (lf 7121298999747529801888) (lf 9127780360) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1639378441399517284) (lf 90169080578056) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171471) (lf 3342701) (lf 7305793443383040573466) (lf 1171471)) (node (lf 61027123601455) (lf 9150359772062875484200) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330785989) (lf 891811142040076302) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 9445732839631948070920) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 13087801408) (lf 9445777888822361391136) (lf 120409073901723)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 738678307805233184) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492541) (lf 7305757406889440149516) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625612834976808796184) (lf 102264782405656) (lf 8191345269503022563398) (lf 10625612834976808796184)) (node (lf 95509714830349899919622172) (lf 9298185936127558189114) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108474179749) (lf 1044942872669356083) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162371) (lf 8560027918612425900046) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 129754989428796) (lf 4630618117)) (node (lf 128105521160357) (lf 1026906483659112476) (lf 128105521160357) (lf 128105521160357)) (node (lf 1459212463387459588) (lf 891787500996575240) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61030076833839) (lf 8117261021547782684680) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1319053) (lf 3473785) (lf 9445777885523826507802) (lf 1319053)) (node (lf 35737416622125) (lf 7084387486198430908456) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 10738393120) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 87970325725196) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569869) (lf 138551552344160) (lf 8707854084876131860516) (lf 51131384569869)) (node (lf 4362543129) (lf 9297969756748374245422) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 1044923081459916832) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 8560280119092047478796) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2617548835) (lf 139648178307096) (lf 9445777921807710224476) (lf 2617548835)) (node (lf 139101174472877) (lf 9298276011418640646208) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407277777095) (lf 1071965574978715718) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260685) (lf 8191237152325639897102) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 122060555403356) (lf 4764852231)) (node (lf 128655344124076) (lf 783713203023888414) (lf 128655344124076) (lf 128655344124076)) (node (lf 1035945575395639430) (lf 1153019920025387016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144045712696983726) (lf 8117306057544056471560) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 8191147090228696973344) (lf 10268893331)) (node (lf 12953460905) (lf 138549740404776) (lf 12953460905) (lf 12953460905)) (node (lf 1549304248956256280) (lf 14764703795) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 8559982881516640485388) (lf 974935) (lf 974935))) (node (node (lf 18144022454287) (lf 6198817661073102192664) (lf 8707755012281399296048) (lf 18144022454287)) (node (lf 11585104751533025091634) (lf 8486529190285791756334) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010313249) (lf 990882084149420068) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 107761669537806) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88255274414894044026257412) (lf 6862900449926877265948) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 139653278580836) (lf 8523358271) (lf 8523358271)) (node (lf 1621353597059760168) (lf 1153052358504087662) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3490079) (lf 9445777878926756741134) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188972293469052932) (lf 3342687) (lf 6936696432321592819738) (lf 1188972293469052932)) (node (lf 11879686285) (lf 117658348077086) (lf 11879686285) (lf 11879686285)) (node (lf 7449731087) (lf 999897532962947084) (lf 7449731087) (lf 7449731087)) (node (lf 17248886961) (lf 7305793433487435923464) (lf 17248886961) (lf 17248886961))) (node (node (lf 101165808427158) (lf 774711499381112872) (lf 8191246169420499304480) (lf 101165808427158)) (node (lf 103916265447589) (lf 9298275998224501112872) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 17180917879) (lf 14698569883) (lf 14698569883)) (node (lf 8523833435) (lf 7305649320498383061004) (lf 8523833435) (lf 8523833435))) (node (node (lf 7010483411371519295630) (lf 8412471985918548705304) (lf 8560181066288524214332) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 9298185932829023305780) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 1112516663121346608) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926620958785) (lf 6051252710184853962766) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113556504708) (lf 9150341751067296202780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751483038) (lf 1144052852273938528) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315742819) (lf 9445363544462503018504) (lf 7315742819) (lf 7315742819)) (node (lf 3260721) (lf 103364830920736) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 127554087092256) (lf 90117)) (node (lf 6912598055) (lf 7084324429206577840156) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567457) (lf 9298276032309361573990) (lf 70922862567457) (lf 70922862567457)) (node (lf 16846266603) (lf 6493893499862860808200) (lf 16846266603) (lf 16846266603))) (node (node (lf 106507) (lf 3424615) (lf 7231862351899992031258) (lf 106507)) (node (lf 15906349229) (lf 1035914782559698974) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 1153019920293822476) (lf 14698602707) (lf 14698602707)) (node (lf 1007715) (lf 8560181037701221892104) (lf 1007715) (lf 1007715))) (node (node (lf 50029859676187) (lf 107213927219244) (lf 8191345248612301635616) (lf 50029859676187)) (node (lf 1098981675520925874) (lf 6862999537914772619308) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 806241100657721370) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 9445471633052583362572) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 94568200896536) (lf 8560181070686570725444) (lf 1318945)) (node (lf 35738221977629) (lf 9371810782835944980538) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307766132963) (lf 891816092325429308) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002361) (lf 8117288046444081840142) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335431) (lf 3277117) (lf 108863462883376) (lf 1335431)) (node (lf 31338833158153) (lf 864776896805077020) (lf 31338833158153) (lf 31338833158153)) (node (lf 1597507) (lf 806234502379896840) (lf 1597507) (lf 1597507)) (node (lf 15906726117) (lf 120955406614536) (lf 15906726117) (lf 15906726117))) (node (node (lf 81605370723245044522893318) (lf 3309935) (lf 9445615755937240875034) (lf 81605370723245044522893318)) (node (lf 12819243183) (lf 783718700582027304) (lf 12819243183) (lf 12819243183)) (node (lf 134154714497220) (lf 1044933529370951694) (lf 134154714497220) (lf 134154714497220)) (node (lf 2056371) (lf 9445804897225986129928) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952621714) (lf 1597536) (lf 7305703376888051138596) (lf 981886983952621714)) (node (lf 2023615) (lf 1144008871808598060) (lf 2023615) (lf 2023615)) (node (lf 138553297895580) (lf 846764694902824992) (lf 138553297895580) (lf 138553297895580)) (node (lf 114852675792889672121417788) (lf 8117450174931155845132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521357631641) (lf 9150422813661565763608) (lf 8560289158177139441734) (lf 88521357631641)) (node (lf 139101174472891) (lf 136352327729216) (lf 139101174472891) (lf 139101174472891)) (node (lf 9003074085041039229124) (lf 1153029268759904324) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 7305703364793423233038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 122058944790596) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 8486529180390187106332) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 116561454579844) (lf 1112510063367127048) (lf 116561454579844) (lf 116561454579844)) (node (lf 13503516619794991923246) (lf 6493974564656153624584) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1450145) (lf 3391869) (lf 7231862355198526914592) (lf 1450145)) (node (lf 1369129474381414440) (lf 105564391079976) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120885333) (lf 16577232932) (lf 8120885333) (lf 8120885333)) (node (lf 16712114357) (lf 108861046964236) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572230797) (lf 1144052856904466556) (lf 9445795905419894161444) (lf 121506572230797)) (node (lf 12953526453) (lf 9150422825756193669166) (lf 12953526453) (lf 12953526453)) (node (lf 139652943790238) (lf 1062947929088426016) (lf 139652943790238) (lf 139652943790238)) (node (lf 9445872513900345000124) (lf 8781650055176219508748) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 8412679151501408124952) (lf 9445795937305731367006) (lf 1368227)) (node (lf 139100905906333) (lf 139652204838996) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266394310) (lf 1112516666208354398) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244303) (lf 8191246159524894654478) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3195229) (lf 127558247841886) (lf 10134610055)) (node (lf 26941055082509) (lf 9150395795362336374814) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 16577036300) (lf 876635) (lf 876635)) (node (lf 17248936169) (lf 7231916385199915925512) (lf 17248936169) (lf 17248936169))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 8560136014899087638560) (lf 14429642899)) (node (lf 483379) (lf 963862685677174824) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 15570722920) (lf 6241869851) (lf 6241869851)) (node (lf 8658034793) (lf 6936696424625011425292) (lf 8658034793) (lf 8658034793))) (node (node (lf 52228882915343) (lf 711652310450946072) (lf 8781641067768174051376) (lf 52228882915343)) (node (lf 16845873339) (lf 102266661453876) (lf 16845873339) (lf 16845873339)) (node (lf 15504023779) (lf 1071955128611618852) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 129751902421006) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413531813) (lf 711654509474201628) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 128108608659625) (lf 5903588682303826657288) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293473) (lf 103364428267546) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 96768029491236) (lf 155655)) (node (lf 15503532199) (lf 7084333436405832597532) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 135802302988339) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958123) (lf 8190993954647226564616) (lf 1958123) (lf 1958123))) (node (node (lf 1206980094170578948) (lf 3309929) (lf 7305703371390492999706) (lf 1206980094170578948)) (node (lf 130304812884133) (lf 9150620975343705309214) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 9530433550) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 8560280116893024223240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957988797898440714) (lf 13087703092) (lf 9445723845626832846880) (lf 85232590957988797898440714)) (node (lf 516135) (lf 9297996777246626889772) (lf 516135) (lf 516135)) (node (lf 68725718556701) (lf 891811142845382682) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 8117360102938608271372) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749209) (lf 6862972505321892069400) (lf 9445723865418042146884) (lf 35736342749209)) (node (lf 68723839311901) (lf 8486457139288823463994) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307497681061) (lf 1044938474622779443) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 9445453619753585475598) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597603) (lf 3408193) (lf 129754184122416) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 10469769244) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 811075) (lf 1112485874110955528) (lf 811075) (lf 811075)) (node (lf 139104127639725) (lf 130851011411976) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805698701) (lf 3391859) (lf 8781541976481743814682) (lf 10805698701)) (node (lf 16040452263) (lf 6862999535715749363752) (lf 16040452263) (lf 16040452263)) (node (lf 6376054855) (lf 1153019920428040206) (lf 6376054855) (lf 6376054855)) (node (lf 9224480056518695862450) (lf 7231763265011608305676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521691) (lf 17047249022) (lf 7231970443788607258660) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 9298276000423524368428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 882803943993278496) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8781532961585907662860) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12953329823) (lf 9298023787849274884120) (lf 9445777909713082318918) (lf 12953329823)) (node (lf 103916399599773) (lf 1026926274868412480) (lf 103916399599773) (lf 103916399599773)) (node (lf 9003074083391570215076) (lf 1112511167039520838) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227913) (lf 8707655914397899292686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3162443) (lf 140750642741316) (lf 1105927)) (node (lf 15772016813) (lf 9298275991627431346204) (lf 15772016813) (lf 15772016813)) (node (lf 12027736550504854511682) (lf 1044909887320383496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17114718443) (lf 8560009900915381501960) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 3383707) (lf 8560027928508030550048) (lf 14161207443)) (node (lf 11879702697) (lf 9298023796645367906344) (lf 11879702697) (lf 11879702697)) (node (lf 8120885273) (lf 16577331248) (lf 8120885273) (lf 8120885273)) (node (lf 16443547861) (lf 129751768203276) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730829) (lf 6862891440528599253016) (lf 8117450194722365145136) (lf 121508719730829)) (node (lf 12953526441) (lf 9298023799943902789678) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 1153019921635999776) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 9445795892225754628108) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 1143997876692320280) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401632412) (lf 139652339056726) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870067985174806694) (lf 1062977062656868403) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 8191345238716696985614) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 129757942218856) (lf 13356032135)) (node (lf 59926672416781) (lf 8412553054010376405022) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 806234502648332300) (lf 1925339) (lf 1925339)) (node (lf 1958065) (lf 8560081958509419560968) (lf 1958065) (lf 1958065))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 8117450185926272122912) (lf 1253401)) (node (lf 1532083) (lf 1116985074618466344) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 15839158380) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 8191075021639542636556) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326811) (lf 9297870665461944008728) (lf 8707908134668730171440) (lf 122606352326811)) (node (lf 1548349) (lf 9297996781644673400884) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 882803945067020336) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 6051225688587089690638) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905424130181) (lf 9371657643955939688476) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114341567) (lf 1117010363385905238) (lf 17114341567) (lf 17114341567)) (node (lf 16712016101) (lf 7231754255613330292744) (lf 16712016101) (lf 16712016101)) (node (lf 3326245) (lf 122056126218266) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 120957285662756) (lf 548883)) (node (lf 15503515783) (lf 7084360458003596869660) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421857) (lf 1112467182413004808) (lf 106115691421857) (lf 106115691421857)) (node (lf 68726792478821) (lf 9445372551661757775880) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11610988677) (lf 3244397) (lf 8781442897289941483546) (lf 11610988677)) (node (lf 1433647) (lf 94569274638376) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 806241099852414990) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 8560289124092278980616) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 107214866743354) (lf 9445732852826087604256) (lf 120407194837147)) (node (lf 1515687) (lf 9298023798844391161900) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 1071955127940530202) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019293) (lf 8781442889593360089100) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53328528777241) (lf 8412526029114077249560) (lf 8707908145663846449220) (lf 53328528777241)) (node (lf 68723570745373) (lf 1116994970223116346) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 891820490371940420) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249050817) (lf 7305649321597894688782) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 120958896275516) (lf 2483101701)) (node (lf 97318121808009) (lf 963856088607408156) (lf 97318121808009) (lf 97318121808009)) (node (lf 1859779) (lf 882780301741817864) (lf 1859779) (lf 1859779)) (node (lf 1135037413930598572) (lf 6493947543058389352456) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1319055) (lf 3375481) (lf 9445723842328297963546) (lf 1319055)) (node (lf 8781505959783715618958) (lf 8486313014205142695976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631447) (lf 16577151002) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 8559928838321111941132) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 1144031966183538774) (lf 8707745998485074772004) (lf 33537319477261)) (node (lf 3825639449) (lf 7084360467899201519662) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 990879885126164512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 8707754992490189996044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12953329817) (lf 10201333784) (lf 9445732885811436437596) (lf 12953329817)) (node (lf 106115557138589) (lf 9298185939426093072448) (lf 106115557138589) (lf 106115557138589)) (node (lf 108203214782563847118798886) (lf 1112516664597741638) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178765) (lf 8560136005003482988558) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 129755660517446) (lf 4764803079)) (node (lf 15772115107) (lf 756691605259616286) (lf 15772115107) (lf 15772115107)) (node (lf 126458200121538) (lf 1062947927477813256) (lf 126458200121538) (lf 126458200121538)) (node (lf 140203773485287) (lf 6936714436824497684488) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2080579607) (lf 3277185) (lf 7231916398394055458848) (lf 2080579607)) (node (lf 12953460909) (lf 125355600674856) (lf 12953460909) (lf 12953460909)) (node (lf 8120967193) (lf 13154803780) (lf 8120967193) (lf 8120967193)) (node (lf 991351) (lf 6493947545257412608012) (lf 991351) (lf 991351))) (node (node (lf 8117414157133615939724) (lf 702645111196188696) (lf 8117459201921619902512) (lf 8117414157133615939724)) (node (lf 16711622825) (lf 136351119769646) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 846766893926080548) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985951) (lf 90169483231246) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88253503491431971867082756) (lf 9372080980121890029592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 17046683744) (lf 4362592315) (lf 4362592315)) (node (lf 66527500754985) (lf 1071986465699643500) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 8560289127390813863950) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496369373188) (lf 3277151) (lf 140753327095916) (lf 1188963496369373188)) (node (lf 59927477723149) (lf 864777996316704798) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181903) (lf 846775145632071692) (lf 5302181903) (lf 5302181903)) (node (lf 2105581) (lf 8117414143935113560072) (lf 2105581) (lf 2105581))) (node (node (lf 3825475609) (lf 107212987695134) (lf 8781532972581023940640) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 9298185926231953539112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 16577839214) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 6493992581253686394892) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 7822176175558769311768) (lf 8560172059089269456956) (lf 122608365592731)) (node (lf 68723839311931) (lf 9371810779537410097204) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162520101) (lf 1044931877552939056) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889590881) (lf 8191048001141289992206) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8412526040113757855906) (lf 756690505747988508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1117019159478976608) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129425576) (lf 8559919828922833928200) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178801) (lf 140747824168986) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 130852890460196) (lf 1204357)) (node (lf 22542605918217) (lf 9297969746852769595420) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 16577003528) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1639370194860933164) (lf 96766150443016) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9961448981879698046982) (lf 3162479) (lf 8117450182627737239578) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 9297933724652820332584) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206597) (lf 1112497969141694478) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023635) (lf 8707908112678497615880) (lf 2023635) (lf 2023635))) (node (node (lf 837756402579759250) (lf 107215269396544) (lf 9445795903220870905888) (lf 837756402579759250)) (node (lf 1466535) (lf 954857685445673004) (lf 1466535) (lf 1466535)) (node (lf 138553297944788) (lf 1112479278651703328) (lf 138553297944788) (lf 138553297944788)) (node (lf 70926889361469) (lf 8117414146134136815628) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756950164884652056) (lf 7896044216647034552344) (lf 8560280150977884684358) (lf 10625756950164884652056)) (node (lf 95509714830349899516968988) (lf 9150620990736868098106) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134706081079493) (lf 1044942877702815812) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227907) (lf 8707601871202370748430) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 130854501072956) (lf 4630814725)) (node (lf 128104447385737) (lf 1035913683048071196) (lf 128104447385737) (lf 128104447385737)) (node (lf 1459221259480481796) (lf 1112497968739041288) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438324271) (lf 8559982879317617229832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1450125) (lf 3539321) (lf 9445795899922336022554) (lf 1450125)) (node (lf 35737416622121) (lf 837761896110571560) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 16577200160) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478164998020239958042) (lf 139651063988320) (lf 8781641061171104284708) (lf 10478164998020239958042)) (node (lf 8120705081) (lf 7084387489496965791790) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 1044933530578911264) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664395965) (lf 8707854071681992327180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6644080675) (lf 7896161310237346398232) (lf 8781713149551467921500) (lf 6644080675)) (node (lf 139101174472861) (lf 9372062987713613070400) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777063) (lf 1153030368271532102) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293453) (lf 8560172033800502018062) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 127558113624156) (lf 9597689991)) (node (lf 128655344107682) (lf 9150368773764572102686) (lf 128655344107682) (lf 128655344107682)) (node (lf 647235) (lf 1153057303420731400) (lf 647235) (lf 647235)) (node (lf 16040960233) (lf 8191093033839028895752) (lf 16040960233) (lf 16040960233))) (node (node (lf 10671562903) (lf 878304192119652376) (lf 8560081971703559094304) (lf 10671562903)) (node (lf 1450153) (lf 139649252048936) (lf 1450153) (lf 1450153)) (node (lf 1794139) (lf 14765416540) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 8707556834106585333772) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165851) (lf 6346391613663047041048) (lf 8781541988576371720240) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 9150620984139798331438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838113) (lf 990890335318802468) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099734106334) (lf 108861181181966) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044227608580) (lf 7084261378811794538524) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 136354877866086) (lf 4228341807) (lf 4228341807)) (node (lf 1621361843598311464) (lf 1153057310265835630) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3178785) (lf 9445795893325266255886) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 7231844337501482516506) (lf 11342520455)) (node (lf 12684992677) (lf 10603986974) (lf 12684992677) (lf 12684992677)) (node (lf 5839167571) (lf 1044933529236733964) (lf 5839167571) (lf 5839167571)) (node (lf 1908913) (lf 8117450172732132589576) (lf 1908913) (lf 1908913))) (node (node (lf 101165338640520) (lf 11274838056) (lf 8560181050895361425440) (lf 101165338640520)) (node (lf 134702591025317) (lf 9372062974519473537064) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846119067) (lf 720660606197432346) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 8117306059743079727116) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 8486258962213521129496) (lf 8560280145480326545468) (lf 8191075032088930599054)) (node (lf 33539064438813) (lf 9150620987438333214772) (lf 33539064438813) (lf 33539064438813)) (node (lf 64328745918533) (lf 1062947930162167856) (lf 64328745918533) (lf 64328745918533)) (node (lf 14167680482238421467232) (lf 6493974567954688507918) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8412526040113757855876) (lf 9297915703657241051164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 7449960547) (lf 78074452492296) (lf 7449960547) (lf 7449960547)) (node (lf 3309873) (lf 107762877497376) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 129753110380576) (lf 155653)) (node (lf 11342766243) (lf 94568469331996) (lf 11342766243) (lf 11342766243)) (node (lf 70922862534705) (lf 2023475) (lf 70922862534705) (lf 70922862534705)) (node (lf 1941739) (lf 6936615357632695353352) (lf 1941739) (lf 1941739))) (node (node (lf 122891) (lf 3457383) (lf 7305649328194964455450) (lf 122891)) (node (lf 15906218125) (lf 1116979577060327454) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 1153057303689166860) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 8707754990291166740488) (lf 1007699) (lf 1007699))) (node (node (lf 85231410240267290920763402) (lf 1144021519279570988) (lf 8560280130087163756576) (lf 85231410240267290920763402)) (node (lf 1098979476296319140) (lf 7084360466799689891884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057749) (lf 792718204798894106) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 6936768482219049484300) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022470681) (lf 7822194189957278826520) (lf 8560280149878373056580) (lf 18144022470681)) (node (lf 68723839311925) (lf 12483035194) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108474425541) (lf 990895278289027123) (lf 128108474425541) (lf 128108474425541)) (node (lf 17249067261) (lf 8560009904213916385294) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597575) (lf 3309885) (lf 120958090969136) (lf 1597575)) (node (lf 57727112224777) (lf 9150449837458353291292) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 738665113665699848) (lf 565315) (lf 565315)) (node (lf 16980484331) (lf 122054918258696) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671480967) (lf 3342703) (lf 8117459189826991996954) (lf 10671480967)) (node (lf 11879702671) (lf 8412499016312405999656) (lf 11879702671) (lf 11879702671)) (node (lf 1098999269653364932) (lf 1062947927880466446) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 78074720927756) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 15436636262) (lf 8117360116132747804708) (lf 1286173)) (node (lf 1368215) (lf 8486529189186280128556) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 846775146974248992) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 8191237151226128269324) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805829789) (lf 9297996766251510611992) (lf 8707863110767084290118) (lf 10805829789)) (node (lf 103916399665325) (lf 138551351017536) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229092) (lf 990900775847247923) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3383707) (lf 8117360104038119899150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 127556503011396) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 9150611967044938924060) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125357547602052) (lf 999873890375589896) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503584176538449985582) (lf 6936696422425988169736) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 792721504878035080) (lf 3416479) (lf 7305649331493499338784) (lf 792721504878035080)) (node (lf 11879702701) (lf 864783493874843688) (lf 11879702701) (lf 11879702701)) (node (lf 5839167513) (lf 11811577904) (lf 5839167513) (lf 5839167513)) (node (lf 16980549861) (lf 120955675049996) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730843) (lf 5829873772398985314328) (lf 7231970450385677025328) (lf 121508719730843)) (node (lf 12416622761) (lf 9297996778346138517550) (lf 12416622761) (lf 12416622761)) (node (lf 139652943757470) (lf 1112518861070893088) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445872513899808129212) (lf 9445732841830971326476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1859747) (lf 9150548914451132366872) (lf 9445804944504986124382) (lf 1859747)) (node (lf 7084401006900703232156) (lf 14362083414) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870068535266394278) (lf 1062971565098647603) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260687) (lf 8560181040999756775438) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 129757271130206) (lf 11208351879)) (node (lf 59926672416805) (lf 9297969747952281223198) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063621130) (lf 806229005090111500) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1958121) (lf 7305703361494888349704) (lf 1958121) (lf 1958121))) (node (node (lf 10671546503) (lf 954870333855924252) (lf 8707709967489032486944) (lf 10671546503)) (node (lf 417827) (lf 9150548923247225389096) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 15570231400) (lf 6376087635) (lf 6376087635)) (node (lf 113643749955258445950943288) (lf 7231844329804901122060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882882575) (lf 8412426949922274918424) (lf 8560289146082511536176) (lf 52228882882575)) (node (lf 12819325083) (lf 7822257255745224917044) (lf 12819325083) (lf 12819325083)) (node (lf 15772459235) (lf 1153019921904435236) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 130851414065166) (lf 2105473) (lf 2105473))) (node (node (lf 95119098552453) (lf 8412426952121298173980) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575611) (lf 963886874932985940) (lf 12953575611) (lf 12953575611)) (node (lf 16712016103) (lf 6051162634893771505672) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 107762474844186) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3408183) (lf 103365099356196) (lf 286727)) (node (lf 15503515811) (lf 7822203199355556839452) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288176160) (lf 806221308240166920) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925347) (lf 8559928836122088685576) (lf 1925347) (lf 1925347))) (node (node (lf 1206988890263601156) (lf 3342697) (lf 8117360110635189665818) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 9298194927933650157598) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820755) (lf 16577052686) (lf 6241820755) (lf 6241820755)) (node (lf 2023669) (lf 8707854069482969071624) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 1116999922052169780) (lf 8560289137286418513952) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 864785692898099244) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 990876586591281178) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 8191147079233580695564) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793625) (lf 6862999526919656341528) (lf 8560289157077627813956) (lf 53328528793625)) (node (lf 33538661785629) (lf 9150548933142830039098) (lf 33538661785629) (lf 33538661785629)) (node (lf 125909316706469) (lf 1044938479656304700) (lf 125909316706469) (lf 125909316706469)) (node (lf 17249067201) (lf 6493992582353198022670) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 873787397950718084) (lf 3440961) (lf 130853695766576) (lf 873787397950718084)) (node (lf 97318121824421) (lf 126454307012636) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 846775145363636232) (lf 1614019) (lf 1614019)) (node (lf 16980484325) (lf 140746616209416) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171597) (lf 3424627) (lf 8191345245313766752282) (lf 1171597)) (node (lf 12819226767) (lf 7084360464600666636328) (lf 12819226767) (lf 12819226767)) (node (lf 5839052823) (lf 1153057303823384590) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 7305550241306580729868) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 963886881576763476) (lf 8707709969688055742500) (lf 33537051025421)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 69825364451359) (lf 882793495881351200) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067049149) (lf 9445615748240659480588) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10805813401) (lf 9371810764144247308312) (lf 8560289170271767347292) (lf 10805813401)) (node (lf 139100906021037) (lf 1116998268757999680) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041038983332) (lf 1044943972181000243) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260681) (lf 7231970431693979353102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 120959567364166) (lf 1006706695)) (node (lf 15772115117) (lf 9372062967922403770396) (lf 15772115117) (lf 15772115117)) (node (lf 12027664488512300269574) (lf 1044933528968298504) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17114718439) (lf 8707583853505326350344) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 3408255) (lf 8707601881097975398432) (lf 14161240211)) (node (lf 12953460911) (lf 9371810772940340330536) (lf 12953460911) (lf 12953460911)) (node (lf 8120967253) (lf 12616958003) (lf 8120967253) (lf 8120967253)) (node (lf 16443547829) (lf 130851279847436) (lf 16443547829) (lf 16443547829))) (node (node (lf 846764701413228684) (lf 7084252369413516525592) (lf 8191237171017337569328) (lf 846764701413228684)) (node (lf 12953526425) (lf 11677728814) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 792723697793630244) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023726687) (lf 9445804899425009385484) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 8486529178191163850776) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298010295745849426076) (lf 15435874400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1908841) (lf 1062977067421630568) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 8560280120191559106574) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7305658333200028598407) (lf 3162463) (lf 130857453863016) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 9150422816960100646942) (lf 33538124849165) (lf 33538124849165)) (node (lf 15705260226) (lf 1112479277309526028) (lf 15705260226) (lf 15705260226)) (node (lf 17248919785) (lf 8707655911099364409352) (lf 17248919785) (lf 17248919785))) (node (node (lf 18143619768329) (lf 1144021518205829148) (lf 8191237162221244547104) (lf 18143619768329)) (node (lf 1466531) (lf 1134999473396383784) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 16577822828) (lf 14832853203) (lf 14832853203)) (node (lf 1121531563521933496) (lf 8560009903114404757516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87421577519247) (lf 6641584554839210524696) (lf 8781695110963702595632) (lf 87421577519247)) (node (lf 35738222026805) (lf 864790090944610356) (lf 35738222026805) (lf 35738222026805)) (node (lf 8634112179769926238370) (lf 891811144321777712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808609) (lf 6493947546356924235790) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125906229502117) (lf 6641584557038233780252) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 9298276023513268551766) (lf 12819325103) (lf 12819325103)) (node (lf 15638241449) (lf 7305541231908302716936) (lf 15638241449) (lf 15638241449)) (node (lf 3375401) (lf 127553684439066) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 122056797306916) (lf 548899)) (node (lf 8486285992611741450374) (lf 7896017197248293535772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 9127223304) (lf 141300197728441) (lf 141300197728441)) (node (lf 68726792478765) (lf 84671522357256) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11611119757) (lf 3260781) (lf 8117414153830718210074) (lf 11611119757)) (node (lf 26941189316623) (lf 774711501327269928) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433477) (lf 846775145766289422) (lf 7852433477) (lf 7852433477)) (node (lf 2007219) (lf 8707863076682223829000) (lf 2007219) (lf 2007219))) (node (node (lf 102814874558611) (lf 1116999922454822970) (lf 8707908125872637149216) (lf 102814874558611)) (node (lf 1515671) (lf 9371810775139363586092) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 738678303241830432) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727732019261) (lf 9445525676248111906828) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 53330676293661) (lf 8486313005409049673752) (lf 9445777908613570691140) (lf 53330676293661)) (node (lf 95507501207548606221221916) (lf 1135009369001033786) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134705812644037) (lf 990899676335603763) (lf 134705812644037) (lf 134705812644037)) (node (lf 17249018049) (lf 8117306060842591354894) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 122058407919676) (lf 4630585349)) (node (lf 128104984289445) (lf 9298122869240100470812) (lf 128104984289445) (lf 128104984289445)) (node (lf 1613893) (lf 1112496869227397128) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 7231817306008113594376) (lf 1957999) (lf 1957999))) (node (node (lf 1450127) (lf 3408249) (lf 8560289133987883630618) (lf 1450127)) (node (lf 1450033) (lf 9150395800859894513704) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 10737836064) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 8707502790911056789516) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 126456924258400) (lf 8707755005684329529380) (lf 51129505521677)) (node (lf 8120639541) (lf 8486313017503677579310) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 990879886938439712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 9445624755439914237964) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 864779649745649816) (lf 136349643374616) (lf 8707908158857985982556) (lf 864779649745649816)) (node (lf 139101174472885) (lf 9298194946625347829824) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214755541699262988326) (lf 1062958370958917683) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195149) (lf 8781496933888400261134) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3342667) (lf 130855172161606) (lf 1543626759)) (node (lf 102266259734690) (lf 8412471989217083588638) (lf 102266259734690) (lf 102266259734690)) (node (lf 117661100425350) (lf 1071955126732570632) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407411994799) (lf 7231862342004387381256) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2080563219) (lf 3309953) (lf 7305703374689027883040) (lf 2080563219)) (node (lf 12953460909) (lf 126455112319016) (lf 12953460909) (lf 12953460909)) (node (lf 1549291054145634328) (lf 13154312260) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 7231817308207136849932) (lf 1040503) (lf 1040503))) (node (node (lf 990895282853224588) (lf 8486204919017992585240) (lf 8191246178216592326704) (lf 990895282853224588)) (node (lf 16711622809) (lf 139649654702126) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 882803944261713956) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887647) (lf 96766553096206) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044227608610) (lf 6198817663272125448220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 126459138850916) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738601) (lf 1112519965682810988) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359007) (lf 9445732842930482954254) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188972292462395396) (lf 3293535) (lf 140753461313646) (lf 1188972292462395396)) (node (lf 11879686309) (lf 9150449838557864919070) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 882803942651101196) (lf 7449862223) (lf 7449862223)) (node (lf 1941681) (lf 8560136001704948105224) (lf 1941681) (lf 1941681))) (node (node (lf 3825410057) (lf 1116999920575774750) (lf 9445615759235775758368) (lf 3825410057)) (node (lf 11363716799950966136882) (lf 9371972902526925963304) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 17180917811) (lf 16846151899) (lf 16846151899)) (node (lf 8389615723) (lf 6936714439023520940044) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606218043535) (lf 7895963151853741735960) (lf 8707746011679214305340) (lf 122606218043535)) (node (lf 33539064504365) (lf 139650057355316) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930430971973) (lf 1044933531652653104) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590849) (lf 8559982882616152113166) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412490009117514285188) (lf 8412471988117571960860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1135043453861691488) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 8707493781512778776584) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 90170691190816) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 140748495257636) (lf 1335429)) (node (lf 31339370061861) (lf 7084387479601361141788) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602264933595480224) (lf 806232303356608520) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1639378441399517228) (lf 103363220307976) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9961593097067773902854) (lf 3211631) (lf 8191237158922709663770) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 9371720700947792756776) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 990890333842407438) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023603) (lf 8781695088973470040072) (lf 2023603) (lf 2023603))) (node (node (lf 981871590655615122) (lf 1116999922857476160) (lf 9445804910420125663264) (lf 981871590655615122)) (node (lf 1466519) (lf 9150539918246993887276) (lf 1466519) (lf 1466519)) (node (lf 121510666338460) (lf 792721498770374688) (lf 121510666338460) (lf 121510666338460)) (node (lf 68727329366109) (lf 8560136003903971360780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625756967207516225564) (lf 837753100017549336) (lf 8707854103567829532742) (lf 10625756967207516225564)) (node (lf 106115557187765) (lf 9298276008120105762874) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079461) (lf 1044942873676283972) (lf 134706081079461) (lf 134706081079461)) (node (lf 3252619) (lf 8781388847497343172622) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 140750105870396) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 1116978477548699676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940565910645915652) (lf 990866690986631176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438291503) (lf 8707556831907562078216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879587977) (lf 3187075) (lf 9445804907121590779930) (lf 11879587977)) (node (lf 35737416605737) (lf 8412553059507934543912) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553853078) (lf 11006271524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 96766418878476) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638235) (lf 1144039662764933220) (lf 9445723847825856102436) (lf 103914654638235)) (node (lf 3825541145) (lf 7822257252446690033710) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 1044923082466983968) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104127525053) (lf 9445723834631716569100) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 954846690329395224) (lf 9445795936206219739228) (lf 11208532131)) (node (lf 103915996946589) (lf 9372081002112122585152) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608413863) (lf 1044956066809086003) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326221) (lf 8707745986390446866446) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3227993) (lf 129757136912476) (lf 10134560903)) (node (lf 128655344124066) (lf 6862999530218191224862) (lf 128655344124066) (lf 128655344124066)) (node (lf 876623) (lf 806222408020246540) (lf 876623) (lf 876623)) (node (lf 17248936173) (lf 8707601867903835865096) (lf 17248936173) (lf 17248936173))) (node (node (lf 10268893319) (lf 13087473688) (lf 8707655924293503942688) (lf 10268893319)) (node (lf 1581233) (lf 7896161319033439420456) (lf 1581233) (lf 1581233)) (node (lf 6376104027) (lf 16577691740) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 9445426597056309575692) (lf 2089207) (lf 2089207))) (node (node (lf 18144022421519) (lf 6641539518842936737816) (lf 8191345257408394657840) (lf 18144022421519)) (node (lf 11585104751532957909018) (lf 9298194936729743179822) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 990882085961695268) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 120955809267726) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 95119098552483) (lf 86871887822876) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341791) (lf 139653412798566) (lf 4228341791) (lf 4228341791)) (node (lf 1621361843598295080) (lf 5239505895649074839560) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3211553) (lf 87971265249306) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11342520453) (lf 3457381) (lf 8560009910810986151962) (lf 11342520453)) (node (lf 11611185293) (lf 125354929586206) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 1062947927746248716) (lf 14430150867) (lf 14430150867)) (node (lf 2105521) (lf 8560172030501967134728) (lf 2105521) (lf 2105521))) (node (node (lf 828750302635278472) (lf 13087604776) (lf 8707755003485306273824) (lf 828750302635278472)) (node (lf 134702859460773) (lf 9372080988917983051816) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 738675004706947098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 8191093036038052151308) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104918) (lf 9150341748868272947224) (lf 8707854098070271393852) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 864793389479493690) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328745918501) (lf 1071955129416925232) (lf 64328745918501) (lf 64328745918501)) (node (lf 14167680482238421467200) (lf 6936696425724523053070) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 1368103) (lf 9371702679952213475356) (lf 1368103) (lf 1368103)) (node (lf 70922862583857) (lf 9298276031209849946212) (lf 70922862583857) (lf 70922862583857)) (node (lf 8255299691) (lf 5682236760618164142088) (lf 8255299691) (lf 8255299691)) (node (lf 3326257) (lf 108862389141536) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 130852622024736) (lf 286725)) (node (lf 11745435815) (lf 7822194192156302082076) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 135800021213210) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040943843) (lf 7231763262812585050120) (lf 16040943843) (lf 16040943843))) (node (node (lf 221195) (lf 3539303) (lf 8191093043734633545754) (lf 221195)) (node (lf 103915728511141) (lf 1134993975838244894) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 9529876494) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 9445624753240890982408) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 13087653934) (lf 8707854082677108604960) (lf 85232590831888008332066826)) (node (lf 516153) (lf 9297969755648862617644) (lf 516153) (lf 516153)) (node (lf 53332555767837) (lf 846761396367941658) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816731) (lf 7231916387398939181068) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 774702705234247704) (lf 8707854102468317904964) (lf 35736342749213)) (node (lf 35738221912093) (lf 136351925076026) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108474425509) (lf 990895284127760444) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002305) (lf 8707583856803861233678) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3350935) (lf 122057602613296) (lf 1335443)) (node (lf 57727649128457) (lf 9298023790048298139676) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 1112479277041090568) (lf 581699) (lf 581699)) (node (lf 15906726061) (lf 127552476479496) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745353871) (lf 3482023) (lf 8191246166121964421146) (lf 11745353871)) (node (lf 16040468655) (lf 9150368779262130241576) (lf 16040468655) (lf 16040468655)) (node (lf 134155184283844) (lf 1071955127135223822) (lf 134155184283844) (lf 134155184283844)) (node (lf 1859763) (lf 6051171644292049518604) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 16644595832) (lf 8191147092427720228900) (lf 18143888236557)) (node (lf 2023591) (lf 9150611975841031946284) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 1112492472791433248) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 8560172032700990390284) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10805829785) (lf 105563317338136) (lf 8781650087062056714310) (lf 10805829785)) (node (lf 103916399665309) (lf 139650862661696) (lf 103916399665309) (lf 103916399665309)) (node (lf 8707908163813707907236) (lf 990900777659367494) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178761) (lf 8191147080333092323342) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 129755526299716) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 9150620974244193681436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026937276495052932) (lf 999873892053663752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538181550126) (lf 7231844327605877866504) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570256915) (lf 3539325) (lf 8117306070738196004896) (lf 5570256915)) (node (lf 106114751783081) (lf 8412580081105698816040) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967255) (lf 12013928496) (lf 8120967255) (lf 8120967255)) (node (lf 16980549845) (lf 122055186694156) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 6198808653873847435288) (lf 8707709976285125509168) (lf 121506840682637)) (node (lf 12416622745) (lf 105564793733166) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 1071955128343183392) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9335178535360133824700) (lf 8707908114877520871436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 1116976278525444120) (lf 9445795942803289505896) (lf 1351717)) (node (lf 9298023808194401697964) (lf 126458199326806) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076843046387410583718) (lf 1062971569863491678) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293455) (lf 8781541969884674048014) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 130856782774366) (lf 13355835527)) (node (lf 33538393350157) (lf 7822257243650597011486) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794243) (lf 806232303625043980) (lf 1794243) (lf 1794243)) (node (lf 16040927409) (lf 8117360100739585015816) (lf 16040927409) (lf 16040927409))) (node (node (lf 14429708439) (lf 963877533110681628) (lf 8781496943784004911136) (lf 14429708439)) (node (lf 417811) (lf 1026913080728879144) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 16577790056) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284712) (lf 7305631306099873546252) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572614550798358) (lf 8486213926217247342616) (lf 8707863098672456384560) (lf 86441664369572614550798358)) (node (lf 16845856923) (lf 837768493180338228) (lf 16845856923) (lf 16845856923)) (node (lf 15369789603) (lf 846773490995847216) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 140747018862606) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125905692598437) (lf 9150296715071022415900) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 9150548947436481200212) (lf 12953575599) (lf 12953575599)) (node (lf 15638257833) (lf 6493884492663606050824) (lf 15638257833) (lf 15638257833)) (node (lf 3227941) (lf 108861986488346) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 107763145932836) (lf 548871)) (node (lf 11745419399) (lf 783712103512260636) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268019740704) (lf 1112466082901360648) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2056427) (lf 8707502788712033533960) (lf 2056427) (lf 2056427))) (node (node (lf 1206988891270258698) (lf 3178861) (lf 8191147086930162090010) (lf 1206988891270258698)) (node (lf 130304812884109) (lf 9298275992726942973982) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933445) (lf 720654013691068430) (lf 5704933445) (lf 5704933445)) (node (lf 2056437) (lf 8781641045777941495816) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 1144021519816441908) (lf 8707863089876363362336) (lf 87421711769747)) (node (lf 1515699) (lf 8412580083304722071596) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 1112510064575086618) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9372081034554964132026) (lf 8560081960708442816524) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293663) (lf 98966247473176) (lf 8707863109667572662340) (lf 53330676293663)) (node (lf 68723570810925) (lf 1026922976333529146) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081112293) (lf 1071960077420576828) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249050873) (lf 6936714440123032567822) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3522881) (lf 140749300564016) (lf 1089541)) (node (lf 92919941079177) (lf 139648446742556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 882780298319126536) (lf 1630403) (lf 1630403)) (node (lf 15906676909) (lf 5903651732698609958920) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879440521) (lf 3473779) (lf 8560280126788628873242) (lf 11879440521)) (node (lf 16040452239) (lf 98967321215016) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038389123694614) (lf 10335182874) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389599349) (lf 8117206980551277395980) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069837) (lf 116561319559252) (lf 8781496945983028166692) (lf 51129237069837)) (node (lf 4362543157) (lf 9372080991117006307372) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 1112496870838009888) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 8191246158425383026700) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677893785) (lf 116558433779736) (lf 8707863122861712195676) (lf 106113677893785)) (node (lf 139100906021021) (lf 1135012667535917120) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1044943977214443590) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 7305757407988951777294) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 122059079008326) (lf 1543577607)) (node (lf 15772016803) (lf 9372080982320913285148) (lf 15772016803) (lf 15772016803)) (node (lf 12027736546106338197510) (lf 1044909888327450632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 9445453616455050592264) (lf 16040911023) (lf 16040911023))) (node (node (lf 945853788618670227) (lf 3441023) (lf 8781388857392947822624) (lf 945853788618670227)) (node (lf 1450159) (lf 116559507521576) (lf 1450159) (lf 1450159)) (node (lf 6510256153) (lf 12617932860) (lf 6510256153) (lf 6510256153)) (node (lf 16443416757) (lf 140746884644876) (lf 16443416757) (lf 16443416757))) (node (node (lf 990879889489084556) (lf 85772107743256) (lf 8560172052492199690288) (lf 990879889489084556)) (node (lf 16711688377) (lf 125356003328046) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 806241101328810020) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 84671925010446) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 9150620972045170425880) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 16643981408) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500755045) (lf 1071984266676387944) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277083) (lf 8707854072781503954958) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3211615) (lf 140753058660456) (lf 1122313)) (node (lf 59927477723173) (lf 105563719991326) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 806241099718197260) (lf 6375989319) (lf 6375989319)) (node (lf 1941737) (lf 8781442887394336833544) (lf 1941737) (lf 1941737))) (node (node (lf 1677910025) (lf 13087522846) (lf 8560172043696106668064) (lf 1677910025)) (node (lf 1466515) (lf 1144006672785342504) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 15972810803) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315186360) (lf 8707583855704349605900) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014032031887) (lf 6862945483724127797272) (lf 8781713125362212110384) (lf 105014032031887)) (node (lf 35738222026797) (lf 9150449850652492824628) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 990888681219186736) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 6936669404126758780942) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229436549) (lf 7084306414808068325404) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 1117018059967332448) (lf 12819325087) (lf 12819325087)) (node (lf 136904835899561) (lf 8117197971152999383048) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457321) (lf 129752707727386) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 127554355527716) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 810733701276532764) (lf 1384489) (lf 1384489)) (node (lf 141300197728417) (lf 12013600776) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792429613) (lf 87970057289736) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 94568470126724) (lf 3309933) (lf 8560136011600552755226) (lf 94568470126724)) (node (lf 34637904994319) (lf 8412490009113151242280) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262509879364) (lf 882803942785318926) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056439) (lf 8781650052977196253192) (lf 2056439) (lf 2056439))) (node (node (lf 120409073885339) (lf 1144021520219095098) (lf 8781695102167609573408) (lf 120409073885339)) (node (lf 2023609) (lf 126455380754476) (lf 2023609) (lf 2023609)) (node (lf 121510733455517) (lf 806234503990509600) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 7231970430594467725324) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293657) (lf 9150395792063801491480) (lf 9445804930211334963268) (lf 53330676293657)) (node (lf 95509714830349899919687708) (lf 9150611983537613340730) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 134705812644005) (lf 990899678147739716) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564759124410560) (lf 8191093037137563779086) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 127555966140476) (lf 2483134469)) (node (lf 101716168319113) (lf 9371909845535072895004) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459221260487139394) (lf 891787497708085256) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 69826438324327) (lf 7305604282303086018568) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155209) (lf 3449251) (lf 8781650062872800903194) (lf 1155209)) (node (lf 26941189365801) (lf 9297969753449839362088) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951430) (lf 12013797408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 84671790792716) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 136352529055840) (lf 8191345250811324891172) (lf 51131384602653)) (node (lf 4362543145) (lf 9150395804158429397038) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612375) (lf 1112511164489383968) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527069) (lf 8191345237617185357836) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1335331) (lf 138548666662936) (lf 8781695135152958406748) (lf 1335331)) (node (lf 106115557073053) (lf 9371981922920320254016) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108608643271) (lf 1062958375723958342) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244301) (lf 8117450176030667472910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 140750776959046) (lf 2617368583)) (node (lf 128654538801314) (lf 9150341752166807830558) (lf 128654538801314) (lf 128654538801314)) (node (lf 126457193447558) (lf 1112519958971924488) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773485231) (lf 7305649318299359805448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 878287699444989976) (lf 8117360113933724549152) (lf 5838725143)) (node (lf 1450157) (lf 136350717116456) (lf 1450157) (lf 1450157)) (node (lf 1549304248285167640) (lf 13288128563) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 974951) (lf 7305604284502109274124) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 9297861658262689251352) (lf 8560181059691454447664) (lf 1302559)) (node (lf 1531963) (lf 1035923578652721198) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 891811143516471332) (lf 6510321697) (lf 6510321697)) (node (lf 141304358756543) (lf 103363622961166) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274378863047984037892) (lf 6641539521041959993372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 136354743648356) (lf 4362592287) (lf 4362592287)) (node (lf 1621361843598311524) (lf 1153051258992459884) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440927) (lf 8707908115977032499214) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188972293469052934) (lf 3318163) (lf 6051252716781923729434) (lf 1188972293469052934)) (node (lf 12685025453) (lf 9371810767442782191646) (lf 12685025453) (lf 12685025453)) (node (lf 6375989263) (lf 891811141905858572) (lf 6375989263) (lf 6375989263)) (node (lf 2105577) (lf 8781496930589865377800) (lf 2105577) (lf 2105577))) (node (node (lf 87971199107208) (lf 1144021518340046878) (lf 8117459193125526880288) (lf 87971199107208)) (node (lf 11363716797751741530148) (lf 9150620980841263448104) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 17181335680) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 7231862344203410636812) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592719) (lf 756688306724732952) (lf 8117459208518689669180) (lf 122608365592719)) (node (lf 33539064504349) (lf 1135006070466150452) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971941) (lf 1044931878560006192) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889394241) (lf 9445426598155821203470) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526037914533249156) (lf 8486258964412544385052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 1144050653250650208) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 8781280757807751200776) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 96767761055776) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 103365904662576) (lf 1597573)) (node (lf 26940786647049) (lf 9297996768450533867548) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933327044768) (lf 1112477078017802248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788191944845590572) (lf 107761266884616) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105863866925062) (lf 3260783) (lf 8560172040397571784730) (lf 9961593105863866925062)) (node (lf 61027123585039) (lf 6641611585233067819048) (lf 61027123585039) (lf 61027123585039)) (node (lf 120960574963908) (lf 999877190588547086) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056419) (lf 9445777875628221857800) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952629915) (lf 14228676692) (lf 6936768495413189017636) (lf 981886983952629915)) (node (lf 1564839) (lf 963864884700430380) (lf 1564839) (lf 1564839)) (node (lf 138553297944732) (lf 806241101060374560) (lf 138553297944732) (lf 138553297944732)) (node (lf 68726792364093) (lf 8707709956493916209164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516225560) (lf 8412553050711841521688) (lf 8781641079862801956934) (lf 10625756967207516225560)) (node (lf 106115557187757) (lf 117660629778496) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497435301) (lf 1062957276212330564) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 9445471634152094990350) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 108864805060676) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 1134992876326617116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377182341) (lf 990890333439754248) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438094895) (lf 9445426594857286320136) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1319049) (lf 3219847) (lf 6493992592248802672672) (lf 1319049)) (node (lf 1369121227842879528) (lf 9150422822457658785832) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798001593970114710) (lf 12013830180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 103363488743436) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682651) (lf 1135043458626453624) (lf 8707863092075386617892) (lf 121506840682651)) (node (lf 8120639529) (lf 837765194645454894) (lf 8120639529) (lf 8120639529)) (node (lf 139652943790294) (lf 1112516662047604768) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445872513900345131228) (lf 8560289126291302236172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351843) (lf 9150539907251877609496) (lf 8707908159957497610334) (lf 1351843)) (node (lf 139100905971885) (lf 14227865684) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 1044956071842349148) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162383) (lf 9445615749340171108366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 130856648556636) (lf 11208302727)) (node (lf 1417261) (lf 810734800788160542) (lf 1417261) (lf 1417261)) (node (lf 745539) (lf 1112467182681440268) (lf 745539) (lf 745539)) (node (lf 1958125) (lf 8781388844198808289288) (lf 1958125) (lf 1958125))) (node (node (lf 14429659287) (lf 954870333587488792) (lf 7231970441589584003104) (lf 14429659287)) (node (lf 1466419) (lf 954855486422417448) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 16577708126) (lf 6241869907) (lf 6241869907)) (node (lf 2023655) (lf 6051252709085342334988) (lf 2023655) (lf 2023655))) (node (node (lf 34636831121423) (lf 7084261376612771282968) (lf 8560280138883256778800) (lf 34636831121423)) (node (lf 12819341499) (lf 9298276001523035996206) (lf 12819341499) (lf 12819341499)) (node (lf 7181475939) (lf 999889283538378788) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099733975230) (lf 122055320911886) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130211) (lf 7822131141761518780444) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341883) (lf 138555109113976) (lf 8523341883) (lf 8523341883)) (node (lf 15638257893) (lf 76974940848136) (lf 15638257893) (lf 15638257893)) (node (lf 3244321) (lf 90170288537626) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11342651529) (lf 3359079) (lf 8707583863400931000346) (lf 11342651529)) (node (lf 15906218149) (lf 139648580960286) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 1112518859728715788) (lf 14698586323) (lf 14698586323)) (node (lf 1153052362330144944) (lf 8707745983091911983112) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 101165808427144) (lf 878307491996762156) (lf 8781541979780278698016) (lf 101165808427144)) (node (lf 846777897163571364) (lf 95669054717996) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1810525) (lf 806234503587856410) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8560027917512914272268) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104910) (lf 9371702677753190219800) (lf 8781641074365243818044) (lf 8191210140627843104910)) (node (lf 68723570860061) (lf 9150449853951027707962) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 1153018270220443696) (lf 59930162274341) (lf 59930162274341)) (node (lf 14167680482238421270592) (lf 7231844330904412749838) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 3154452519) (lf 6641602571436743295004) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 9372063007504822370404) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040960235) (lf 5903597689503081414664) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 120957017227296) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p37003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc42c5341837e07da99fc8350fb94cf6219860d08d94cee307860d0d554ce6275851ea66f182423652958dc24a52304c6090c0e1aaa99ac3ff03394cce12e802301514cbe99780a8a6630b040ce829302ae02a2997c171029947c68f88890a65b13dc08f532b838a097298ac04326294ca621986aaa64f182c992c27d24994c8e0df8254a643154407881a0958306fc0f84821917e208255bcac106da2ada98fc54b0a214c7600d8120a637010c0df9308a63313dc09148239142208a98bc26904ce3cca3dec8270f794c5613e80968fc322843f053138fea0b02988c60b25d70974975825890c722fc431530f8c160974015846ca61b220c45b88cea617182c236530984fa07c2983c4eb0a854c1615793038c164932980c6c70e814bfe305825ca5fb13dc08e52fb8062023297cc45d25b14bde37086dd0a8d460637086dd0a7d45be0bb83f5015145268a4918104ce45ba8c0d181229309ac1399148a5eb06fc01652f386361a9c2e252f1911610ea3e5c08b0f661ed445e88bf0f961ea4083800b00e94bbe0188074a5db0d8408f47cf91421f3a975c1bf05214ba6084810b01aa20240b452e7837e0972972c04101014b8e0308456a5c3088490f52df9372134c5f052dd84f64b6e0df81f4a5b34b4c04652d78e3e09cc09c861d23be023a96ac2ef05da00b2969d1df0c394b4610f81d2a43b00c4113921ca59f16e422b47fb90ee1fea966c20103c94b2e8ef861a912f21dc44b52c986a203f2963c46b0a814b16325846ca587038c25c525f8dba0fc492f475f8dba1d7a960c2e9068e0c0a95fc0730f7f1efc45e87a6a57b3b8409790d690ab215423252bb87d6106a95cc8b10f551bbe36d86eea56f122c28d52b58f824ace45f8890a3f31b6c8fc5261a4c20bd2958c35523f14abe1f5878d083d4ab609a908c86b70b8c080835aa5570b8c1ad52a9862a0c440bc48c99052232c46452a78db60d4c37452a589d2058c08352a38642107a950c1b108394a7e948808ca53b1f0441ac8bf10694a6e41f888ea533478c3d95297884a4a4e01c929301154a5623e84baa52710e4948c7bd104e20f2947c32502f14a3642188b10f85200e45b8802902f232c40b528b825e3f92717c12f1c5d4a267fd8ec1024e3f92943cecd250b049c7f852838db617bc374522d85c60f7408086d30682034c91652818d8a18b439f527f87d2107a93ec6db06a61af42f886e8a4e31b1493842d986960fac16c841aa3db08a418691ed0fd948b60b38809861a48b43eb47a38f46202217ac2e105e949ee36e86fd0eb549e60b18fdc8fdf229c3f752778c621d1293ac50724e704047f452718c5a1d02937c6dd07d61d720bfc801116905ee0bd832102fd49b60cd926b8f6a22fc3ee469f8d3e1cfa934cfe3025e40ca933c6c90e8520be3d1882ea4cb42bc79c8127220922164538884a4c71b6c35f926306261ba2454c6db0d860d2437447a58f4a22a434552638ac6171a930c82b10032314400525f8e121d7a405c7a510160c3243fc8cb10fd497609a8fdca4b71b341825259a4ae3ae40958ec4a4af04bc0938ffe86030ba4180430585d20c1292ac6f706b30b8c1ac525390fe232c3f652518dfa1d72927c605249b06fc12b498986a249324c2c989099a2612926c0df01f5492e0de8214a49311f4251474989e2047217fc2e905fd1d163a4868f0e89491e4f78aad06ee2ae2922c6e101be11f425c52438db61afc4e252418d3e169291fc6c70e8d48f62078ae1861a47b441445ad8db62b822b5c6df041a15ac2e245a78d1e1a8425044218b4e1a442d640ff89223d7207bc0ff062a03da20ec4210622107291dcacd158a1db456452398d96168a91bd2170aea222e41d85d90f3f1e7c4455235a42a485c919c893106f22c441b5231869e1bba42dc835117e216a917c045088948b645b880e88af10bc22b522b8db60d4c3775227a44e0c843b048898bba224445f8888894f1b84325846d090614dc38384b906421d7a24fc49f0d26129a914c68f0d421272913c6dd09721a843ad424784161722120c2410626091a4e2c3530dd926fe91389bf138a13044e34ae586aa1bba570c3550dd9130e2618ae515d6130457044c3a4522b8c2618adea453131c2668adca44f48944e084c31379489626384cd1375488e10885630b89488635f86e6a43f00dc131921d811a486e15f92198f6a22fc3fa5217884a15d401a843a8f3b02343db879d106e10ea90ac5750c35484e3dc92119142219a907c4250afe00ec21d520d8066089403a520b8c0a11b2904c83b0fd321dc3f4520789e61aaa902c05924070a6c04f520189ee11b28eec03723ba02328ffc71f0c3d0236041808ca3fb00ec10f91fb80a601d28fcc6bd0dd5027e042809ea3ef00ec110857903ad47d61a6841e907f22f441f51f38fca47c645f87a8a3df0c343ff91ed9196202a8f5c02b003a11128f4c059013d479e3d991e5917a1efa8f1c8bd0f9547863e688bf0f81477e44b88770f7547760eb87b70fcf22c43f346b58a0a1ad439051db8dbe082c19541eb87e21c241b441df83be07ac01651d986a2037c25d80fb00c2115a8ebc3d7031e103a8eac34d036603f28e9c2110b95474610585c4a39f0cbc17081d107020bca8e6c0df0971472e197836d081107962ae85b283bb11a40ee81e50059265e1978339132d) (ReplayFast.packedGroup 6 0x50b641f8832a85715e421d54298ade10eaa13c43b0b6220cc41f844ea84b0a4c921542387da4e0a2ebc53310e621120e6c5db039a175aa10c8411b12022aa0fc6c70e85507641f87a6a83700d4a0cc83727c5224e30d8893106e10eaa0bc481019d1d563aa853ea82b1c341b440e586560384072802ca827479404e54118f9e1f1404e540f8e22187aa06c7e503ad502e38b8620a8131a942d554078b72114aa02c5770bb1500e22194018d9616929ffc5490a1d4ff6030802ca7f74d8c22253f98e2e18729fbc03327eb087c03a53f3a79610ea9f8c4ab0f4e20fc22653ef809a480a9f6c49108794fae205881910554fa626e8854a7cf019c14980a8a7cb00e49f1c49108714f862718108903f207c46853df8b7e15b29eec4630a214f6e2c685a10d554f6645186428027478c2718013020d4f5e26e884a8027004c40853d58b62113a9e9c44f0c864f464518846a79300c40455361807210e29a8c04d01394c2613592faa5e3013403952e9809a027a966c06701514a9602c929789561132949c29b23d148b60b188a7244f002c04e52258bee0a6c32251ed80ce4b3a8ecc0590899472e02687b323ca027a46ac061085e4bd2469c88111361c82465c03123d9231604392e89187010c98448bf884a4bc245ec083252522de23e91d89163020c9a848af884a4d82456c185245922ae04192968f3b10943ce48a7810e4a9243dc6d7259920c636e92268db3134c91241e58dae07922dac6d70b6916ce36b85b28873109421c443d884a10f221bc425086d10ee212843a86bb0b8c1ae44af8db212ba372c6d30dc91d4636a87508e9f1b543a7410d810e0432082c0870209042e043810a8213021c084444b884e112a227c427089d041e04381068143021405042f385c20bca17bc2e105ed026e042809a81470214051409d810a0272226c4270899209e1e991ca8117020c045408f8106023a048c0830121207e418881e8fe320c43f8468b916e1a2a406c8b71019005e41380168fd7209c3f547d1904e1f423e4c8270f91212e45f884a8fcb22fc3f2485790f6215a3e9c87b0fa521f6453887c91432314455489b918a230a40cc8c510311f5646587d490ef21dc46a482590ee2092436c8a111a5217e450885e8f3722c43cd485d91622172421c8b11085204645e88108f3322f43cc4853917a226a428c8bd10d91a2e456868a909f22bc345446590a21192426c84f08c9212e42684649027214c232481190961192186c8130619203e408830c901b203c18647a1901a0c3200bc7a1002d1e6e3cd80168f331e6400b51e988e602148f452f380821112958c6db25614b0e24292c2a4a31b74928528386a64a0a931c5e124c50b663c682d895cb1b6c57252218db64882918c6db2461271636d89c4a4471b7c91142478dbe091a229c42f08a51d6e36e875a932f0cec4cb47638dba1d8a3aec6dd0eb9122621884888ddb1b6c37646e98db61ba2373c6db0dcd1d8636e8760819f0bbc06746eb8db61baa181c2e90605171e36f85c6a3a71b7c8e945cb8dbe172a2e1c6df0b85473e35c91cea3a31b7c8e845c58dbe17122e4c6df0b911166217845888ab10bc22a456d886615b2220c42d0881111e2168446888b10b422251cd8dc2473225bc6e1096d12fe37084be89731b8425c44bd8dc212f293ec42d27911a7634e92f2a49f1e3c93e524384fe493a2f7c5ef248548be216922ea79f122c28e489f913e21ce4508872a79b09d492653cb906a1ea29c4c27503e908d611a81f48f6b02343da88bf27114f26023849b0b42111a9d2c4ef27494bd601f92f4a78f09d40f853c589561194226884d117e2102451c87711454f0e13a81f2a78316142ca86aaa77f1d34322479d807209c42bf879ca77b017402f832aa77717dc32251eda5de01cc19e91eca77316c42eb53b7887648cc30d53b5898a01ca3d8c8270f614ece3718bcea7631b143a053af8e3e14429d6c05325dd4eae0788557034107ee029937683e707ec00e81f2a75311fc27e53a782da0caa9d2c4ed0d554e8e01c879c902b0c3441888148f9b22fc3e6532b8c1a4caa221c42d08854e861138076a73f1ea46c4c8bf0f69361e6c38d8906554e760f38240a737101c81e5399885a011c222539780624da20f5c2eb03d5219e43388a110714e56275851ca61f194498753938e0e1d7a9c8c71f0c392bf60188227011a486416147cb80621f2a57ccaf915da1db457e538f849611b29c6d21905814e2e156832aa7131ea4039436985d60fbc1b45387855e02a29c2c5590a214e0e1758368a7030abc305825689771b8425d537f8fc206629bec3ff05814dee3da88bf26f31ea49bbc0f100e54dd630786aaa6e709f49b8c1bf04b5220e45b8882a6df182c12c47fd904e1ff29b6c47d0d554dae2b785dca6d3089c8fd52e78c164b9a455c8ab0d154d9e0108122a667008c0fa5313855e182c99947d990f61f62448c891117e4c4a9b2d33d0d554d8e2b7861aa6c300e42ba879ca6bf155c287535d844e4d6e0788076a6b3056c2a8935781e2066a9aac02508d94d4e24585208f5703c416187f700f322c43d5807780f2000403b535189224a5a9a7d1d5069a4d361908418a6971eac45887f6a66f10b499b851aa693126c24c8608a68f1ee43f081a0a66f126c24c9336a68b011c9a053438a7e1b8407384ba90b3)) (q (ReplayFast.packedGroup 6 0x9bc77955e380d2115a5f5c035286d2fa67d48ea9115e3e825f3c5750aee35524ecc9e913ae0de44ec4be5858255448f449bfa3ca47a2453d48d23c2229a36cc9bf0db22f9426484c517d12f965f384cf17d51b6626886d909962f92af0d3bd0101577e2558f0ca8270134a0987b2abbb09ac30e55db82ae1502a97d52f0f71489e9138106a83350643db55d9825e138c08355d7a426143aaeac059089d574e14d8642aba356fc97d55cf85821fd43f98d8923ca0234000809aaa070a6ca8155cd824e09ac04755cb807255caae4c74d0a694b4e9698090ab8f0a14ae2c60504b5570e24895c18872219c28755bf80620134974809d25de01cc1f080d3056e07fc46555bd8f761f1c0468001013956ee09095b9804e096aadbc053089956d609795b38072022aad8c361024156be10085d1045556b60f881f50bd622a2ad5c7610eb60c4434786eaab53193c380c2110b891bfe37f870108d9569e00c802303f1569603092ceaaaf00dc2bb9556a74710949d155a38c164f32ad0c3e52705567e875871721e156763c283f50ca24942acdc6c90e064e0c18883ed24860c02accc76b07b2102aacbc64d0ec156561eb840aab274b143ae4bdb8d1a1a6c2514bd787824b025eacbd515ae2b542e78ad297ab2f5c2ea85d317a92f5e5ed85d117ad564622084430bbe563e00c8456a63f137498f558d810a058c27495470139562e275846cab1300dcac3c271011956162bb91dcaabb109caae55838b621764ac0c79f108d55fe408888f0c3955f6963853f07ee1d72abdc7ef100955e609f84f10a3955de235851caaeb00c4ab9c135011555c6388851eaadf504c3d3556d88ca55ae908850caad31e6c3db550da7fe1374a8655678c061804ab2c49b09321aaaab1c1570a8555860ac809caabf1fac44c555da74e17dca98555ba566186aaacc0312aaf186c8ef808caaab061c1605553857e0284aa8d1e50fe5553e2b18456aa9b16f419553b7884a15d49db554b80420202aa4c4f703014f8e01a93e2aa8f1f2442a529d806a11cc9a8929d08754de601a9378aa8b126425c55298d9a54a2a39c60b28e5204e9ec8812aa87003403a51fd806a47f2aa0c703270554962489524aa7b0994a9e553f80664fc28f9d1f303ad54f62fb953729e5482690481d6aa7700d4248935f10ce10e2a96c7b100e947f6a9691fcaa0b13d4a82553989ea13cca875537912e204aa9ac03b0afe10f2a99c05908e60272a98c843109954be908935eaa5b1ea42bf8835087554ae3e494baaa5307b418054f981e253e2a93c29b01415496a928438a40711e4901552590ce50caa91c7170ab21452a90c3350dc9547e28f851d0d8e1bfc3554017802e20f421d551d8a3a546e2458438aa331c241f8875caa2f0994a5a551590be2112570cae10811544e23e84a0aa2313ec27c950f8b12166c355550da4221192a85c7c1256652d2a84d4332976541e3e4886aaa0b183c236550382b211e405095018c8653fe45187c6a9fb130422654fb82b24d42a7cc04d298953de2cc81f6a9eb138c9afc49126bd53ce2bf94b4a9e312ac29954ef8bee136c40854ed8f7a0242a75c0e70979216e21c885b09a953a636285a4a9cf13ac90554e588ea2042a71d4870121523e09a948ea7170aa49c554e1898a066a0bac17502ee0caaa6fc485097550ce2a69432a9bb53640fd53f183f6014c23793f0a9b713ac28d54d98f5236249e454d789661222a6ac4b10911534e0f0802ca9a30c440be54cf82b613a408353d58ad61162032c06300ca0caa9d3c47127a905be0b793a6a99b520c236537b809a4deaa65c4e302b25044083548f884e523aa64c02303ed531e9cf81faa98b05842a894bb2987066ca60c7e10f8952fe3d391e5297552f6035832aa97711dc0b0809ca97301642398159024e52de04e91e7011552d62fb861aa71306fc9c454b3844a47eaa58c34701f952be07892f0a95b00e42ba94aba90e022a900c60b240152a612b825b040e529e1f682b2a94b152c28654a3808a0a1404b54a1851a010c04b549f8f7e01d2a4ec2630119526e2fa825ca93307142b654678d86519aa4bc59125e55216a4291e8a92b12aca455493895652462d88bc6a91f124445e548d88ee058c050548b88e216c422554818072098ca405489811a521e948843aa90b1f046c4808ca907180c30086aaa9034a7ca155429906a50a2a3fc1f103ea1674181547d89e2482aa3dc79f0bb951e63de8854a8ef4e94355860308d951d61909250a8e70abc12e5471885a11b2a13c471284d51be23b92e8a8db4fbca35c7bf00e1512623b9448a8d307042db856ca8cf0d243755465804e07d2a31c47928c3509404f545f8b3e4e62a25d44b27595176a1291e8a8b74a348f4545989de13c49c1545784c6087c97d939f25dd5156018822528564f2c977545389f21aaaa28c2af2485513ea259396a89b4e7c045544ba73e4beaa24c1630139511e2168445088611b42c4859b288b11fc27a86aaa887362404854418f823624047543f868a1b3c181543d809a01d2442c0470b3e111a43ec3f10e121d8a427c5630b8916062c0887d109d203e442880ea8770a4c15f543988fa12e29f7c47927dd50de1138075279610e2152c2a5248550d6271810aa867137428753ff89ba4ffaa18c83d285f1ef4045542da85a10e2a13c579284d) (q (ReplayFast.packedGroup 6 0x41b409281490e2219bc8a492d320e14fd622d92f90f6e4ae40598f65017e38ac05c8ecd00620134061902d28fa011c9fa901aa8fb116c97c87b7257202cc7b280bf1c5602e47668031009a030c816965100e94be622d80b31eca11cc82a842f08ee419c05f8e2b01723b3401880c3205a02ac046826b25f1116e22d965b1c560104222947d2cda4152a3ed65b28fa38aab36c06108ae158c2ef85c523a20c9418980f925c9599e135808cacb7596c766845b008a10b40558cf119e648bc22180ad0d9612647b2847720ce13aca3885652a0a1aaab2dc031200e599c04587b90fc21edc95c806f01ee03c4b36906d136601dc2ad82272cb559b633d8677205a41d4b35c4072c61599e22d9007015633c46798125024e3fc427894710a3a12649a9c60d2a3d116e80380ab2092116c82a846f20ce13ac9a98ecd0072599c71580532cd34ddc3d48d89106a022c21c93cf824a4f3ab33c45b20aa51f623980b11ec94d4e22d905508e602b47b2445ba092401c055845b1c5603dc01a80f126a63b34a3e906d017640b411380770f521eb441a87e1242e50ac838901b294202b4092814b02863d9481d8ff107fe05640cc547d81e2599a9a9d00708b638ac82480f701e210bc055845d2cce41b4a3e902d0cfa19d483a90710ab61b8ca5692170aea0494093883b10723fc444b885f09e2186426c871126a551f601a80ab044e01dc3d48d89106a022c90b812720e251f47f856678cee41d445ec55b1365116e058806108aa10bc82480ab1eca11dc83384eb016e3b340608039205a116c28d8711117a4be6a739070917b09ac97c445ba09202ac23b906709d6116c24592490d8e147c09288bcacbb1c14ac940aba0be02ac82a84731eca02c405680b31c563b3480394dd806204d4a6e48678872219c286565bacba41d2b29c83b112e1862055c0ab20ce11dc7b280b10156419c23b8f652ca6596ab32c47d2cab039c25c5653acaa38ac055906708ee3d9482f80312ca650bc24580ab20ce4ffc82f56558156419cb2a905eacbf177c91156559c5611dc7b2965520e2597c715806728be110422b901b0b12164483685c523a208941928313016603ec803965781e225c2b2ad665005e595423b96571ec9599623b8f650886597e8249657acae596e0568eccacaf124423b8f65006210e441c921127fe594e09a80b3200d02ae82f80ab20e2595cb2d96531d9a597c2219048acbf1244b2f5653acb602dc221904901721244b295663826a5986288942fa85e21aab2dc02f20e2596c2489655a09201140238ecd2caa406ab2dd0712cb600f405c9652acb73b34b2d901b008e4124b2fcbbf0aaa41d4af6826b2cbb19f4816565b9d9a00bcb2ac27108ba5952b2bc0ab20e2417c22e849f2cae115425884a10d961114917802f008e3b3480d82712cab4be438b95572ca9596633b906cacaf127c00c806b088a1b2c25086a50962114c2ef85c4acab41b433b9074aca7401c71580f701e226baaebc0cd0911511eaeb8090a86f1b1c25040ab885e33c467986052a0a11b427984f70156543ca2391eb0882006422b84a10d221b1c33785c52b5218cc18f825d05064e0a055d05f209202ac33a902c81571244217860508da13dc7f884f32ca602ac7158455096a033c33792f520da02dc80d94811d9902ae2488035087220f43de87b12b6a3b34337906d044e50dc03b804d01e23d940559006aca7012c0308e2b006a50dc337906caca3089c10f906d20361664222486590ca593e41b8436ac9b4a64045564b826a5926aeb808ea97b01a4a5e52c980fe4b22b23d22d0f6559160b88122ac871d34320564181ee1b62b1fc22720d558f6096922cac770114223563980a601cab1bc051101558d659084d1163558ce01a94aeac63156c0d0562f885e11b2b16c1272b6558ae0338454ac53037c25d54c9803253223dac04d0f690b4e169841cac4f12a4b12c47323b1588e14d82beac4301e43db561f82c64d427dec6c70e7d3e667de8f911f3215d47cd4fbd9f7a15e42bf8fd69f7b3ef42bb8fbaac3b052c04b46d388ae12ea1a0c6d30682034c406561ba7b65866023844686f70e1c1c6837b16c12c26584961713fe0db4501561796120dc41bb8b04ac1b0134ab7807496132804581838316113c7eb068f1eabbf577c7844b0bac2e2c4c583836d1615585eb0b8b0906f22c12b0bc373070a2c0a3dac0310f6958567e2816321512e7e5d08ba3098e2e7a06ec0dd01b200b2b09c03500e5584601c808ca57f013495f809eac1f32440268c22ac1b09ac89652f588ce4bd2b05c57f0aee3c9a916d1e323ca11dc91654438ade52aa453d48d114e1f040029442ac13013402c8decac0f4f2c8fd54ab807252aab02c0e30059580e17681c52749580623595ff8dbe1b7432c55e58d9e0c12782d5e51e09451eaff912d2bea447e1398271223d44b6896914704da44a2896c26704c644b2affcebd1e3f57d478f82611e013bfe77f857f1e8d57f6026809aabf71b043764bc9979257ec4d984c7136957ee26584c9179d2f265e289b109a62f22afcc05908e6028aafbc9e713c6134c4a255f584d609941348ef4abe740a476490452be309acaf655218d665482af7c7a3118d251e4f984d3128d25ee269897aabdb00e494f8438abd701640268e64abd311ac04b801d04b5579e096808eabcb) (ReplayFast.packedGroup 6 0x49c0968d228f3710bca7341d989e204fc28f40d9880e0b0200bc09928c6305400b80d919ae076465a92e301825d2432f867319de33d414d84070ab62d345d082110d9b0f9c15946718686107a0ecd463017e305206cc039084a021417382e500b21e6c3e1801703b2517465e4017a8c630540ec8cbd007e00e4212808505ce0b94674867104be09ac1398cc5199a08cc0df82372e6607d40f8856f0d9a036466b8059002d0366602843505be03642d1856325c5036646a93bd046600fc04080d9065616f4150924a8ce3518c60a81d92eae336401c8425010a0b9c172808d0f761ecc45187990096016466b8cbd11aa10bcba492e308aa16bc0718485019e13c4985846d19de17d423c95d283b300e40ec8ce90afe09c4b7d974683b300e4b9e8ccd04da47dc66296fb03b219c467051f7ae7a33341369463182a00e4212808505ce0b94a4e87bb0f661fec3f4879923ee01646708cd72b4a33bc14d866d0582100467a573d8c0a5d5c66c80390e7a0a0c319856f0cea3314b9cd49d04c61eec3f4973ca8c700e4212808505ce0b9402687990f664becb9c8cc528c632f48a4827119c219c46745463ae7233142128039010a0b9c172804d0f321ecc97d879b0f8655a4bab8cd928c633a41398ccd2b4633bc23c85f7013a21340ab810325da32baa31d4632b4633baa31c04d28c55ce62128039010a0134ba6973919de197c67457578072109404282e705ca4f944198799009a30549f2883323c65cfc657883d0f7a00e44588139199a5d24b33949d19d25d56b3d8cbcaea7137429957518bee190aba7c42f241554bea9795caab730d84adc811aae9b021417382e5009a4fbcba5c79b0f855d260608cc4ae8f09c4b9e573f825e5cfa9f6c56f27d95cde133973683b300e417282e10af209b40ec57458d9a168aba1c12f2b6a4a64b9f5741854e596ab9fc2e705c650d2ab4c2e705ca00e4ab495b28bc7158c2f191d0ae7b0b94170803703b14f3e9b093cf2b655cee0228096a5a30b9417092d0ae6f0b8c17081332e6d5ce617382e52ad2599ab9bc3ff0729584e0299612a9e70994a79573589e20514290573384ee0d7c1518254adaf12ac53c520580b211ccb6b9204ae6300fc11d81bf0b2607d2b97c29b243d5cb61aa86eaa76b4ed4226572b89224ffab94d5ed106620f48f287b12b7d506ea0d87b6ae4f122caf65725809a52ea460c4dd0a21139627287a511821c82b91c26b115d5c86236932988624ca2b55d6ab0f6d5c7e41e87b103f552fe02694bf26ed54b6113952d242d5c761468632ae371b04373571980e200340eb45998b324e62b8bc031272e4e7cb3357158ade1102b89c053252d5c462c88444ae1f014c3d9883f252d5c363028256ae170104221541582325052904d20908755c2623b809cae0f122c9b0552daa5a20f2b82c08500b25572b81c47d096d539626e94e4ade3098c048474f87be1bec1ac881f0e9d05feb78817f2a414a5e2379296ae03037c07c55a3854e568ab7fc6f70e415bf635c82f4a5831b3c96046b18d621754372c33f0dc95bee3f487bb01195be640b9254adef3f840978ebcadeb1adc17a56f38be248aab78c6b305e547e636483008f231e441a791f8add70524b7556ef8d7a1b9ab76c3f50ec1504e3b587518de61d429e4d41327915a6623c9698ab0f00e4ac392912a6959fe271967f2532023ab75c7350a3d5ba637d8750a9b300c402694d900e95b9e3679248860b0d1436681e906090d263618348adcb015402b880c86930d2437656e386921b0c180482390461ee2b70d2b900e15b7e41b884ca57710bc21896288f170d3c3c592baadbb0b0c90c808eadb71b042d656d984220acab6bd28d274d227e323889f0a615b563e48878ada7082c11f56d1876e1072b67c0a12aa20b02a78c4dd29e15b3609a808e846f00fc17c823703e15b2e15f8337058145d68ba82671e515b26140961cad8f09849be56c582965ab2b61c143012d5b0601b949cad7f097c98255b189e256c2b5ec73b0d555aeea4f93eea5db13c40a292eca7170cac9c5835f04a95ae610f826305855ade1b0811aac6f013cb1b56b580ce00b2b59d3ef05365ac2b0fc4772c3d5ac6aa882bead5b010cb5656af87fe4eaab56c289012d5a162009684ad574ae49ad56a9864a08f2b53c34705fd5a963058658ad335a6404f436586ca0952b51c059274d5a86234802c95ab16c456a569f8d864b02ab7d56f00e55a763b88ba2ad3715545e7533380324ccab4cc7c711461912b4bc0230ad6115aa59c03329655a56238844ead27158c2e1569184aa5a3e0138120ad1b497c32c568b8246009c12a568980a647eca0e93a6ad0f486c04756858e360e62b41c00b020d5a0611781bd03e159fe0978106acfb484c047567b8516181422d56798b3a162c3555677866a0bdab3ac71f0bee4b4ab39c2e307ba2052b38c2012cdf15742da566d80ce16fc22b565b86c209628ecc47323b1594613f9370abb717dc2fe8580aa574a9402c952b109151f602984ab0bae1132a2ac4e30256041a9fac1370a9a13749d752f9826602428ecc83f23ca01648ec809d0952576a8a4c04d28a9116e0df836104b5113e029844e81574fd482480ab08b64be43db8837257202cc7b2847720ce13ac05f8e2b01723b34018804d018640b422e843925de122c113851d0a36)))) (q (q (ReplayFast.packedGroup 6 0x4e1638b9384af7f00e428d851f0916049460257bd89223ffabddc6d50dae1902bdcc4f1028a147a9dac053276936a66438da8a6eb09749959374af6f09c480557b58ade08ec96e5621843e5884b6057478aa25d1aa70c4c129c15ece13593a2af63049c0cd48c1826a15344604cd989ee3362bd7c5f72429105e20b813d036923fe23788feaf5b089cb4457ab8aa6101c0cf45fd86c20a42273c5fd09ce20422e4c2110b91533e09394cea437486cb3357a9a60a3942bd3c12729595e962d78642af47052429155dba9023a6a2fdc5fb2bb55e863078256af3f15bc9d1579d85d60bb497f579b824e4012bccc47511fd581e01a9217044e581a409c5f710255e5e134871f0c415e5612f975caf271c7c0988510af231e1c928578f907e5c4abc6c5f729c95e2e1ab810aaf1317dc2388810aa8717dc238884aa41300d4907857f04ca087c41e92090f62550abc3c4e32a755226134871f29111d861f58760af0b4f8c812578382b613a429a5781906a4f8abbfc4d10bb55df60fd9010838307042b6577b82ae04223bfc4070e9a1dfabbcc35707315dde2fb861caeeb17dc7155773ad8a387296dc04304fa4b6abb8c8a1110221ea17cc1bf04f60be40fc56a5855e5a92bb2c5f72ec94f6623885b10aea17dc21d8893117e20ec15b93d8a8ab00148f19454aedf20ec44b8620a19715fc2ba90caaedb0e140bf576b8afe5a52bb4c0c900595d9e18880f8aecb00ec2bf826511255d8e17482ed03ed5d86002945485ff078c1a283bd05fd5d7e2fa861caeaf0ba417686950d4e168c0fb5755863e05f2ba3c4ab0a655cf606d832aa6fb09a49be5737907e4e9ab8cc15b2afd5c1613d9304ad2b17dc44953e78582055c9f355e9804e07c2abfc129266954f615892cca72309a49c854d3a58600b29f6c4e327d952262fb957ea8cb1fa4a21d2b92e31497692e8620a867050c98a53ed8256143a9dec0c906554c76212953ca56f101c2a9819ca52306fc1b0827b04a914ce0ad84e90a6549768fb82c2a4af0a041b081412bd24c7404b51f7a5661fd247fc08711fd36f62bf82650c35362ea8f846c9aff4b0c46a4d6f87d210626b3c4070585357e429888e9aa71cec9d24d4982660672691c4030339347602d803f25a9343692b925d1fd1341e0f794d299fb006ca324cfb85d20bb40fc4cef89c604bc2884cd982e24d9c0544ccd8266301a643c6df0dc2302e0338458981304cc8194c079ffe04e47fc4c0581224a4421c4b03826a50ca500c4712b6d23fe2748810904713a40ad8108820b0bbc1758120802f005c64380b3020a097c01c808d0f765d7c41288ff104609fc6034823a3ee5d84411866f1b1523fe1418104904700e44114105820a5c121cbc1bf2eb90b7e2d89694820b02cc082839705be15bca55856f00723334a448d2285bf0e5c500810505c60b8401c867311fe022c3dd882505be099cb9b83950802352216fc03901161ecc8f182e705be0b8c60586050c661ca439b932908da136c278810b1a0d23fe33a8105140219cc20e8397180a2c0c67d8d231a9213c4133840111fe482a581c10519990e5e08286750072359c68e8133072e022a500c1050cea00e46b78a011606022c3db883727da00e404587bb104a0b8c6048d2304ce5a143398d48981300e404587b924221eec41297370c0a18cc3398711207a1564bab4c079aa65cdc68a4b0382725d1c6914a018cea04146b78d671a3a04e4ae583978f762094302944305c60b8431986730e220e5c6bf41058cea28042b78b03198a52ac2b7873d19de3364082858b0b3a0b7c603812718124e94ae9920b06c610c4b3c4c078b16167416f8c07274a574c905836308624ef2082c0391a2a33f409381050116056c3db8d5f106e13ac95b843c99b315bc6779754960728042b78b031a1a5cf2581c675198a59ec500856f19de32f2500ca010e7a5d62500ccd92eaa5d7c17182e104c647dcbac8dbd2ec204d450083af07822c0a500c2e305c227fc1d48a00aec319bc69c4dbd8cde36f2bafc675198952261339488a8a713eca29575d84b6508c12b574383f2566eacd863299b33364ba18caeab731814adc575b804e046abacc6050c65361623586329adf00e46c28d6f1a66208e133973710460232babc4910a29136637184d8ac9b007c01581f0820b0b9c1718039024e5934082574d8dc2039c1955749878e04441e7439788060e5a666c1331999343668694aaae8f04cc09a8d84ae7b33ecba18d329a1b04d40938d0cae731cf40a49338a77f11d49df5731826a52aab82c017190d5bee06d80f8a41300ec904567f88e25c12b3ac2732ce9563623b958ca99704aca654013810e004ab0bc12f2cfd51f6237947caa5711cca95437b86f6585aaabc2712aad509e01d9426add300d49bb52d781064b5a45bc6e1116d4b4601992d082ff0cd40bf52a588e64a9297cc03125f1579e13995e6a23f09ac88f542b806650aab40c27f2e6159de01f9680a8270f64a0955d588e65752b38c3df2dd159462e89670abcb1accb3b445b84f6116aacdc3a92b3521ee2e8887aaba71814b28549d808a110aa4cc60d2931518e1a395e497af1b245eb545d81be4a52961c6e125854a0e35f9282a77b0b7c67e8c072cf1492e35582fd03f147de2bc8ceea3c347840864cef80725ce2674c30303e5335e278962e980b) (ReplayFast.packedGroup 6 0x51c2c3ac47109565c4c3a69873908a21cc2985871ae3e4f8ac37c4f702e20472c35c03330d54e16271812b270961b6029955d88e255728c8d7f5232161ae1129688a9db53b444c5869884e1374c33d5312e25619638b97deb0c709dcb2d49ff92925a9c4ff586186c20552b48c71f0a29557e27881452d21520ea419808911b557c30d4879885a010496a47eb8bb21fac44647d18fa221e2c2fc01310c12a5e2bb8a96b0bb1a843a0585b84e609c48955831806e403a438c4ab02b614cc274812910de21c43e688433062041ac2cc03f0205615e41b843cb0ab124476258538e9a3c0ac28cf1d02523bb254bcb25152e174c59350b1826a42c26eacdd31baa0caa934d269025a04e47f4584f824e3fbac26cd431a8a0caa92dd25b078d302609a8c08b09704d482c584991461902c23c7352f715af639696bcafe71b6c36f868d0d325fcac22cffd024e3f9a504c385141138be7178135024e38e224ec6cb093a1a942d45843826a4172c20d2390d4a128aaa4d5490241558e3a59562a84f0164a135669818259a2c1fc49120b96096802813320714f3ebec87b310664f3ab34c09b304a030cb348e290072022c3db92b901360134c1ed377200959a6c1280c3013638a4026979b007240147f781352cd241728bec4792add08b6118822d06550d961518364a1cb43940998139220d4396872813522f960ee248905ab06f19d4c1b583980c21152c1bc67b013641aac1ac325062603e2819d01304da40cac19c0cd024160c60059296b05f056470a4ccd980e3334c16c13520655a461b09690b05703c4802566989e259a2c14d7c30f516036c0692a4b04f055c976582581363d8aafcc1572bf1608e097922ca63f1c6c98f582188d61482c0fc1c304b9607638d8514b03711dcab750b1824e42c2c0cc1351161605e883812f20fd6056235825ab0271ec49bb58118312064cab758098e7a18ca717ce2f1c915f7603a97810f51572623c84e902c65722beac1612a6556c60998f569987051409083ad2e69140e1aa96fa854f136cbdf410385d20bb40f8409b8182040c15385030136439ca564103816a0a9c281809b0206330ca56410380720a9c2ba843b106647942818103013652b40938dfb1c2a568c97692911c56055c14984790141439e0998e1ca0f30514ad850778916536a7b4c133026a39ca67ece17198704d47114caf9c4254ac71245038186026c70b4103813600e4153810304e260043358e2a854f026c33d8e268207386404dccaf016a485c41e87b11066479401c94ad115e097c13982a70136040c093850325e20614bea93508a073d5c9488f4e8207026c2e68575242e20cc41e87b1295a22bc12f8273054e04948f2883b112e030c3088083086a1094661804d25de085c7b495a3279a439c2fa846b0c1a5f7c23c81030e220274408907902ae140c08e90e119fa48e42904f69a42e52b441980c3084a020cad19291200e01340818fdc998704947be95a3279a4a447c4846b1ed25f7c09787110a3e3e0a04dd217106620f43de87b1295a22bc12f8273054e04948f280390526330caba812701363d5c7ae8c891e9e32341b0845b09e2183409080cd2a3d330e1499217106620f43d894ad115e097c13982a723ca030cc0892e908f26022153c79d23ca030c21282a7198604947bc90c1009a41dcb47c3612cb60954235968ea0ef020c83b81030cd6433a081d1e50bee11e404e810310210a9e3ce80c300720a4c1538f5301370134978818501350a9e1498f7925d20a9c23c90ceae6712ac8894caf816a19ec6579569007202343db92b92c663d82ab4c0c3200550a63db93bda5725ba29a9c2a725fd330e661900c995f32bc9a94cb18f624bc2657c0b50cf6568c15a8caf1ec255a48364caf8cf606fcad1981504e6049409381351ec23fb482d8ce320da40dc673929106c213c465797330542048411893bc995f11e412f9815024e04943ce82b5007250a46588caf11965f72a14c03925220d84278829302424ba467e94290f815f7623c85f70f3a020c2128cb1195e5f7441a884b09b64f3a9a9c79d0cf6405a661ccc3197e049409381351fbe404c1b084f10242009c066935304b555a62fb804d0f3a00e404184252ad2604c0455815818619ec80158138f76228c46584792f7560460618f50b01f09c470c580d907e1ecac05d26b01156026ad19006b00f1d9c0bf58058a321d1ac01c2eb05da0972c00c5f7276d5ffe17583c6affb052428f5695afc25a52bfdc7112f7d5fe638c9776af1f5e3c9f14bf197e22ff43bc8bb2afef11dc40857f58e2e5ddabf9c5ab0be55fc623297efa422144abf6c06108b15fae1499290afd31a8439f57e78e9a5a62bf2c3a904b557e614995f8afc73144626832aafc315fc2ba9016aadf0134ab757df8bee1862bead5a32fa95f763d487c12b7d0f1617482eb07895f6e97d8e18afb313ac8ec5419a8320242bb7c57f2ede483abebc16b027a0d8499657d588f202aa465c479009a1ecc3db91e52572027404f88cb00e55f4e2fb9234afa3020c41d8833107a225c40887bd0c3e140c04857cf8f3a3862be6d45302455f2e3e1884325495f260ab95f8980b00e42488139180959d609c9674af8f17dcb4c57c5892257b2465c0d307c20a74465578faf1e20cabe1cd89106a4f3abe0c13527094ade093815b256d)) (q (ReplayFast.packedGroup 6 0x5c8487752418d1e49025bbcb7706da2ebaa89c8632566544abf7d7ef1129432e21a90cb2e424452432c49110ca1452c34c46f30d142d60b0815921695c86b9090cd0af243c2b90c5750aee430a228d2c3005a114407484bcaa5b0c7c188823ca99b00d4a964729885a54e4a6646258e52189439b9720b28f0494455542180625084aea5945824e48b43d9962cb28700c49f8594189d6163ac2bc7052c155b8e3639248a47b0a0481e4b6b84e2615a583c605072d2c1621581bb0f310ac615880a88e4b120423f81208e4750f43d4883528550e36391872507260e345b847258e462c4c1c88b048e470e1c1c58383160d0d161a291f88d031c8c340872488231b5c19b8201247910360f196e2860f1044183840c96c31e24b05438f8a9643821bec38f06fa2d821b7c36f07120e045b5593f885a1624a3b593d808263e60308080b127087cc18c227202d56e63b798f8a9ef0de4c4948ff884e23fa912c2832b71333e23c9224996f04cc66746fb808e53da1efc3df0df50bee0998cb6847308e417d5741807260c2a6fc60b2e81038e07194de8f97021c3e5489f88ea227aa8fc46b2a3d64ee29285530e9a246c5d8875b09de64e6382846cb26f1eccad959358f823624b6056e1844e01e28eec21f00625b048ee87b7001a5b82c99c1f5287e07e2a2ac5572c914d7e0ac85570922138c9af95c128aa2182c98d37b2ae964be2459508b25b1b2c250592b807252e2c94c5292069649e8f39574b24b17dc23a8642af13109cbc44013825e11e40ac80130f6655cc00080052995163e216930a8b07160c2c751f3806647cca1e55378bee54dca5a59238d4a1692c90c26503ad647e0229710af034fbcbc087c0a83f097caf65229a452507aaeec5f72bb9647614d92e0b2371a9434884a0b18f09c42fb98c6b2334fbcc8bc7bf2741549e23c9526b22b19d4b345631880e03c4b18537fa6fe1f12b2fc64f2cbd644e2b2862d29d164460738122b21f114cc86d5e32871642e91780c4ae8309dcba0537184f64dc2c84c03701194f46b5193d1320f16c42fb84710c8564160b185d6a83300e4a0c5903898e2f32b05c65107eb0fd43ae528bac163bda896d28b208116ae362869f0b55447e88f912c937f26fc447590184c609ac89c58ff897a2f22c7bd8f7208d63f6c2a8ec0b1f70fb412d58f98ece1db45d758f1863a1aa425c58578072615a77fd8f11dfd615ec2b8090b1ef09c41359120a86300e4a18843cb1eb411c78382651ded63cec7890470aee3bdac78c5750af23c02b58d6b1013d4ef69de87c2b1df1edc41b93e48cab19541088568aa132c0c09a950910d60004c76c7bd2ae51bd697980612a9e1bd2c75c3ff2d9d63a62b7963a8343100c0d058db80824bcc22186cb31b5589eb4c87c30e96210cb13853eb1cf055499658e589ee58bab0ec28f2c39638e8f29202b1c304cc45558df803201ac427844491971ecc8f288cab1bb1814c6dc60d0b49232e9f788cab1b317dc9c858d782e2150ac6ad3e3302700d402698131079634ea4e98d1a6926312be0c26b2d9a1eec3dc889724224fe423197c0a98f47dc06c46f5a5e65004b854613a98e599a2afc55f0c261bd42c058cf8f721f84b8cc5512e3163360188090b1970504b5658c982b254cabb8c08f0f761ee444b92112a274f7430f45d788ee12ac2eb96248fa71b04a89413b85ea04ec3e98806aedb1dd4bb6557b85e655ec11546e78bca1b9c377869106261712a0bc5eb24412c2636b855d2ee128762cf92f286f72c241bd8a1d14220dbc5094a1d87020dd450e40fb864a0c4c07d410f81c2043ca0b5461809a5182c63c71725b16316216958ab187400c82d81351d911bee37d8358b18304bc0454485809a0564a6580052add033e24280e3019d5c260269708b17f1b0437558bd85da0bac13a8254b177019c22b5355a6aa02a2c5cc225044230a2c58c28b31615ad617682ef085e5ad2c5bc13f020917fe2ff958aac6f58dc4144dd385260a6c6e958b58c5e5712c59c60530055e76149979cb1630bac174873d02920f32c57c2ed05d651ca6e9c2ed05d64bfc6e94c6598ba056463258ad820a33fac55c2eb05d2289c50958a984be5712c53c2832b8b0bb417595c4b14b09f4c51c31b06320bb4175825504b6182c1594185b14606340c28a22b14726a40c4894cb143315410f8d62b13f55449be55c785da0bacae3589d808a0a34c4e451388c6144a98cd1e72b65371e14982549a230bac1778d112632371a9a9c03d27f931e617682eb26a531960ab82eb05de31746328161024613dc63c589d85da0ba42cf81f8b1370a4c97f54f785da0ba4a7b5815b02a048ac2cc23330b14ff617682ef085e4ff2c4cc1430209625e02d8878944f289c1bc8a1cb12b051408258938d6e5bfac48c28f012d04162788104b11f0bac174988f31222e541b68b76b1230bac1748373070a2d9ac47c2eb05d22db45be8379175d623604a8154b1175054966458f8b1e51daa69c067085e58acb4b94d2b0a7614c77e540f8ade503c28d58898fb6066ab48c1372d21621ea7287b2b10b1c4496c588384e65fe2c40c2710c3d15a62b485c4aabf09dcaaf42fb85f6165c0f9587fb0025ebc0009737ae6e223a123c2472d2615ac0fa587d824e426ac24d849108d61ee0b880a8b0af615c3db587989ee05c42a058778c0a) (q (ReplayFast.packedGroup 6 0x19dc337807d05d2077422b95a700960c64351875d042e0c3c6aa827b0836360e6558ca50d461a543a08c9508021c64c478bbd0eda2ee26aac29b08f25ac20eec1f700fa08ec18d831905660c7403682ed05d60bbcc5181dd04b9347e64192fb18b101f618c831b05660c3c17682ef047a01f403d96a13005344664b8a371b25340e6528a371b6d31e62f3869c924b16c44924ac7992253cc64b4ab7807e5d8a558c05931c52aae2b7997e946f0164239829b2d61193e17582e9156e0bac1748373070a2aaa0fbc1f72b8e34440fb86650d4e1a5418d830f05da0bac51b8dcd0cd619a412286e91562169497f864f17a928de63c8a3695630ba498d4a37861e0c6c6888665048a07dc31a86a70d2a0c6417582e90cd21ba46aa80ad0172107c51b98a5330216945ea922f0c9a2f9c5638ab1157a0db45784a37861e0c6420f86950dd20c6c12286a305da0c7417582e905de40bc68f8d83008607c404a8289146e407c3a08d030252100cc554d8398520c3c18d82450d4e1a542d28d4f17aa48bcc5c85af246e35aa6aac6690cca37446ba830f0636344412281f7063202b405c841f1a76101cc5286a70d2a66042d29017158e48bc6a5c57f1b35344605b81f78cd607dc6634bb38c360bee2b792f283ef2ecc334866b315e199418d830f017e07dc10b823f1a220c3c18d823f042e0bb417592ff173209ec149968705f632dc6924d1185da0bac1778c8318ba319c20382c30fe64bfc46a91e5052647a463b41f7b15e197c3348bb3017e33ac17682e91a2200fc0f881f70ade355417682eb05de4bfc46a827b0526360c6a58dbb207a627c8f44d83b2f2360c6929551a3d2554406c4d5585da0bac65592ff04f60a4ccbc8c949a23199432f8bb319d61a5435385a525e635546888c6a9aab199432f8669176633ac34a86a70b4a4bcc187866b063202fc20f82ed05d6355466987bb0ff6556c6e88d3b31360362aadc2ed05d6626c9704d558d2a1a9c2d28c8318f663cc6338221080e2b1a688d017115e3552669d667321200e46aa4c939ba6101cae7815702b205846884bb38cd2197c33598af0cca2ecc6498c7d1b9a660c6528dd32439324e187831b048a0c6418e8cd319265f8c6068c592f3a4b84cbc8c23185a09ec5cc4c9385da0bacaad8ca319263172aadc2ed05d6556c63d93090f761ecc44b91e532fa186aaadc04d05da0bac113989b2d620afc22e955b0fe9334e669976f8ade0c6c18c830f063a5f8c2bb857518465dbc618597d88ba626c974597b8ade328c2bb857519225dbc64b4cd399c615bc2bb857532f65dbc669597b85da0bac6358c93b13648725d9c30f063619ac33282450cbe62bc6498d7b1aea31bccbe804d25f61eec3d987b7112e479441b92171ad62eccaab861b1a9e15bcbb7c0472ec52ece17682eb08ba65ea57ad76f0dc61c445fe4af195e22b9c57a876d0e9d2e66c5798a296f31a8c34a8319061e0bac174836b0e32106c3a08bb316f20db45cc59838cbe314acc0d89306360c64187831d2fc60884611597f80865d8acbec66b185165eec4d809eb2f31c6420088910c412fbe1f080d310151ca62cd872897572eac3ba8beea53f00e494f843c894b10c4216851f094932ee3879328996732cc0938cbaa0ff613c83f597787ce0b3420f587db0fa3c8acbac3eb0ebd65cec0b8ec0b2e33434cb88ec4a40f1c1c9034f159e2a1c5c788469b8d3612820dec03f037929f60ac8a7cb2e33ae40958eb6b02f410409a8ffaa16342c4c0b59019df64492107d9710386083c12a4efbb2023cec1328efab2e3070cb50825aaa5b119c0165265aa5a107a117c46b26e106f611781bca0fb4994cb88ed9026a41f2cb8d97124c927564ea89f2b0fb61f48755971825604bc776596f9bce3c3c1128ef2948b15542a48f4493fb11a4319435b87ba0d6a4fbc52b07c61d422e8c9f70ba229124fbc9fd13ea173c4fb49fd8ba6175452149d593fa14ac4ea596d80de03f2cb5c33f03fe08aacb4c7730ed22932cb3c02704b96596278851ab2c70dfc934596187d205f2527c76d149d654651e8a3f0ece2902934c773207941ee099812d20f506f60de81f4826349a40988ebeb0a309d499150e3a1c6614476c50e3a1c6425c099907ca1c704b409390e293c315144f0903498031db43b98c00aa9328dc0bc4131a4d23adc0988ec497ff1d9c57745d1948e17444fc4bfd97fe2ff43b48bee946f552408d450b8a16142449749eb84e61c7cbb849e193c227ac519852f148127ae2958529146d27864f189e10a4e27aa8bad17504d209ac78b420984126542b54c351259201fcb54595fab1240e2c44c159245a6222c98c031326165760b0854d09ba175ac76d8ed10d5656e2aa871719dd656601a93f0b0370584c0d54bba3ce52eacabd7d90f4d4f3e27593ceaa4b00e409a9524a90f00d4a4392fab2ab12acc3992a4a68f55d409a9346968f2d1cca9cb4d0ee22d521a2c1612a4d078e0f18344b2a3081401656fd86ee5bf2ca7c7050eb5653624885552b81651e245994696d715fc5b5594b840e0acaca4c047037e4f3413a97a10c1a586e9ed961b0d561b3c0fc54ed807253b4bd75733ae6644020edc60504b107560198070800f076c00381d4aebb1c34bae5831b2924494c188e58b29365248af821f1d15652611082251ccd21c62378870ae43) (ReplayFast.packedGroup 6 0x26fe22e81dd0126173418d831903ee0acc34a830f18aa314c14d81e78ce61ba40f3445d83ba024c2e6807d06360c640fb82b308ba26fc51b8c552ede3034550c5f70c36223c44c91e50f7a480c000808c946f0bb41758227009a53346aa8da119025c5c97d8db90f76225c22b825d003217d49fd49bf994e3044cbd8c5d11874bec372d1df296911760ee809303ee01f418d8319056662942e681f73302117437285771ac6583c6aa46e583ee117430885cd0d2a1a9c2d2998105da0bac552829b04ba31542fa9235245e368222ec6110b9a1a5435385a5194e30442fb9235245e325a0eec1dd1911106610f96b90ed61dd457d41dd83ee0c6c35385cb0d3a19bc33b85df0b5e01f418c82b3061e0c740ee9353156e4bcc11f8dd718fa324c05f984c847f07dc17682eb047e32046b18da119a615fc3dd88972936186a11fc29b08f217dc321889d1b124acc6698c6b29e631d20eec1f70d3a19bc33b85df0b5e01f418d83190566077462a8c5918a60a6c23c85f708ba190c372889d181a4acccbf922f184653cc61841dd86321a8c0fb869d0cee1d74337807d06360acc18782ed063a0bac11f8dd51bb2077464098a304ba10642fa8d8f0802282a20cd2fb0f761fec18d831905660bb417598a304ba09ec2fa98a1141626fc15f41dd8d3a19dc6ec83190cde0c7418d830f1baa1a8c3ae85df0bca0baccbf922f3142358c6d0857f16f22bc455e409383ee0c6c18c830f063a077404986771b9e328cbf1829b08f24fbc02696b10f8266046c492fb314a31ea11fc04d0536355411f82c1043e1062372c5f718de1b9220cd3ef0f821f1c6c492b311464bec20c8d6518d6101c05c8d16883310642fb8ccf1186320c9b1997e91871dacbbb44199bae31f4200804320720a24081409386321a8c0fb875d03ba0c6c159830f063a024c6e78ca32fc6374414d93ef0f8e1fecca982c081270c6435181f70eba01f418d82b30d2a0c3c17682eb05d219bc04998a304ba17d420c829b1ba631546ec89bf1416320446182813142106c3a08d8f0e322b2a505cc5500624b6404687190f76363c3fd827b31420b0a4dfc2bb0802363c1408c8100624b643b5877715dd106617582ed06360c640fb82b304ba17d4c51866f00fa106462a8c5918a61174140827b181a1b96611803725b264243dd87fb11460b043b58cce88bb314c62c86a30d2a0c641878c2d08361d0461444198cde0c6435181f70eba08fc16082bf07f6087c20c93ef0f8236249598b471bae3594a5a8aab1a3d106616083fb06321a8c0fb875d168e376211fc04d06321a8c3ae831b061e0c743fa87f3256647949f795fd013e37546ec815708ba11dc9fc8dc9260e3702049c66f063207dc18d82b3061e329c6528cab182217dc049841b05da0bacc51825d05020ee41db846b18ba147c01892d90e2e3272049c09308ae00640fb8ca70cde32942fb8c1119560c64351875d00fa0bac17498a3047e324410f803308320a0462e80c525b21c4438b83c90292327220cc2eb05d20a4464a80950802491a11fd76304f617ac6c1409383ee19bc18c831b05660c740369803194e32942fb8cab05da0bbc23596a1314600bc0498c5d018a4b6438887170e323274bfe8c9483bb0c6c18c81f705660bb417592e303ba08fc33b866f3146097420c8ca7194a324405b8c5d32121eec44b8ac70c9f0beca5a441988d61064971829b05d60bbc05b80bf0c9e549c94981571a62048c0ac8d0a8c9f1f043e38d890ff60b0432784071aca6424641464f9a2e64246334419a5c60c6c18c830f063a358c6dc8dd51bb202fc6a380b719020a4401b94b92f82344cc4a8dc0847f0c6c18c81f70566373c6518daf31660a6c80b86a70d2a16946e692f31b3626fca7941dd80de01f418d831903ee0acc187803f156e040c31781dd047e373c65197571b1a0a6c22186e50c9e02fc20c46e587fe02fc69d464f8d461a5417582e916662cec1bc837716966014505423f838e0c6c18c82b30d461a5418782eb05d219dc2f5841b0e8208fc3278aa116662cec5a48b4b06621adc51b464f85d60ba4327833715522ce45a28b5f16ba0db435986e495530cdc17582e915522d6c5a18b3704020dcc35b957a95530bac17487752eda40f41b98b308c9f2a7c553976d155108fe11f82bb0c9e363c14d8c94847f0c64351875d05d60ba411f8bbb16e62ef45c18bb7159a0cfc3578a3786f21b96100957a847f08fc3728bb5177218f4adc8dd88dcb07fc17582e90dca2dbc5bf83310d6e0de4abd46e58d5e65ac3b387f111761b9211fc2eb05d22ab455c8ac915960de4c0341dd80fa00fc13d810280fb0c3c18d807d047e0bacae981dc83cf2d4457f8b530c5e173c5a741dd80fa0c3c18d823f03ba079cc5141dd83ee085c03e830f0636091463c92e303ba4bcc51b8d7d1ad635ecc3f8d6c946f4bcc51b8d111a065ebcc3f889919321ff4b114a37a5e60c6c18c830f063a37546d08575274602dc64041dd9aea373c6518a371b5d01f60fb86a30d2a0c6c18c830f063a17c433b866f0eba01f40ee8dd51afa3764637841b0e82363c2008719177a56e45dc4c6f84f6628a614c4010e322d2a0eec1f718f217b433b866f00fa08ec2cc82e903ba115cad392371ad630a401a827b1af617dc8178d690e324b64c528c6ea46f07dc63c85ed0be2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4415945c180d6170422b48d5819e2352578c47f09412b5602696ba95971374a0587170a9655ac44a4ac981ba03e2563c5170a324cda55ec27125f52ae63718ab7a8f620ea556c04d24192aae01c812f09c65702554c71f2cc12a661318ff4952f0214bfb46a385c20f5c8f786a2946f061caca4885869e1ba242ac3eb272503961f980e48df70fccb9e46a38d6e0e1417945a58d825cb2177c3512d5201fc96481c7064a05fc2e6824481d303a4b0242ed875e5502168d4a10b3e2214ab385192e390b1624598e8850f153cc3a42798b9a60da119c5f708f221520fbc49116d5079e138964883bb0bac17784f72c8901f60f38cc700fa097cae281f703ba079c03e825f04f209941198c6a84f307dc0f3807d04be31f4119c0ad314507de0ee807d04d6098cc548d6083bb01f412f95c500fa07741358cea83bb07dc0ee807d04be0bb417482330bda07e40218c60846707dc0ee81e700fa097c17682eb05d207c40f986fb005e010c2b785eb0bbe31d463e8b993146095412d8c8131760a4c2fa867718ee320c238843b1076225c451861927761d9c3b48bce83bb079c03e825f06360c3c12281dc83ef071c0fb807d04be00fc081823b04663734135827918f507de03e825f2b8a07dc2e681e700fa097c353869506360c3c1438d7b04e2353c0ee8245007e33ecc5198970b450a1e0fb85cd03ce01f412f831b061e0bb4175826b04c60a1c6b041f78b9a079c03e825f06360c3c17682eb03ee08cc13c8c6b050f628c12d81dd08d23474122427980fa079c12f831b061e02dc12281dd197d08cec54807c83ef01f412f95c519d6079c03e8265198d079e03e825f05a10776353869505da0ba40f881f3008e168a049c03125b101f603e80b503ce01f40fb86a70d461a5418c830f046619ec33a867d0d3a1d7437492e30126616405b85a525e628dc54b81dd164a2ca4593863d0ede2c041668b0e812708cc03e867b0d2a19d417682eb058a024c13c825d04ea31f4c6e966925e6367a049c07d0d2a19f433a86a3012609dc3a0409380fa19ec14382330cea1a5435385a525e607740f3867d03ee1a749718a9705aa0c3c37483190d461d745f8809317552a5e6e88dbb30fe368a0eecbe703ba405a121d1cb25f508ce1218233008e01f417682eb050e040c1658254850f09d403e423380fa19d41198287146f411cb348c7c850f01f433d8233050e366c04d8c7a850f08cc0f385f7048601f433e82ed05d628dc91a8c75192e368c01892fb08f201343d992d923ca1c6404f8d8105260a1c12a4a3780fa19d41198c312cd23032121c31b00fa19ec18782430cea1a5435385a50cfa1ba40fb869d17aa338a168c2ed05d60b3c12a4233817601f20f3c07d03ee1a8c34a8319061e19ec33a867d0eba1ba46ec81e704660b4413a8319063a0c6c1878dd51b9e1a9c34a85a51ac64bcc2bb8af51b410b4618c831d06360c3c6ea8dcf0d3a1a9c34a98590b4a2a5c6b1423383ee01f433d81e7015e19d43538695046602dc2d28c8125e659a46d041e783ee315403e82ed05d6079c16582d104a9079e0fb807d06320c7418d830f0cea375433d8dcf05da0ba40f382251ac602ec640809b1b42011c9e341e783ee01f433e8dd90cf60c3c34a86e906321a8c3ae867503ce0b5454a8a9d0eda2a620f3cdd906321a8c3ae869524760f143a08277152a1de454c407d83ce19bc671830f0636079c337807d0162091433986950dd207dc34e98b517a9282e203923a883318bc54943c5a4762be43b587750eee2fda11fc0312f59079e675807d03ee0f1433b869d3176079c1e2823f083219dc663807d03ee28dc6a38d3b1a625c5cc3f8c1d312e34aa22ec0393001106603e80b318cd08fe0fb86770d3a331c03e823f190231ec18d830f0162303412298bb044e2b5463b423f83ee19dc34e8cc700fa1064c5d80b1047d10660fb86770d3a01f4c5d8cc700fa02c460b803126121eec3db8897257210640fd8dae883352d42b785f72f5e555cb8b8d932732355a11fc23f18a90f161878319146e107c22e81f70d461d740f38cc700fa33dc1e28d4708321eec97d80b1183910662fb830f0632107c34a831b05d60ba444b87fb2bba620ca5a87111a4a15bc1e3827b1a2e36f469592f3047a30743758418878b0c6c18c830f05da0c7417582e9080e5f041e287bb112e1fec06c82c30526085c058980304aa17d42358a0b0c3a186c55498830e2215bcb5c8cbf04f64d046c380190a3e64ec9979034878b5734c84808f024a32dc1e2827b315a356a554c0b1182d2a962a69752946f02cc03e4879a77e357cbfa464f8e9a2e9a22ec1e718c108fe6dc97171b9d079e056807c83bb2f9c6a5409398022ff203eccc706360c640fb82b30d2a0c3c18e81dd0126173443c8a3700fa08fc0f38dd4847f01f40fb81dd01261174971887906360c641599205316636da03ec1f700fa0774049845d25c621e451b831b06320acc67880b70c2217343538695154a5ebc32785a31b262adc2d8823e954b223c44c885331c61ef4c838001011a31da51bc29b19e121e60ee845d25c6024c2e6807d06360c640fb82b3194e3264c598ca532f661fc64b8879009626feb9b94b488bb0c6c18c81f7056611744df98b3194926fe22e81dd01260c6c18c81f705660c3c18e89bf044e01346aa98b31ba9) (ReplayFast.packedGroup 6 0x40451d437794922a345ae8c7913a10c361bb837914910bde5748ab315ee25644aa413185ba0fac3c683b105b24a8416981b3035631dcb05875d0ebe106c196878b02620bdc9388b8716c60c344ce894b0efa2692186c4d317090bde31a82f7061a29745368a6b10f6073c44088012bc90c3610086d70c6a0c345cb8b6913462d0c43d82e101a60f6a186c30d16ce134c4c6430d84021b5c31a82e1061a034c2698b8f167e21ec1edc3e1101d0c3610086d70c6a267c4c588db10f60f8496288870a6e205406b899a85ef25bc55d84d3157d04c616e83eb0f1a0ec416c92a105a606cc0d58c772c161d7432686350ebe4cb4292841b065a060c3c586dd0e9601f41fd83db0b9e1ae4317813126524b14a4c920682631d7c63b960b0eba18c499c81830c6a0f6c325932d04ba18bc31882010c9a18d4292802b258a0a1409885370ba20bdc341830c8d730b743c683eb25420b4cb05875d035631dc35c477d8ee60e4481e430d861a264a35cc0b926210c361ee82e30dae034c18687d902ce040450a84c9142d1a0e1ee82e30dae1ae40698815061a203444387d9103616cc0b3868302020d641bc8a3f1496131c51a46b987ba0b8c36b86b901ae2054186880d110e1f6440d85b302ce1a0c080835906f2255a35cc9c113862544365927513750bde10086d710f6221cb3980d301ae264443d88811002073c35c82f68b9f0f7417186d710da1df42e789f9154e25f410180d323de5bf22e7c5cf16ae251a436c9ed12da2ad44568a9e8efb097c4ac903d203e0b0c3fc895d10da27e4575877d02021424637495d92aa27cc4bb8aa3115b080c456495986ee0de44fd927113e9255612f903d203e1dcc16187f52566188481c86310c5e2bca1edc3db14ae294c269895887b725544ae896714b62a244f383db24e20ddc547896b2de9259e359896713c62a0452c837724e20f6c54382f512d75be43ff496792ce279493889e913b249a24b3c377207a1dcc269896524e225aa4aeca6314be29844eb927132c629924aac87b110220044aa895d14c6134c52f49558d72073c17983772bed07fe3ae864d0ebe4cb4292960b134207fc545896709a62a0a0ffc1ff15d225ec57b41ff932a07fc5fd89cd16b231e452141ff87ba0b8c4aa8b5b148e273c0ff837702025bf40698d0923dd25562ea8b3512aa2d5e1bb81010cca425a59acb3509a628ea59ac8ad03fe134c5ab4995966a2dec50c899518f307fc45649a193422e6c2698b9098ef1c2492f81eb0eba182c97e84f7005211b21d8c3430762106a637c6b7072204ea630c6df04220caa62cd2a91add315609b8ebe98a700dc136808c985b54149b24c298ab26072605d3ef053611e4a8047bf8f7e50f2600c3ff02665b72596c1612aa52c4e5898b2c97fb124443346fb840e1bea55bcab708792fe601c966697ef0a2ca41452189de1bfc2904bf186c659e25f3d70b0932126c9798061008213bc5bf93fd2a9e1aaa5ead2212e36111a5e3d1e50bee20440079202977b5a4c5e34bb98af222fa5dbc5b130920b7a5dac293175709ec9814b9989322e0e9d28d8a96ff1b8436f845296f31cf439a867e96e71c44aee458385061814905858330112dbe9e593a096d709044b84b2f89da13bc9e0844109362cba5afc26323b92cbe23593a50b6e15b4011845696572fdc5fc8775176118269d284990c1251c2283c507027518a6314846c96272cac589876716212cae3b7876b16552cb65978b150eea2cb22c1c4ed0b052d4e395828b13f91cae395873926512d4626e871729492d3e0e182a92e192d2e10f803315a92c96302845b16492d2637f9300968f0c7c1888244968b14e4b2a4b3b8bce474240ec3dd2556059c3ec881c96730fa40c0422983fe0aec1144b37827a4892599c3ab2eb12cc627596ea9653122cb8a4af58bee555a550c26b15412896132821f2d650d6e37b835a8cdb058cb0f84e923c10be61038af5048908262cc842d008e4b7417c961925e6120410482448c1f011c9ed924a8b27481487e436784d60d9c80243638c1e0d8c9b8436784be5714302866d04ce098c1b38a25249a164cae9859f0b3a162c14990ef06ae437c697845b06c63f74b3c9329153243b423693a5090e120c8758b291efe514487992231662391c01897ad181643a2598c05b25e92ca6097948d02c61f043e693e0953313cc2364a25a182430c32f8a251ef2164480b8605056a433c54c9223240a431422b969700d6096c1af82b295333de48678591202e10b468d95c50c0a5c340ed80230ad60d8ca87846d09061164526d205218928962c8901701623904018865f219e5eb486298bb0ad6488cb86436784be5714302866d04ce2a64ae9859d144a116c1b38d272cf24ca427c846c944b3fe42b794ab2ba6162c2ce83632b8a343465993a52652482a336c66d15311cce27185552cc119b612f826716523fe43028089056a49340df95d32cf634340a78b3103e607e401f866d0e660e8cace924f2012288e5268a2514521db45114a4d966629343b88a3c96671dbc3bc8a408cdb081c1e7834b32ee19b41224b3184be099c7fc967b2ba61814acd4b298c0a60247fc4b278c0a574c92194a10b260fb41768632964b1814ae981bf0b3e011cba14b0f88ee0a6c3a6864695ff00d457f4b01809a533257fd3f328792bee24c993e95eb)) (q (ReplayFast.packedGroup 6 0x13045e59629297a115c8ed8c6115b608a45aa417f8d822f0c35e8be30a0a2f4a089c6c1178626e42678bd28203646ca00407f97c22e9c19d811316ea01fc45c87ef02020d1c0d18b1902fe0daca948bd903962f8c1c58373145e2e2417f96a715b6071c2ea82290369072e1a3836b2a522f6419d8bd703c647e45178adb038e0dc42ea837682ff068c58c811316ea04045f08bd303960efc960817e8397068c58c8be102262dd403f88b511362e9c5e9877917c61e5c357903d074a0ef45c48a2f0a125bfa0d1c10117c2044c5ba807f117620bc45a889b1166205c5d38bd30ef20cec0d181cb17c61e5c81e81e1145e0e9c5c483d324a907860ca8509060e1a0415e861715b60c145ec41cb83460d1c1748bd7145e065451b840b060e29fc1ea83d3057a2d545c48adb0df60ea40d38d2683470e241c38be317ae28ba080d2df17a501fe5e98333174e2f4c3bc84cd17861b3c495834728c64b041b5807f15b61ac40f68bd9163207840f782bd098e2b245e581a7035a11f492281012672128203fc4c700fe2f2a089cbe117a6044c0bfc4cd1785044e5f08bd3174e1de408984c717961b8426989b9070611f492281a302fe2b6c03fc07f131105fe5f095210b9a1acc178833b125605fc2e98bd917ba1b2c2b1807d2cbe1aac5aa84f5067e20b440182f3038e637423641a397c22e9c5e984d313721de408984c71796037ca9083830d660cec0e588010f4620ac46381a3030606542ab8a2f07c24b245f1879715b65bfc81e82bd17120eac58c41cb856a173449582f3038e088456d83512da622da0d1cba709a626e41c18779067656542058a7f07aa0f4c5aa8b89034e0e041a88adb04920af458c411397c22e9c5e984d313720e0c3598779067622d445d8801105e0bcc0898a2f032a28dc2058a7f07aa0f4c5aa8b8901b6069c9648adb03960dfa089c8bb105e2f8426989b907061de419d8113067e475c1838409104e2d5453f818307a22e2406d841082272f8419d86b3070622d440082f3117620bc26989b90ef224ac15a81a30306063c53f82ef01b62b6c15d81cb16aa2c641f980a702f2044c9c741a3ab2a102c53f83d107aa0f4c0d180db16aa2e24208c111014e05e21c1c383070a28bc5f183e1899a2f0c26385190d8e0f820f6c4cd0d622f0c5ec81ed28c50bb608883ef05d9078e1df81e28667134c4dc40d181a2036c199880a87c3128423e8bca8703134c26389b92e022f2a19fc3d5081105fe5ba81cf17c2175419f83e102fd0cfe0e785d5067e0db41c08b89163209245aa82290fe222ec35883e18ef22f4a1bfc24916310dde1148b89036b09245aa41018d8e28bc1fd818314fe06d41eb8377179614a406b84c717c216942d68765060e20b441488030faa059c0808b89075a0ea458c8b7505c2473c5ec85ef0bc22b6c2088bdc86ef1b1c922847d260e1282199c3e114fd0c36334866521ea15d488c413187d61e3409887070eba215429b82dd05ee1994169d231179107fe82d8ec51c464094b8b904c83cb64e4ac9406580ca02a2098c13106d60e7c1db83b903ca0b4c01281ff258a0fac3c6875d0e0a04c41b5839f076e0ee40f282d3004a07fc23642d986665bd20ffc11f05ba0fac3c682f70a3e4c3c3b0875d0d1e1bc425281ff11e623a449c81010a163fa20ffc5250a3e047c0c181ff05b249d426788d885b323c446f813b820204ea0ffc8d7099e2392012c13105020fac16e878d083e0d2c16982f703fe2154cba87610e0a19449629355004a007c04080c483ff0b741f5878d05ee0b4c20f8315069e07fc29b8bc883ff07fc234965c83ff1504236843103fd0b4e09883b7073e1e341f582dd0356107c18a82d90c960b4caa48b39005214ec23642d385b219440d583eb05ba1e3420f831505ee04c41dc83b7073e0b4c3af853b0a7a3364962851f061a239c46b84c911d10c36056997085a71944383875905a50b660d583eb05ba1e3420f834f05ee04c41dc83b70ec21d74186853b0a7a1a3c25286d883cb0b640f242d382fa048401392fe83cb0fac16e878d03ca06ac20f834f05ee04c41cf89a305a61d7c29e8b9309922e32169c13107d60b743c681e50356107c1a7839f122a0c320f2c13107720e7c1b582dd07d61e341d882d906ee07945b4891514da2e7417083332dea1ffc169830d8e0e64e2169d60b0eba2d0c3268b9b0dae0c320f2c37705ba0fac3c68131073e0ec41bf85cf0d5a1a3c36086bf2c161d7431a868303ca2d9c2678b6483cb04c41cf836b05a61a8435c87ff10fe07941018b3f099e2cf235cc33305e91a863c685cd24610b4e19982e10dae2d0417a820305a51a0e3608a69099e299a2e7c78d07b70d3c375437f869e1e341f586eb0d1e1b043ae864d1722133c5c543778f1a04c41cf82dd07d60bdc4cc42d987d61e3416e82f705b10c361018bee85ef06cc8fa42d982620e7c5c284d313310b4e5f787fe8277034c40e413185ba0fac3c6841b02621c1c38286a125420b4c0d58c77062a04ec3b0854103ff11b421784ba82771c1c987413185ba0fac3c683b105b24a8416981b3035631dc20d832d03061e2c1fd875f2c161d74292932d0c9a04c44d081ff0ade18bc938933905ee0ddc5f98b7b148e2a2c6018509061a1adc080813a86ef0ddc1ed837f06f228621edd03d20721c5c3b990951506) (q (ReplayFast.packedGroup 6 0x168a00fc02b003e031c0fc44978d8e128a1c0c01f07010b56c7b98f4859b0b54234802b059a095a211c0af08d200ac12b825b32ee19441d1834f07490f468968ec0874b0e941e8893b0ece24e21e8c76d0ee6250a1d2c93f12821da449b4383873a096a09dc8f311d2244c09d88e0870306c404b42ef877e5f9215cc3f724a10a261449145080e437a144c4010806434a11ac6dd0dfa4ca209fc433085a00ac00f95ad0d7e16a2063d28303e102be1c1823520e619bc11a80c7027e3d2c0578675205d02be05780c7027e37e401a8f49046a3d2c1d297ad0cbe3d3209fc0af046a0e9409f8467051240bc83782b907023a8488d93970f525f0c6c495cb23790ae615c82ef12010e06057948100fa08d41d282b908620f444fe83810e5608fc32f8dda87a3520401c856f087620f43d8936918b62fc47304289885e08d41d284330cd619d42e191c9124a471a11ac42d209608d404d8288846b0a2415c80c7085a00ac00f8f2d07a215bc2ba857f1e9208d478143d1885a031c79680af1bf200d421d883d0f6210b40638f2d074a02bc6fc8035027e07ec7784289874a02bc063813f085a0f447968ef11bf200d4144856f2e3e10ea144c0c707a20e9481780af1bf210b479691fd1e06321464182b90056007c0fc828904d240f417e836326510f46817826b05130ae448040af885e02bc82b40f9869603e2057c289057204fc21683d121ea125c21180af1205125e09f842d07a243d41448467085e02c4be18f5110824f3cb999624815f0d9c81780af3229108e09f842d07a243d4144910b27ca1524419911308ce02c48ec8f5087a30a242348467085a02c449185510aae0f44060918b1fa246cc817803923b252e43d990b32c2256ccb3382ef024a0cc48de4411924e0f9e263892087c32374269892687a30a24058842d2096119cbe187c110823d9c23980592a6653f40c488aa87170a6cbe342b9818e3b3c15c846700520f441f0848b19860f841c5838287c3507c1c143d19fe6097c1c196110f6e20dcb8383e1024e0e0c1e8906108ce147415c84670786146a1e8c0c7027e13fc0a7838b11c90eee94698c887674a34974430d80624afa15cc2b905ae40ba15cd03d018e04fc15a841d061a0ae4778430d827e0ad420e903d085a0c3415c90f4861b04fc15a841d076640f412f80392c221ecc3db91e5257220dcaf6843b12320ffc18680b11c9e248c02984cf00e50c3609f842d1ea24a4c88e865f061a446a1d9d03d027e10bc88082d7205e107415cc3ff12310a2676780c7827e02dc06382b9123202ec056902f0cbe19bc14483e7085e23f4c4983d08573031c14280c7017640bc05680b7070610bc337865f12020f4415c82bd006a3d9c82b87bf23d10a2623484670056007c20e96ad05120ecc1d083bb2c9a07e41a5841f06460c641f58b470e1e165c99440c7817604fc234802b003e031c20e828104b60e8404b43e786964992063c91920e60f9c05d902f038e02dc1c18411207a5ab4c6596c5024a02b41f08e2d084610bc82b80532c0e3d9c67a8cf91fe64184042847331920564271848529961f0494e8197018e218c425857b0abe1442208c0bb205e0ffc1f043e7827e02ec20883e72079104605d902f20e602dc1c1813f085e10447278e871cc2483c92b88331c7e479405698c91c25104680e920907050f9e81783ff20110f8609f900887b700ccab743d19d0e384c74f92051d450ef61138ad4827f04fc49184c1099e248495d88dc874b10bc82b413f827e247a1c0cc5b1d422d4c730413f891610b421880b91d9e0e941c08125027e0524251868f209611a40158039087220f43de979501210eae4978931075310c421784d3098e237cb14892c874b10b424f438d8d8a168a1c5c49120c10e1e2488aaa870710b4825438188ce10b4218849f09461b1c28f437f844a1c8a1bbc31525450db6a8a84d486ab010427992f3325a110a1a3ca2706da0e1450f433f962640f41c68a03141227fa19dc4eb085a126c24c8c2c86671a4cc2e433186c20a0cadd43078aa221c2182c313060659da17fc4b931ca12ea0e7c04d17d5069e0e781a7026604dc76242f58a5214ac5e542f389ea59e2177d03d04ce40ba174cfa9306e3eea163c6e30ab62f3a11bd967024108a6b898cb1109107be1358d550536000490d41ed88e24f4a0f1c6fd0d7a1e0c3a041e1837e09ec11b41cf980e3ae20e5c985099e134c58e41b58d9661020d9c78524a1069e0d3982d18aa3c6a0d3cc071dc5017602e9768834720941cc417f89ee635a089d64f109903e61f382c7083d03463ca80d107b5035e34095ef05e5034636186bf16ea2f64170811306aa035c5d381a315b60cc40e7817f15ca17945ee86d7040206cccbb8b5501f203dc068806f0fda56ba0d1d6f302ff035c3ca8ba681af1b0c5ba86bd17c61ab4197838505ea044c0bf8ae501ae17c456d40d78ffe21fc0d18a7f022605fc57286bd17c61b0c5ba832f0d7e2f6434981cf0bca2f7436b965104021124351962901ae2f2a0d1c11306aa069cb7d417f8eca1af45f186c316ea0e1419786ad05ea2004415817f14fe56540c78bd282ff1ab435e8be30d862dd41c2832f05ea1e8c463880710ae20143f7876502260d5435f8bd90d822f0c34a86930db6036c0bf868129ee1c845c4868507de125c2ba857f17a6) (ReplayFast.packedGroup 6 0xc4415997a127064c8a08ac1150059201e0668122900b13ac8c098d086ff00d41bf440f844e103a401c35703b520061d78b328fdb15d43f647ff89ea11b23f8c60b08b51fbe16296908fdb124421b47d99e7e3d04a4b8df08fab13dcc3b47bf826e5aba3d1ce15319638723cad52b1d8d0ca6194832302f24bda3c7c4f10f1d1e46302828330111e3e0a283308f1713c435047898c161a023c3c41d1742100e37f902f0806407a3c1d52b1e7d09be137871f026e544a3bec27706c25a2a3bcd08324ae44aa3afd4450d411d6626e95472fa91cae70a92571c391c8e2a1974d0a7d1c86949829b313d1c3e00d954a8e1304dc61446ff87fe4e6a37dd7eb1fb90eae1d586188def54642a346f18dbe1b6c2f9405d806e3fd200fc01f00b9160e00f85828c53007c3144521803e1482361c01f18591ae600f8b8283cb007c0f246b5803e2d22072c01f01c903a600f80e88d67007c56440dd803e0372228c01f08a11ac600f8d068d5f007ca3b46a3803e539a350c01f26151a5600f92008d0b007c96a4683803e1bfa340c01f2b15194600f95048c97007c90545ff803e4b12253c01f094d077e00f81de88db007c236402d803e00b22f0c12f1fb9174e27684ef2cf236122e7c57904da0e822d4c577137d169624d85952c7511862749904802b0054230888d03ad168e1f9928f0565161ebae825a8abf50449f044e78aee0884273453b8442501229bc01f24fa1114221858d158e2e62295d83721d514a63d894b28a1713b424c95d68a1310041614505806a3fea281c031006a3b92089c4e30225140609c93ae89cf1884003838505851346302825c898f0b941738798894b500c979446982c611dc09794b6830f0d9cb084185830a063c0c5818712a5119e365936c886760e497192f32e16178c922993c886340942489020885f17dc605442d80b211cca6580052971108e00f95190bfe497a109c01f041a084c016441b803e4e4cc9c875e8823109c26e93c4881f088470c440d82fa01921f5ce9d0442397a1aac4eb06a90f6609383d887cf4bcc080970a87c3007c236933d2302547a1ecd44131910edecad902e87630ec409392ac87634af47ee421580be08521c8c7b32b110e261b0813d2eb609721c1c53b27250d6e3ce914e866f1154c6f845285ef0cec9ca42cdb12645941138225224d06c60d883b731190aee18a934c846b04a47f84141828262420d7c29b015f00e4a424029aa6a48cc6de401f9246007c15d82f7123200a4495877107b20b34057836b0f1e24a40d78389070a2344480890b105e103411a88fd066e103a014c07d00510aee03e801f05760d6c014c789076200a21adc2f712450aee48c892312560aec17bc92707c2248c21784cd123e51741f342bb8ee202bc3c78929059a0dac1c4838506e624044858911081a23f415d8249120d0b363b880af0f1e24a40d788d1105e233444d86f30d6a247c16695990306063c0cb88ef0a062372166c337067223f446e85f12db506bea0981af0a4a149c4778383124108d60cb969f11b9007e00f82cd07220fac3c382f700fa0d6c11a4391803e248c4958793015e1db43c88926803f24a400f878d1252007c49183910f2a1042209c3c324ed0f4e134900486b71b1c35e835a87631af411a43ab8a02212a1d4ce9b1cea1c7c74543a58af215fc8b543a18072538a1acc3d327d60d621c9c315064a09121adc3ab06b61344267893686b723841ad88e28723119c218842f096e12ec0738542870710c421780e7097d0e061f695d286b31bdc1e9837306b10df6235957c86b713341d443318c0a0cc21a1c43115310d0613e8b2685a3627416842e387120df216cc46f2e8d074601c843a835f1da44fb41ab85162c920d4c58728d104fe2418b4482770facbc8401f8e22007a098c0311195031e095935e805711d42734025884e550a00fc02905ba009405780c7074a00a400f846900561074211951904b5009601480af018e0e9400f802481a30484cb840c78052007c25280d1069e0b749574029827e246200fc13f123200a42528467086210bc00f832106320fac1f483e5098e104c49d891711ee150c36184bf121e24cc1bc9928803f0b34014834f0836007c25281311255007e01482cd0702031c4fe84a508d2119c015825b035e0e84219801f0a3e23b449d8905121e24f428481d1320100a601482dd015e06a43b9813f123500a605781a90ee604fc48d80af03521dcc0c1846700520d0c09283a507d604c40d582f7120623cc08e88e107260b6448982e30dee0f741ad813b103614941a087612b2e194449a820312110d0e0d888e885b310cc0f541af87ca0d0c1ce841a8353129409f8469005624744a083eb03520d0c0d783b10706106a0d7c13f05ba24720d4c13f123a0b74486813f123a06a41c881ae8353243421681a905b2238a0d7c1b111d506a649b813f123a12944a083eb08ce00a41a681a9035e106c47a811d11d6147c284843324e62452219c469005610ca216c13f123a12944a083eb08d200ac3ff8817085a238c1a681a9035e106c47a88eb06b62454219c709073e582c12b442d827e247449b8467085a06c428f84cf0865131e234846706460f9465d44a5925202bc3b48922827f24a405787771245031e06392830bd604fa063c62f018d10ce24f8930818f10cc21686bf0bd6)))) (q (q (ReplayFast.packedGroup 6 0x2552165c0470b3e490c165938894cf006c222450184e61402532d7a508ad298e27b864a847308e43554a618e1a11b20e1d8a70506181443d836104b6009c0e181c505661b34191831107e65f3439c925b0c65297ea7992b52a4d2976c6c829b11321ff49be4a5b844215dc92e405580aa3f02231d2d708c61402289c71f0f761ee444b92110a264e4252cd7d12a69295e13888ae94a7099c1359038949f11f428d4a4b84d64a7a02ad19d2cce1ecc8f287bb11461fec6d280552339292613589ed0119291e8f39526948748ccbcb4a37a62e40e41358f18927324e4a4649ed8f7627b43d9462988020862179c2f30c5128d690c96c08a1f15542874a2fa52a2f22513c5772815287e38b87191f6104f60a484f106c204f422d860d2a3d286e351918487030e04b6c4a1984f6406a02acda700a9243e0979617000a243a50ad7e12515015602a919e86e71154b4b837294272ac44194a11a81e111a504c0eb140300fc4eb43a18aea0e824ffd6b1057e0034a0687f493fb5c2c979859b133e12822e1d6930b86646c22349fb806e5bc2265c4cb0a6122b6456904093f300d4a5f441782ae105a4fbd15f2b4a458a4f6c7fb1146479402a49e99dca41ec86f49e7ac7a1eccaf349e5ac3e42224eccdff02b637f24ebc23b31f100a62fb802893a311bcc3349cf863a0c6c0368684939b1244a8449c3892250b495247d182565e0c3e8882293771f04004884a8467109411993ee937326e435b44e784d2139a34dc68d0d3526e6667852d2a4d269618982b2934708842bb9920934315dca5a4493b126124a4cfc47d3071140609c967d0a0126763499922933703c43da4999ab0652524cac5f7310d264e26e88e2932300c4b31498da74a4cec236498badaa5d4a4c4c1592afd26161268249311611b2030c061248a033c0ef993c92fb09ac110958492f716e4c86940692db126499d43e38b4e119a100d33b28e1015613585f7053611e455081ef2406333c94995272d96190c100965100aa0f8c407496b84d65f12119c7c904651d1e3a3923f0b42111a383c0372cc1158695b926b2c590ff601c9662843b653c3ad870708d90866133896a82cb0a6c23a874d002e4b8413196c12e5e02bc3dd87b3043a08643fd88a323ca0b0458786452a4e0ff436b85610b6a0594407496ba71a58424a5c71b1295076e43e96ed03b5259e6299213101524e6b6a95c88397072c49c413d827a60ca4aec3813295240634589008b2f13d42cb43ebb1260faa1f0c4eb07c111c62388bb6876302241d84487824e6222175c2eb090d22a691088a8872f11ac1cb44678dc2119a2c3c46b0b0d13ce27994d4819713cc06541c18b16070219fc3cf067d2566023961a8d6f02145e3462580fa189206bc6b701ad255e1338c00900320049c14583b14e160a119c08504652556c5e994892a3432cb9040cb8196535a4a5c1392cc1251e18b8327048924be03f892f0edd250e3b68ba28edf2f3c5d0876f00fd2506a96848891733c2445c9152890f1c3424386aa927f01fc49e95b92d3924f65e98bd10ece2f3a49dd6e70a3524e6b1a8986926f24dc7dc90ed02b2427249bc8f11efe056c7b842f389e60bca454c8a9245607ca49ac3a32ba524ce01a80391bbd24c645492a703e524be3b6969c872f1c341cb492d803657a21b9c0cf00590d1e1a38a1114360dcc509492b95f22ffc57543f787ee106a494d95132d2293c52548fd965656e45fa876b17590e168af8f0f2f8a453a1bcc37916ee2e521bcc8fd070a0de45be48fd96ce0dcc5b64375a2be3c3c8a788fd1f510dbea29811c85c70dbc58582e316e20dd45c0436f87f60dbc5854927826e385a490c92115892496c4990da92474f8c9e593f692432bb43b58aee923f00349fb491d8f6e4ae4a1e491bac8e023a48cd0812c3e3e3248bd6ab2ae5245642889148f9704bc27187ca922b12a429849138442359a481c7b924221f843d98851026a058423b8903160524463ee87db0f9a4794913490f801652da304c49b0c1124360b0933492170ffc6a4490982c25b3a483c22116592416a709752920753845524901a016099c80648fda122459409796472b69200e149880291c33d4c345c26d04c6407a249c8e11be51236249848d0d1523de2bc83a091eb138c097944691e7154c69148f182c249e2475c05911d523be07484bc91db63bcb604331827a0cc2475d7cb289123a601b94b88abf058c2af48e7a73e4fda472c4072661238e09a945491c323741108de491bf089489448ddb12665ba081c30f0636091408148db9c3a04e471148d984e609ac80f48d7825e3852468ce1b04ce3872465c133206d231e2758cdf274922eebf5901e8427084c2e548b98272407a45bc133207522d609a905e9167182c22d8fee915b04e4818489b81c61b62446c4ed2cf1221e14598088fff138cbc946038f2218cc1f687370566652c1898ce8837b09fc92195d3037a529a300c6030ffd070630081c09103124c24688a090ff120c25b487b8c0a0a0cb2d4871a40a3af2436c79120690ac61fb82b090af13bc2364855a07238f474a84f70ef92136aec81570a8920be1f4974c904f5f5c80f435986e60d6240ece19292e406240dd41d1401205e24d85850c112056c308122901704e498f459789e64f049794305837e09f401e823b03ea4c6c2cb8303060a) (q (ReplayFast.packedGroup 6 0x269c0c7917c8d33379478180f111790ae628280c11d4a1a6433786991d7a263414d847930724b8c15c867716fe16bc2db899915f63d2c5a68f41068a53fc5874b4d88f231f414d86810962547c2fa86432a06229476d87fd028a5b1c81c4afb8bee0994321889d114a4acc3fe8dbd01b23cb24ccc29b08f23c042fb864316ca22943fe87c926fa549cc138ef4931b3af414d8699030618d44c6899909d619dc57d8b671e961b36203855b17421b345a64b67853609945b38f211e6a531ca794afb9df22d1c780499995f626647998b491e8126661328b671e5e3c842bf899896cf09942fb829b23d22f943e08407256636f433b8f2c95f73be45a48efc931b3af434c970b25e6165424c856f0b0a19dc57d8b6718fe31f44c64b678cee0a6c132899916ce3cbcaa88f4496cf13ac8c0807d0d852beeb85829b18da3be46358f0100b217dcb4c833b30a52666a8583448d33060c31a86991d523a9c759822116d23ad44cc85e325c63aac2d78b6693333acc1108ead15f63aac2bc89990d463ac257dcc5f18ba5c2c979859b15f52da6759863516d23ab42f197651d552da613285770442317c62e987f13323aac7588b1d86765c2a357c22104ca1abc0008d548d331a6458e8b688f3760e497196970f352da67648ebd1d76088476192e30b5e3b045b3c03b17712d967808ed10bee540a58ec699030618d42f18ec28d5f088414d826516391a6634c8b648d4f54ac90286a31e191a66b8592f30932126c34c85891d9248146638c710d5d1a66b858041094a3b243538699240a54ac19d8f0c96cb2d8c7649205284e3bca5b1cf07240a3c9a5aecf3f27a23d025adc04d27de03c4019821f28d52d669f780f1322d01e603c87c296af4ee4ac096a28a0b06947ff80b90a0922465a58e228a0b3b140d2c505034a224475c4b55a72a1ad499c48919ea202dc33d86770cde3fdc5aa96c5200a0a6c44893ef0f824acc8048ff907a65fe2448ce4f1c8a0f4c20088912ff12d567fa8e17144a40125a9d39526721b1c5a1d24904650e2e94a80e7260d0ae697985df25c5069605c81a50a0908ce15c8540834b02fc75280c31bbe069433b866f16850696275864b01863af45a58ecb1d760e2c2cc874b1d824c1c0d2823296935f2c9494b478bee0a6c02c962725252d1614d85f72fcd2d0e7638ecf0e9a0e2e0268ebd07163b2a59fcebd16963aea545c4bb179101fe5cf807f0ee21dba282c5051ffe141405c8ec48f2f40949028f5c8a0b2cfc8018b4315163ae431a80bb0e4e3d447fb8e17044e141456a4727a45e011419b84430d961b84b4b849901d212e4340862331ba159403e867f2d8a4f6ca8f87530e4e050c98392a918b21bb43cb4b43a0063ae47a880bb16833ff49028ff6951702dc75c4881a67a2a2a3cdc79b08a1178e97192f30bc6158c440993c967f02e459f4233806a4fbc3e088350466136ca8e4b3f818602fc7648ea516823af47608b3f1bbd24e62a7893896832cf431a83370dc201f46ef8ebd044e2d2c56a8ebb005e49f49cc858d08864e9424c933b2c5d2cfe49983bc967b3b24438cea510e23b0a59ac57502922cd258ecd55057e003458e87f4966b10942fb8b35242d2cde9ca933909161c44b298436966b20ec419889710225f7c26d9570956f08842bc8ab6966748bc19b804508860f8ec8d83e285730ae429f488b8af20884445843c965f0a6c9e88eca885f3c04753842f1bc92cb6b8592f32e062ef24aed81922c507c61d3895d03e11b36cbb83130d992caec1b90be964f098c83c9088964b0264b344b1d8fca268a101c20310192c6681b92571fd90c16afa8f04807b00f413e96c30609207e40f967096270564bd8490f82b2243a585d5a50de92206020969711025c0418985c525c5220658597ec86e70dcca6947a191021e82585c84f06261aca57cc27120252bde328846695e71b2c3614aed82ee0ab49664ae9afae235a4dcd1e513712b2673a85771ca50dcec5d8373244661ea48fd40731e225ea0ebc91f03ad0af612f82bd2e7604949d54ac793da4c2255fc4f708d91cde13f86050f2218cc39b8ce8957703c480349a5934a51fa523d6c50c161a840df827d19ae161a10cc3ff0431227eb168159148d1be60938e148dab16bc44f458385061e442c18b4f109d01ae302802300d6096ca53970c8c8b574c921864b07da51622fdd3e70331160610380648abb191c2fd884b0c8a190c37c855d0b01191e36a86d70c8d2ad63e4956095371c6454d4ab39eda3414adf4aa7afc21882552d27d0c1606fc35084ef09da4e949ed93de847306fc1b1827b04724e2a54fc499040124668f2891884032dfc597820092f74b3ca0380190dc2110cc68897a953305249ca4a8f84e6394a546c159298653ea545d3892e8a2b021b6d71309560db2544c3252ea92a1e0788eb895074b0cc8884b89503460419d44f3867619442218441003613cc9e04a6d84e209cc89740e1a5da41e415180e1030129ae0788ff68d3f1a4434f484da03e1f3e141833085f3011c921859f04fe06fc17c81f488cb109c27180830bee11943e78025113a21042d8955d2916190400584a90e9621323e6cd890f9a5d84ab94a618e9a227a4ecc4ff19f9249e4938e1c8e1723c44ec433186c218141988b3704b604fc01193d486f71c2c530434786f618ac1a34a698526) (ReplayFast.packedGroup 6 0x38720c4c499091615bc23c818906ba09841ca80f31fdd0e561ff829b08f20564b67435d9fc2056406fc0df1c350626805815d025233fc8448d010e424e9499d962f210905760788e1881e70ffc14d84790bee09a439082c12d9e1fd43f987f702c205640af815d256620848f2885310ba188404f8ccf2f76190c38c87150ea2015c46688cf1032220c42c835d0b6a1a1c34484af2dca03cc26b84d5066a06241ca407987b601e226cc5f704d248d21edc3db01765b1405b86451eaa5b140c1828f09b23d8c1348f5689b309f407b898287b70b4405b80bb07b61364a1985c90546389a2e4ce6b212200d4078815922f91366b628e7d229e45cc07881292866427a094c3ff02b204a426c43db816e0b44a1996c50c8a0f6a2d1c18302b2386c01a8a6b22f90f6eb6280bb08f2060c2d185c91c363f8401a8a6b07b5172614d82a31c3a172471445a3a04211e414d8b591c6a38742d18e288b9309a49be91f72f5d13669bf952685a3060c31a80b709b202ec39385c9053618649f787c70ff61a64b628db322f20b449be91a88d335b1467382d120d61c8481b4619ad8a314473a8e8305a21c8474d45c9817640a226cc0b7030618d426c82b50e4e0a6c23c96c5240a2d6461d82d128663a1471b8e710b4709a40ac98ea89b3060c31a80bb0e4e02eca1990232d4621247f087c9319101e605d80791ec202dc1208f531eaa08840c180f712e20a3e0788dfa80f302ec26c80b700f2405c2e48e6b229e01344fc96e922ca1ea43518835241e45aa03cc4d9048211e431a86190d321a7414d822100f21a9cb0e814b051e006c00e907903065c342d189f115a2062452846a78d4e13c432546a79c3a0ffc130982f2d9d1a7634e8e1b13f21a8c813469d9cc603c4019981b0d46453234cc6190d32394489089f90d46449a30cc2410842186434e86af044201e473f857915a51a7630c842104821a741bf8e1a8d3b398c8a882250aee2b4a30cc6190d33386403cc0f1312601e49f74619a252394434c912089b3060c31a8045016e1c9c4e784d9202e1a742e4cb5b1c4d136626c85c9240a2d2c71045c989b257ac81185c90286186234ece6b22ae03c4019953f25e2655c8b24619b0d654ac61582f71cd1172623c986b2d4638cc55a884889b3402c902901087770eecb5144b580765a521edc1592add0a8e02682a280f701ec762438b88ae643c15cc019088506d62b7844481bf03c41ed407b8a0a0ae475280df0cde01ec06f838b0d4618d425a80f109b206d416b8b3c89b303c44fc8f0d32323cfa25acdf31bce37c41a287c710ee0fc421bc6731bf10fc62a88436871719d406fc0df1d490b762ad84d881bf01ec0c180df01890b6e7838f291e4a2d1479641b59e0e646479340fd82ae4c1a06fc07b036a037c2cc80fd1bbd037e0da80df00f618d416b82db01fb013407e91e52e4a3b1a16bd399008e0cdc221858d08fa12e4116c3250b8a578a0dac67b00f6037c16b82db009a13ac23c863501fa47949a8809f02ae319414993070a8212d425884eb230209d499186c32a320fc4397822d29b624ec0da93c285b701ec6ef42d78c6a16649cc8047066e110c03e858d15ed0a8e9de93ee81bf037c2cc807b05461e546f682d71e5d0a8e06f807b0b32582407e97d91d8503f63d38ddf2dd23b0206fc07b0306031403d80fd04ea0a8c06f42d793f23c8206fc27500f603f406f82d708d619f416d88a905ba0b1c0178df906933cd49f88f4485af18d49e682930b920b3c2a88bcd0b623b0a167cb5d1e5d0a8e0df81832732011c47780f703eb2f241a485ef158103f60c1863505ae19f4167865126464934a8c837d260e039c1f7817909764a54aaf833332c9037e3c18f3081bb037407e40cb89d64604023927d04ea06fc361833b05ee032cb0c94db01be0a8c150822d00da2b0401683492962226a06fc65130a20ebc33e93b080f73a9403d838b25c600fc4eb983903ea35fc06f85af0cee060c275829b08f21a042fa8643114a1f24a938157260e5d9c0f2438b80f603041c581f4878313ac0df865108da0df407484bb252a1a4ca6d93950e820f041e18ac087170e2c7618b491d8d0e2e14d81830c6a13ac23686770bea0e2c3668f3487170164b1391e883eb030475e410f83061e1a03dcea5007e18d403d983925c615ac2288b7f25c6060c31a81f480f701ec060838b021d10de20386e30e9a1e02087c673021e3c247988f2f1e6a0d142a884070dc61d343e388770f01043e21b9205021d10de3538f0e87171a8c03dc03f030618d403d983925c62dfc2b5845103eb13ac34e846d0ad20c4c18f820b306a5782087cb491e7d01ee060807b1d861e0c76192052a563c3203dc6350cfe01f401f84eb0716186421b8f091e663c842ba81bf267a11b43a9825f146e07d45bc97b900f6536c99c8ed72d4248e40878a7c8ea717dc9db92150002638c44746199e1e3d1c5a38f3083eb06fc560974503e910de9028b632d463c442ba88410bee4acc41a8619086e1c4483b438b89d646049cc970b09324f6c3a9838b0a7d0b7613a88808573141415c82dc95f7060c06242dd83060b74062498d8b22110216ec2dd131a3a9a4ccc0f7136526366ee80f10306263433d8eb2931b377411280f705b625c234cd813242d0b7616e867d030603dc34c818301ee377c07880331366))) (q (ReplayFast.packedGroup 6 0x489445c48458a9211e425586392d465c4c735463989ba211443985310e9a1256339902e876711e480b8e512246125431c96a30c760eca353ce6922aa449cc3591648a1f57ac28784dd0d4e21e48ac8af522ad21e623c8085254a104442485f70f6245ac5568e6c8d4f405c894967f2245143e3539164875701ec1d5850f017e3af4337829b0cee24845a58df51bf217dc1328878924337c45128f408a1f0eac03d80bf0482143c5a5824132de3c342a48ad08a1f37c46f38df309ba152414d82210a1e24846fa46d589521b52490cdf10c6a2a8c33996ed1bf2210e3a68aee8a1f088423c808504ca15dca9b801580120052217cf0f1e12577ca4843ab80f63bcc77e8549017e37949f787c310865c4c77c83ab0cde3bcc21785af07150eae120989315a1042e061805d017e042c33b866f0756143c490803714fa2d2c81798c7205529f601b8479149a0a6cb6087bb0f66228c8f292032526012c45484570b5e190c52fc5f71c51293601b8e6d318e40ba490c66f017e11e40da803112420a6c9f782430f823c7c1358d892fae630484449218cde19dc894902f11f71554361c7170d5d06d6728869d1cba00bc0da8aa08a1f0eac3378677017e3aec2878b4b0cee19bc1d5902f1e2a1554357cbd10d064a0439f86c70881143e23c8de71bea37e42fb826527f2223c8f288530d6e549c66784db2ac50eae33780bf00f6242401b8a5f13ad042e05f80c300ba090452683ab0d5e1b0c0858b4b20520894490410b817e18d4287991d2d82313462887b330ee47948f184db09ee54e4901929311ae38ec025800b1d06042c22083572d2e115c268991b2b51143e01b80bf00fa30acc3b84db09ee54e471988d731821ee490884410ce6122c287902e8d8702fc70c80310d86402a357c6af11f62d2c05f86a7205123ee05f88fb323a5b0474d8c4f189627b247dc0bf1cd62bd473646af817e1a9c80b43ab817e09041d586af11f62d2c05f8241075665bc490c67315a2155481748fb817e379c6f9829b044219cc6fc85550dc62bac55196ef246218045b089208d5f09047798de5312619cc56885551e050eae75d86af169602fc75d86af009a090423c808532de3c3c78885f70aee2b4447d920d0f524acc1d546af817e379c6fa86af1be5293602e807b146e293452fcb4b20492936733991d1d1528de8928e5913ff00c436149d79cce3a346208c3d1491242689c91251aba35645638e58919f46448c74889acd2461a401c2431c4d168e809905b0b462bd4c35919c8b473a042d18e8c8c7311e4b5184ab30e5044e7968edd084a1244089455d8dc62224c324109884e11e404284e3025e6304a1087b323ca204431c92e8814747948f180a31006042224ac479010a109ca9896a2839b1b8c0e6448f891e12542ae48cdb26a4a4a454ce651d0a30e461b8a489137398c6178c33149239fa25ac9510d9a00dc25a88839a7a34e488a8a4921b512d64a886cd006e2204a4090dd04e212d2440cd2d1a5243c452490d290bb452457a90f086b72d2c42e835b22d521768a48af522a121668b2915711d6424240cd2051d091d0680b8e51240a395a344c0312add1726810879d110103f6b3387bb0f66228c07e405d8d1201742e484ff034a206442c885d1fee28943a0485d96962174440c66f2055217623c8271157a1eec3d9889723ca4d440ab8677205e620cbbb901f0e22052497693391fc2587c81348598062208633787149033386460c8c151c3600dc52484ae81fb479423c8ccf1372549c3a580fd1c491e1ec1b8ffa8f070334b5e475384e21ed202ec5c909fe069434480bf00ba3fdc65c8cb514921d0633790048e2b402c80c8cc1197a2922366d0bf15424332344c67b0b93172434486cd202e40a45a58e268d9b1a242e484ff034a11e435386cd00621b0c805986b044a408cb0686050d4658bc81384f102c63f82366ce19323a386a353c6a700621b0c8058af520551b0ec498ad48d4f38647148e1b0aee2a8234ece511cba30946108a488d1319d4344956909fe0694061869995ea4012344c0c31fe918665478e5c8b9303042e48619017e400c27f81a508f23fdc14d822129020d9c357955321e21a8c32584f1126d1a1e6cc8a492325186606085c9017e400c27f81a5006e11e431a92f30bc615bcb498619053608841b389fe8c335c2c6638d21163a5c0c86a949321b1172605f8ff48b53293485f45a380b209c42d444d7b06e43ba26ad6691ff5125e139809087b711f411941898a0a01ec03c80b701be062405d8143030603dc1ed8497006603c41ca813b81e218d481089f9204e45f499c8157260e04ec0c2449781760f6c70d9257028638741ff826109aa055c0b087491c4a03349ca84972671135614d84792d9d062603c80b703110d7607484b8831319ec1ed835d0312385470f815914be12be3378e2887b7386480582a3201d0d76078835d072b00cc026821f28d90d767f085a32041062673185a31c65037e0c49899028613c41ca867b293a12642458045088a15bcc8f85a508f21734b6483e101be0f6c1ae903887b703cc67690651c524ceca9f962f20a5037e06f8161204d0e5602281890cf6527424c96c302866264b6483e12016403414d825f08f20ffc4849014831319eca4e8045088a1614c8f85a50b9a0114b648189203e40e4806835d944a) (q (ReplayFast.packedGroup 6 0x385cc348ffc86eb4bcc33d837521fa233486e43758ade2a847fb41cd821606d40e68ff50cea400cc8e8ff6839b3fd434c9002836b042c75c4165821601740b281b5039a19bc23c8375006e0e4444083ab06620ec61c290dc875734cc69a91071492435a1c8c3750b9a0e441d8847907550ec6c1b90f087570cc47fd43918b9a14aa1bad0c31a32345486680391492026c85f41cd82163b7c0da8ee500f612440b281cd0cde3bba0e6c029039906d60b2866f00ba042c0b281b506ea19dc7ff9005006e631c804437586ea346468a90cd1c8200c4524867b217d0dd6979970b292e15bc2c2867b0d9a00dc7fb829b06ce2a840468d430f6619448f2846723d260e487e435ba20e2a8486b41b582ca042c02e807b0cde3b7c33b8ef10aaa06d46f18eef144a073633d8ee0836b19dc7788c6718d24bccb8594970b2e15bc2458eef0e2e619444a92110a2a143409284e315e63f743928361034d0596085805d02ca06d47fa81cd06b619d41ba839121de436cbc08e4a87236474721914921a50d6e25a84d710ba59a472341cd80ba042c0b281b51fea0d6c33a8375039a43bc86d838586ce5f120e6c037323a434c2bc843b107620cc3cf883f2d46435430292e331ca19cc2d783b1205e073447b4375a20a43aca4090d686b7135425a433189220e420dac165021601740da8ff50662031433a80370d324454c63867d22310cc68828e4913fe2bd486b8675220d06d6979856f036a0cc41ad8aa1323a34fc69d91152a7261da1add70b25e61b2c1ad89fd0de90d6e69090db00fa4354c6e834308da1ca426d967f21b90cc633a83e6836b4bcc2b79017018216a44fe86cc82cb042c02e807b1dbe3bb40b28ee5092200ec21c8833107e5a8c77381b506fe378a0daceed1dca00ec97185af0182222c77041659dbe0594770829b036a2d2c6f141b59dda4bcc2b781b50ce63bc43718b5713fa3b9a0daceed1dde1bd49e88ee682cb3bb40608de302ca19d47774165844a15dc2ae867d1de1042e02e80c3021606d4198835b06ea05941c288ed070a00e4410438588f219dc80782632d821eec3d9889711460e144dc866f208d0e1633788ce82cb0e1401b83ab169629f413196110f76225ca7988a30cee0ecc0b2866f25c646f42d78b0e82cb098c0d780370c6a01540b291a0876719bc8d743ab870a00dc6ca8d97149219bc8c34385a26235646ae8039149219bc89c4375866201ec1ba83850d4e1244bc08a4c870b01ec14d8677148a0e14248803b00520eac26e89c31d8660e4971866f095216bc5308f4a875719bc7a0438580f619dc522829b1e4a3cb426e874d070a1d3403d84dd08f23c84255853110ea228c667866f1e510dd614d84791dfa3bdc26e85492f02379433b985306ea0e16c1c86d525c50dd6caa8ef886b70174061810b036a0cc42e6847906b640941ba85c907090e4621280370bee09c42bf8a58870b44847288d511a9a1244b9493e286eb0cc41ad902506ea4084337902b006e22421bac677205e18d48909127007212443a689c3224660e4418849f17850d6e33b866f10890cc623c80850c6a0d6c05f83ab0e820dd4198826310f2200c5a5991d09ba1524248931d2c923a6c09c88d70f9e39d2198c63513fe395401c849111621a74af6813911ae097c1988e5286eb28dc21b8b4b29023a2a1adc635017e127481083910766402c1ad889b09ba1524426838506ea097c198868a909b124401c863522922aacae08e330272213244dd165229239a21c8c39122491276120807b1e1a65bc7878ef31e0e12442a4857915ce127456f41b58216030c02e81b5117202fc490889b12125e0447680390cde1a72484c03912122d2c53ec66f13ad2426337890891370a6c23c900f006e098c121866f1135248603d892109225e046f28a4d805219bc6fa49218d4e3bda45cc1b50216030c02e80bf11724084490900b09225f14455868b2fae5bda490d1250f3a19bc8b048b9967e379a448c2712ed5211603d8ef31e0e3c5478884910bee54d42bf9652836b042c0da80bf075621144018b4b2902389a401c263053611e4c8e82431cf910de4ff8e7a875701ec1d586a700762d2c24880291be637d455b86e3086d0eae77b849107551a9e5a58dea87573bdc80b81cf1bc906d608580c300ba02fc0da900b06b60e44218849f075512bebeb8e32875719cc8178555177d0d6e1ad8e6b1cda398c138845c8723452c8af91491ccd06d67878ef31e0e0dfc6f3410b8186017423c810b07561a9c1c8829b017e06d4131880311221374b6082430f661adc2574891817e2242401c263053611e4b608243188a311c4f6866f1d2906d633781b500621c5231cc8cd23490e46353805d0186042c1d580bf2016409c81283910cee19bc817874d149a200c81543918a9211e41c88e1b204612ac31c971287231374042839120460214c3485f720550e467328e6d2f120e42401c4790bee09c455e87bb2ab2228c2b78641088a16bcac746a78186042c1d584790d4e0a6c05f884504c66474401487984c60a6c23c991d04863a4a422c9ff1c311d0614d84790e82098cb60991d04861ecc5588e828e8327fc3a046a780ba030c0859025017e090481385492016386c814850f844a2b421d9c4792bd6143c35384dd0a920ecc01b88451cca455c11284692c1a53648458157024a) (ReplayFast.packedGroup 6 0x109404e80850bee02fc06180fd02d600e414e94e50f6620ccb3393e31c3505ae13c81830132042c05f80c301fa12442fb8425013a11e4042813109ba1524a72956d10661c5c3f693e31bf219dc6f941319be25e0478640fd84f2060c04c850500720a7c16d827901fa0a7c2e68099030614142fb81c7084a386c026958d204a33146648ccb1fc204c40b542dbacce1eec3d988a30e8105ae09e846481fb09e404c81830a0a00e423c816b053609ac457824301fa3a2a0b5ce1b0132060c282827908f202140b59025166a40a214fc0990306141404e829d88f2409c14d826b0486389213cc0b9030602640e69047030602640e680bf08f20a7413c8e1f20420a6c135824284f30a7413c81830132073405f809d1bd6013433b82da853b19ec13cc5f7030602640e680bf013a0a74061827908f202147928deb1e0e3c9c26e93ef13760ef214ec0bf030602640e68505018609e670f827920410596c6c871f2fdd02f614d85f7199e1874b6582c12b322324a09409d817202fc0c1809902ca02f40e3809d053a0a7c3088017091e0bbc19e83da85df060c04c80bd02ca071c04e829d053e184400b82ef091f00e4212829b08f202149f783bd0f821f1c41a88a30876123c9b042ef853e02740c18099056a059405f863507b60a2cb9c8c3f188618140df8651068652a4236967903e60bbc6c243db8c0a194455f8640853f027414e829f2f02060c04c80bd017e5f14529833d95d222c214fc183013202f414e809d053602fc23c829f27de090c3e0826b1b1220d4ad99361024a122c9ca905c853f00e415a89d709d60ad404c863508da17d414f825f14a6628c0a48a992dd60f841ed851e853f00e414d82b508f258440d787bb0f6622a445191e52406012c532429d853a19bc0c18099017a02740e680bf1c3e4fbc01887c11b12599c823429d8306026405e809d053607340b280bf08f20a7414f833d27de00c41de82430f82099c6c4917331825f5c84f433d856a026431a8e7d186a30c490286052ba606fc921827f0ca239e4b17834331ca52a4c7d83812cf2361446b88010ba219ccb77429f853a060c04c80bd013a073414f8031077a286a14fc29d030602640e680bf0d4639ea14ec183013202f404e81cd017e387c13cc031077a3674343409d893a1574248809d0306026405e816508f24d8441991e528c2027433a8167817e386a04ec099030602f424e809d04f217342ae8491007210940b281c7017e11e40429361106620f48f287bd0f62386c02688b12bda4ba426398c102720a4c5599291203d027604c8183017a02fc24e99150aba124401c84250a4a11e40429361106620f48f287bd0f6212bc02692e9098e027403992ef31820a7414f833d01de059c3eb8cc9101912be2128479010a39b473585f708ba204446c84e3095d157604c8183017a12740e680bf02ca157413c85cd038e1d1c23c9025199233142d447478132060c05e849d039a02fc0b2855d04f2386a24ec1830132073424e474188f226e20e1d67b03851b561328a5a8d9b011c3a346bb884e274235bc037318d1a9ec158e28827b62dc09e469d88de53c2345c5530efd190613f8b06882311bc208455f88ee157a29bc0470a6d141e35d85068b9311e435b455d893a071c23c99150aba39ac8af8d771ae616a627597c302621ea43e095d08abb6454812855d0d4640aa2aec5f702d615d40a48b36893b030c810437594264f921b2c039154209ac2ba81af1b5a36c4524416b80722364c009028817b073405e807b017e3b04bc08dde82273d1c5978f32817b073402e80bd06ea3af431a8275037e044c0b584f706ca12742a1411380f619d427f98fd1d8224cc76585f7084a11e40428439107620cc44b881109c63b642ba98650cfa044a24ec6510cfa1d721bac67b1d7902f605e8ebc839b01740e680c306e9119646c92fa86eb166431a846506ea18d42cc82d7093a157431a859905ae16a42e4803120d633946708a488b9316a47108b491d2516a69028e210b2f00c41de455da052386c81184792d4616c44238849204e40ac45187c90bee59fc320852d2e11127602386350b320b5c0df88ef25e615bcb49849d154214c6829852ba40a41aa24ed023205252445ab85b1320511962cc8635017e127427f833105f214ac018847908ca0a6c56a8243044e09ac8354465a05640a481184652cea209c7f0452b9c42386c286d2051c4d127605f85990c6a127417c85990c6a19fa24ec0bf0b3218d417c807d0ca216640238635093a4e64221858d08ce12d419b80310c6a135c02a879720b5135e8af879722a512d62758a80893b194405f8599008e18d49cc84430ade16342338337093a2a8440c8e9a893b57ac7358e6d1cce399459888d9137d10de341873e87575c6c9109618872301640268e20839b073402e4375943a0be20e6c0c30b3201ec27f8635039a0dd416b8ec286eb18d476183318b32011c19b8443273212c42d084a0839b3b24224887080bb017433781cc80bb06d402e810b039a0dd421b8037075611e41c88881066240121c8c05d021607340da8375072110de86184370cde433221bc0391a2a34642e68a4916550eae33790c7006e173429583aa86eb0734337805d021605940e681b51ffe18d41ba84330cf603121d9d86308d61df21bacff506ea400480280850bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13423c94b702b2420c84d86b70cf2428a320c089026a61f230cc67501e2461c24290a0846307d40ae8109013a0ecc30c81f502ba042404e806b08f2026cc0b8230876719d42d142318062013411894b70526055c1d945a3813264c4444444782120574078809d0136616c3da41f582120574078809d08f201f40fa85a30cf61bd4343867504ee613c32084eb23020ceca6d82f7267a0ebca748447003a371c186468780d605740fa85a30212027435884eb0cea1a1a37ac5a300fa01ac04c84f10d621bb60a2907901c203341f046b180d605740fa85a30cf601f4084809d0cea1a1c8c0833b29b64cf4a74844081c30384aaf4687b04a1906a7c90648b4705742d1806b013a02240a78d0d018203dc2e881088b47186413b867b00fa04240ae80f1013a11e431a83610c52168c150887a8b4705740608109013a64c42d14629ad2e09d4263958e8c3302740358ccd0212057407880c101ee02240aa894e8ba303c44a745a98b2e006c00e98148b2f111422185850b2a1a6c25084812f990bbe8da82df233909d619b844316fe5a5c22280e908fa1b2c17741f583ea19ec13a43038f521e9c6c491e5157a5c9480a42a185260c32118d2e9324e08c213ac09d021205740788753202d08c657c824283eb027403e810902ba03c40188af5326252bcc0d87a91b124054809808b09d6049425a851c81bb05742cc861100fa0304084806b013218d40fa80dd1d163a0c065952b1d2507d62cc82d708e20cdc32884b118860f4206ec1f50182388c035815d037e0304023823101ba1664308807d013249f406589c511de2f220fac15d008e4e242d08275158206fc060806b013207d407180e90d6201b41dd831305424a4418141f581ee166413a804703ea4e222afc6e5011d157609982730e324b4a0aec67b02b914b602c84afa97656220aec15d0182389a1ddce2102120eec70a415d8cea057224ec6e3150911662fb8af52262004c841415d82ba027404c9669208e2bd4807415d80fa173404e810900d618d422c86f5066e03dc0ae849d07c600642578456898f096c32a8254895f18d433e84af0ab61b8c26343e388860f8c222449d8b9a18d4b4b83370dea01f433e849d095e00642ad86e308ae131e37389c6895f3a8457a8e6082bb057457a86a6893b2dfc22180e90676551222cc09d021211641b580c1093a0eecb51952b10921f248f495330526055c42a8af51c31116604e81090182439c24e96a308b2210430c8d8904da657a24ece8515ea395a22cc09d2d4621046c48091006e5f6a084c67502110fb6a2d96a282130274084806b01321352084c09d0112026402e82cb013a022404c805d0b320fb4035863508b203f47ff90030062022404c805d00d640147fe967527a2042437d8ff888b30274044809900ba16641f6803100de01f4035863508e2032c24784592005123e887982b045243f2238c599008e0b5c2218b7f0675116604e85f70112026402e859907da01bc03e806b08f202140658ffd200261b416f8471109214b43e4935087db01ac0608e16858b12c419b409d81760272137c71f026e155c01994af0f52218c13782c50a290f469ed9398853b01bc4cc409d813a0a741dec09900f60e062ab80f100de01ac4cc433da9864d42177d33b05fd0b9e0958a8c85cb155c16dc0f113650a7e0aa81a7129d0a760358eb88147478cb4180a284f3109c042875883830d0c394413182560564c2f93ec821716c451640fd8b320cc416b409d818202ec6ef406b88f202640c180fd00d604c4044810b038202749f1883323ca518204ec1c1026200e4035809d013213fc248829d01fa18d40da80bf11b6070c46b409d813a073605f8e2483830a740c180990262022408581cd00d613fc07e8479284a070401892e90f8236240458089013218d445681c307a1070605f8183013204c404481cd1c3d06d6a1793fe826301ac0988183013203f40da80b9039a0704026829d09fe574c1ab827906c23af4bc083d10abe3b5213cc1b501fa01ac0c18099017207340e0829d0c6a04f40178ebd2f020ef43378f268263060c04c80b9039a0704037829d00d602740988f24838302e405f8dde836b060c04c80b9036901ae07e86110306026428280890216071c13c8017053a0704035848f204901ae0e080fd053a02fc0c180990a0a0224085809d0c6a399c7448b491d02181413f95d3248601acb1783ed070211641598483064a12e20e0c0fd0cde0a7405f818301321414044810b01fa027431a81c0853b19d407e427984f219bc07e42798c6a026407e81830a0a02240e6810b013a02fc33a9021038239ec2cb91848383181413f95c52ba6490c0df94a907da0e0415981c1064a0c9c18980fb0e6e167437693a52c5e63fa0b5c03f027b181413f95d3248606fca5483ed134903f605c827901fa02fc09e816b2f0238a20b5c0fd02d640aa09ec0fd0306026408581c704f21094042850500720a7c09e804d091e4fbc17282e72e9504f613c81830132042c0e380fd017e1414b34809d053a0a7c5a482db05de2dfc14d8e8d0cee3a843148939207204f471e42ef84f2060c04c810b038e03f405f8505053e00e4714848f077a372a16dc039115236d4247429f813259a4815429d81323a546e2848f2cd2459a0b5c0fd013209e4b348eca81fb060c04c810b04f2) (ReplayFast.packedGroup 6 0x48142cc91be86ff14347104013813a004c1bf82e7198e40946658b1c86ff027431a82e708660cc6813952b2045004e1bf809d0c6a13fc1ca82e725e60f9c2b78355066211b42fa8ebd0aae04d4009809d2056408c8148fe113d622ec1f643958196027431a8e1b25e65c2c219969309165c0c19e842e86ff0274663806b01320314b85837f00f60e5425a9024872b166404e863508660e068159027204614b4805437f813a3af433b902f0b3240ac35b900a867b542481342e78196027470d42d1b06a0acc1909766859704d42ab8161068a542416287c50fc25382162c47902c2262c1a242a3913a22944518d890ffa56f4aaa808e846309ac14d84792d9a1eec3d988a323ca191cba8929313da16bc9718d9082bb05649f695072a4d04ee3dc87e10f66214409a855702c22414a84412986c62362065c09d00d604ec7fb812900d611e404c829b2f02032c282413b8252027404c82a331aa057403d902500d601bc07b8129006a11e4078956f02b20a8c21a809d1fc2050c09d415d80d601bc07b8129009a5ba43d48d8908f203c401a95b3302226ca094c06b02523fec04c815d0252141427f809d00d618d4162804505960b44b888b4b04623fd2168c09902ba04a428284ff013a01ac31a82d10b3208c607e823085a30b2c094806b1fea0e54512982a859701ac094809d1fed0b1603782bd813a01ac137c099018904a623c80f104de0b2c15e93ef0f861f1495c87e1295e00bc16282d129420b9c82096c5028640c40948fe485cf03c424287bf206205047f242d1857a03c41ca826f201d0b1615e93ef0f8e1fec14d82cb04de0b141c0904720825b149be9030858b0af40788395059609bc0ae847922660b148988a5d090a1de215ec26f04eb0274810426f81e202641378275323e0b9c5ac8395202e0af4168905a85cf09bc13a991f00de027431a809905f20274663826f04ea647c0ae8635058a0e048af912530d62ccc8a9427584de057413a8b5927de1f0c95c94af005e5c44764427584de0574037809d0c6a026413a802f00665c4417c8ef284eb03c423c815d013201ec242809d1da609bcc0d87d51e1909be04c82cb04de1664168827516b2416c15ed3ef01e21f143f08b5908f212143df8b1884eb02642cc82d1013a18d41c080fd09ad09be165804501e20574162826f27de0e543e087c30f8a4acc95c87e1088a01dc2b7901920260af4a5a426f808a03c4037809d00d609bc13a8557133109d6663806f08f218d48af9125306261ac019960d22a6056413a908c84df027481280450886111436584a108fe161404e8cc70b4e119c13742cb82ba0ef2162c09909fe0622137c09d201611e4078855705ce02747f08557008a027466380f108f218d492b901f026e53e419e81570b2e09bc8b386770ded08c65a0900282bb01bc04e809900d6022406241098cde405a06ec40703e9032e1b38242813b026404e9915019603740608e1e81bb0b1408484ff01960372084c0cb0462030408486751d19042604e81090182032c0ae8231303219d473f42318132027406080cb02ba1844b348e1e82bb057406580c1059608c471442c582ba0b2c06580c11c5108c6118815d0196030431a82c501fa0eea162c09d019603742fb92d70b9a0574023807d018218d413a8e211c3a5fac1f642a18ade27aa118c15d019603042cc8e2681c312c41e840cb821203c404e803102ba11e404c80cb061a55bc1498159248659a47f2815d013a04240788479061a0a4c04c92432cd200c4a5787a91b120384065955f208e4bec139903081c3032c08480f1013a00c40ae8479013264c4a57830d2ade1ea414981591b12490cb3485a321364bec948827322e1032e33d815d037e0424078809d0062030403584790c6a026403e8047059608c423880cb11de0384a57830d303655bc3d3829302b220fc16f90a71b56142c4aa40e18c6a0264035823102ba19ec060807d059611c4065810901e2027423c80e1216a1a22070c63500fa05741188471037e011c04c806b0cf6030416580cb11de0424078809d08f2038428588cb29f20c346e18a68846319ec08480f1013a00c40ae84790c6a08c41509931295e0c34c0d956f0f4e0a4c0ac883f1a1e42b416f8955058a4292150c23100d619ec04e808920fa11e40848031009a057431a808b296e1edc0ac92b903f603f4854423182ba0b2c023807d0cf60424078809d006211e431a8275046264c4a57830d0f521e9c1498d89107e4a4416f82ef22ee04cc24b4231846264c48da423181e264c418687b5052609cc948917a83eb03c42ab934682bb04240ae80f1013a00c423c809903ea08c415083b3088e60dc4fc837f2ade59a40ac86a3210d111e08480f1013a00c40358479013255bc0ac89370d4642821d9c67b054207d40ae809d021211e404d83b302b2420c57a909e876700c40269351296e1f040938d89157a420a150c23102120574078809d08f2111c1d982a12abd111e11884f10212057404e804d013260dcb74837f2cd21e9c302883f2c5e0b7c80843b3888e08c427881f50212057404e864b0765111e0fa8446876700c4899903904da4dec97c423183ea04240ae809d046218641d9809d02ba00c4026810900d611e404d84590c8252dc0ac909e8c3308c40fa810902ba027403584790b9a60dc32086190062)) (q (ReplayFast.packedGroup 6 0x26403c8341031101ee0098089018e00a4065803d816e388a009c03d0052007c00980cb013a18d404c807b113e037c7f48e150d463fac2a88161068a2d243e28fe70fc202844858fe281bf00f4014809900f6004c00f80cb013a01ac31a80990c0a070c55f80df09e25d3c07987c11b1256ccb0890e702d62402079c3452526413a06fd059034e4c641a240c78052026403d801f0312050ca50403d8052026401e807b003e032c04e80b70cde083a01ec09d007a028c00f8013086a08c421886a31fc2651481340a3824e3f8201ec01f013a004c21a8635013218140e18abf203e04ccad987b3107e00f421884f1204e5d3c9529022807b004c04e801f013218d40e198e1203d00a600980cb0aae1244014815d014600f405b8e14807b007c05180290536004c065809d00d611e431a80990c0a070c55f80b7124e00f471240a38026155c248843509fe127c03580a3029e65c451840a3803e0264035809d0026155c248843509fe127c31a81c302aa069c5184055826a3af2014c2bd002612442ab801f013a028c01480df00a900a601480a3803e181404e801309222afc19e8ebc81430a0c30292e30cde15acb8698fb2db1015623c8ed30256056427193ed10c20a0c05140298026124400f809d0052031c769403d82c25caca8380a08053407cae587b924221c2424a401f805202dc00f40298052032c714401f805203cc00980cb00d6026401e84ff00f6227c7148ceb1fde13c402a9019007e06fc00f813120f24bb40a29291019a0fcc1f0818082630a6c10c903880ab032c714829b08f2098cb6081af0f76414c45192e32c5e16bc2fa8642807b00a482e802901be3b2a014c09d0c6a026402a8089005213fc03c81892d8a00f400980f300aa026401484ff00f2173409880cb01125dcc0c441318bee0a6c23c83ff04d21c849be96cf0fea1fcc0b0815f25664794429861d2ff252d49019751199e15c402b8751261a16d2014c055016e00a40658e228053015400980f30bee032c23c8557092229740988029016e1e8c70c4055802603cc2fb829b08f2026402a84ff00f600e45fc8aa104d607bc10c92d9035e0a8c3dd857b2ea2333c3fd96510de603644694055802603cc14d80cb013a11e431a809904f201ec01c826b035e0a8c02a89d684f3004c21a849f04eb155c2488bbe80ab0154ba885af25c503ce15e809d2056026407984ff00f6027400984350c6a09d4275846d04f2049409993950a3e407c34186c70e6a49241be4279813a03cc13a84eb08da026427f807b00260b9c21a8635295a56cc3dd889704f200fc118848b29b640a4341867704760df416288d507810b162758635205e620c80f81452f721cec5a1939484f3026407984ff00f6004cad987bb112e09d42fb8039013a22ac24594db0e2a1c442bf988084eb026407984ff00f60b9c04e806b04ea049c0998fe1203e41e497680c925860604c1c83f325220e0213ac09901e613fc03d82e700260274a5695b30f661ee441f87e12052409c2a88161254a066c811879d01d6280480542319156004a079c09d1d7a027481280dfb032004e06f8013019602dc70f40df846203cc00980df0d46410a06fc01301be03cc1a287c710ee19bc82283f10ce6412a118c23100264102118c0df01e6004c76082cb2086181423684f71fca0564a9387cd0f8103ce009809901be03cc27f807b19a2411c66a8aa113da292413581ef0ade00bcba0808f042e04cc96e903081e7004c82080df0026032c70f904704623b0206fc2750027004c06f80b700260114b8880f305cd044e0229711245e2ccc221859b0225037e00980b701bd044e35484a081bf004c13c80df01e7032c04e806b0c6a02647138c17240a044c71040df8026032c2cc80df1c46004ca4e8045088a122c2b785cd04f2155c06584791c5217dc07981310e550af605b82e684f30b9c05b8012841f01e473341138e4e2cca009c013022609e415e820f002619bc065837e857b004c08982e704f30d54c3b420f8132004c035809d0cde18d42f180c48227004c04e806b0c6a19bc089820f04f23b0c9028ec884f3027475e420f813210cc0624113813218d404e80130cde0af450e84330226083c9029293202e1f0401b82631b120244465812703863fb2107c29b08f24044828904f04c6241a089c635057a10cc04e83308027026400982bd25e65c2c02086cb091609e41aa82c500f613fcc8d869b09421aa423e848130720e541678113013201ec2ab829b08f217dc52e81310766016490296991e3a3b643a581bf04f607841b09291041e151a1d9cf191dae0d8494881bf04f60784be6820f841e03921cac2bd2e164bcc3658099058a01ec27f84a108fa60e42b780130b3219dc765809900f63b0c94987c1256652d4c3282651e050b3e1aa8041267a1292162c013057a09e416292f30ade2a846758ced163a4172162d2f30ade2a84b8586cb09fe128423e98390a62032c2cc905325261f046c482c484f30af4979856f0026032c31a8099086609e403d8aa120a64a4c3e08d890a561664162d6c1103909e615e863508664bcc2b780130536155c1ca8279059e0b142558ec284f3004c15e92f30ade18d4219839508f217342cc83b30bee3b0c94982790f823bf495995168767155c06587d91e6612ac162439585962a8431c91a5227e) (q (ReplayFast.packedGroup 6 0x1e2c08f413d97aa156c098411f823e037c812411f803e02dc06f811e82771a0c36641318dc6271a080c045245e0404221411f81ee155c05789b2803f037c00f8ebc81cb128423f858e81bf007c33580de81c300cc75d40df817601ae0098ecc803f01ac00f902a80d7030400f80f70d4e19f43358013117a472200fc013003e00e403580e101be03940939945297252b408f916522da455c094c6810c924b8a08fc01301e7199481640e5803e01ac07080df002640b43c58fe081bf00e400980df024e58b4a5c94ad0f724844a7a89f722a5037e072801301e6037cc0c915f211a22bc3f888d881bf5f8406f973113ee295c89240f381e6523c81240f381ca569481140df81be1e74a47912481bf454c06f912281cb004c4ae406b803e004c03581272c5a52b43db92b901c258cc73786651cd501ae00f806b01ca2c9430586a10d0213c484789f91c65039600f80e130324092070cb25003d037e248958680d7007c009806b164a424c73784f1009a60a4b74406b80262c9473798d522c5007e00f80e10cd6408200fc0e100d601f400f92f32e1619ac36580df01ca16340798ccb0c1103ce2509025133e10b481140e580d6038400f80df02b2049c335970b01320394334902f0ab61994c6d98c528e205ec28b89e281cb5c2c245866b161603cc2ab80e481e74494474915281cb049c21684e303ce448a06fc66b1fc1007e070806b003e037c0728e1a81bf19ac070401f803e028c06f8e32803f3854ad1801f1fbd038603580e101e5042e009902c81e7004c079812702b202ac9e48e2a81e7004c7f8405da0be004c2ab805d1fe1039609380df80624dec045406b80d6039406f90210cd6039206fc0df01e619ac81240f3a5e65c2c365807d09fe1a6cc8d94530b1d039603580e180260304816409da0aa54ac833406b80d6027407095a32041038607095a31c350386c9895a3204a037e278858e813b004c0508e2b002602ac05e8273061a5fac81d406b80d6387c00f900e80d701f4035809d01be03840788031303503867118e1901c213c44bd94711c4e17d4aab40e19c320e4425740df813a037c2c7869509e23a2206fc031295e1a54181409d8112026404e80c4815f29ac70d409d815e0272065c7171c5902be09a8477027653e4ac48e18813b537c2ab858f0d2a136c280903480d701f4009902d0026028404c806b0cf6027437680ae817b004c4cd8e2a815f004c82f409d802622dc53680af0aa2058404e40af802629b445b808f0f6e4ae405784f10026419c33e8651096a146c9388440815f004c89d8e8f155a46da04ed26d011d01ae00980a101ee13fc2ab8135013a1ee448187e10336055c03580af018e02f455f84f706c2048c07192c6818f004c83340bd86c209dc31440af89fe022414f406b802613fc04e87b9242201ac1b082770b51028655d8e2a80d704d42ab806b09161104150903a813b562472f9575227501aea9196910cee40f202ec1590f9a1f745894057a4265b32014cabd273e2ab200fc0f10ea5004e04c863500d60274009801f0a0a022402e8057014200a401f80af030e1ecc8f292030096181413f9243037e52a41688080815f015c0098099003e1414044805d0052287401f80a100d618d4875968121de48143cd90e880af0264009801f0a0a027403580bd1ff600e4050836700ae220c22e900480af0264009801f0a0a02840358089017a3fec0c387b323ca480c02b87bb11461fec14d8367015e017406581c708f217348028aa103de5d44b65822b24a659ba05ec06b0196004c04c801f0a0a022470b805d0c6a4bcc2cc856f0bc602f45508593222902f6035809d0196004c04c801f0a0a022470b970b25e615bc1ad84990c6a01742cc85e30b1a16846638d2121ba436c86a86ab00b204a44df403daba6490c0df81f10279007e01480b70026026402e809d00d618d40df801f0c0a09fc92198fb2952628c16882b3064e0c4c014803f2bc100a603580cb0026385a00fc0130132017427f806b08f20214050801f1fba053ccb884e30052127c7fd8491007a3fe413d8a0700f70d9c75c403d884a0f4ca4480bc805301ac27f801f32e2053c0098fdd0196028470b809900ba18d421a92f301fa166401e96931dda042c773401f80d6032c00980a11c2e026402e84ff013a007c24f8ffb092200a403d8eef06ea43f203dc06b0026026402e80cb0142385c27f801f093e02747fd8491005201ec7fc8eb9007e0d94bda8aa080f7124414d84ff002601ac1b583d302aa069c5068a07049201ec05ecc051ddd01ee14d816531b2144c26d888f030e047c8f297c91dcd00a601f829b037e18d404c92e3307211440148ff904f60d840f086b300f500a61b583d302aa069c5038a0d04925b640b998e6803f004c04c805d00d6032c0508e17007e06fc27f863525e65c2c07e85990ade16842c6869b09421aa4240802d0096017c014801f06c2078494880e52f99007e00f8ee28053004c035836b07a6007c77780291dcd0286035809d00263fda03dc1bf25c62804263403d89c60a6c31a8367025e023c45387b323ca17249498d431a8a43c488790fd0b3219440708336805326fc776401f89fe11e4042836724061f043e38d8925661fec451808f011a04e48728009017a17dc9eb4013802600a4065803d00f6004c0448029003e) (ReplayFast.packedGroup 6 0x14a442441658cea03120b0c0af02ca062403580130142067c00988b502c20164a6280c6833f02bc090818900d6007c107833731e2067a107c01f00262634245905f2a12419a0cfcb7f066e0f8c00c8457033e11ac27c951105fe1104192991b0b89067e19b83e30032115cb178569064a12e423e862308810626090801f09e261da0b2c01f02421f540b2409d802602720b2c121015e004c219809c82c3004c82a415993f246c2090c01f015e02f453180132092004c82f8ecd139a419a05ec4f10c96007a057c65f003f067c10780bd024202bc00f801320be41c47158557026e09a4c6a87bf209206243ee414380263a3c0b091b0817b02bc05e814302ca004c11a801f015e067c0a180bd02ca0ffc00980a102be3fc4055815926fe53ea0a1c19f024202f4057801f0026050c10c933916aa028407b8793030a38ac05593510f864ae49d096588433067c057801f0026083c1ff906702c238aa107c013015e02f481d419f816e04820b2c0132075048600f82b501320484062416181e215440b097252982067a090c20f02ca02bc0099071003e02bc05e820f024201ac5298013116e053481d93390e22023c3dd87b9112e1f84118855b04324bcc2b786208463004c4c48ff0841f02f4057801f002604841078ecd14a641c40d3808f0f761ee441287e1207608c411bc55720bd08c61ff81a7266a417c0ab871f2ef2639a107c013015e41c400980bd015e007c090820f1d99086683a90490cee22bc836420f8026294c55f85f509ee460481d8cf1163a412401c88af20da19dc2ae9074824302bc0098121017a02bc00f8013041e294c45b808f0f7240ec83387e11219083e057806a822b094c08a41218aa2419a05ec121015e004c05e816520be02ac7f8855702b2138c0958911033602dc0504165815e007c009905f015641c47668ff104d6243a05ed25702ca0484057801f0026417c8388ecd0aae09acb6687bb112e083c55f80bd0bea2eca107d05f093e4124248958714322c6a0b2d257015e04840b2801e83cf15442ab91b082cb004c82f90711d9a419c13581e6824304840a580af003e0ad404c821902ca13ac99c939506521cd439d872d046611f4924820f0e4e48bc03e93c082cb086409080b701ee004c05780a1013205ec0b2422ba0ea156c4b14165802605948334219a4ae0482107c4eb0466047ca3a9294833b03ac0cb816a830342f48e29945232d0486057801f002606041fd812119e233cc055819d20e104860c080af003e0ad4c23820f308e05142789895157e4ce49ca918104661cec1d1847d02ba1ae4090856514cd083e1bb809916724bb20c0c0af002641c4057801f00260604107840719e233cc0558ff11d9a41d40ac81272b9a09ac9e487b31c5648b48338677163a41b44579048841f0604057801f002633c467980ab033b3fc47668159024e57349e487b30f7238ac91687e120ce06640ce8b1d099e22ac82441f182b2058485b4181815e004c0a284f1312a026467992ed06c241e401380c9019a0f840c083f3265608dc9ba96bd30421b3c1e441e18522072a0d7c55b0aae3a420c8c2b511b209a46f4413f827e11b20c4c8630e3e1fbca89416b92c629cc0c889e2815f06240d780af02d602dc07b81e103e203c44d9855b0aae19a483041f1813201144e78c1b245e5274365991b0ebd07be4d18e1882d713ac8c0816a815f062405781ef208202dc07b82e51c3d07be3c481ae83ab15444d941af83aa062400f80af01ca06ba0eac189003e02bc0d780b701ee02643c5817b03aa19a465780f1117a41a4a95905683ab247c9178669244207542ad82db1c4a389c0b0849c83ab41a4716855102c203c44b141afa08615440b080b71c3e0134078972529f21f0c3e2812525721f840cf83ff20625ab4807821f03a906260f78189003e0ad404c81af018907be0c480af003e411c760878920825f04334904a831307bc1078ecb20ca07c40c4905d325e5c2a0f8c20f20ca07bc00f809903e254ac82941f1856a07c4062420f83de007c15a8099041e05cc062420f803e0ad404c80c503de007c020970b093219a40f884b70f1619945ea8bc901d6083c3ca826b07b254ac7f5420f9d86413c7f38551090d07c65f3858e83df02bc00f90471d82410c13581ef0f1665cc8208903011d07be760928912363f920f3c9032d990786022922f16fe110c365991b09421aa43af41af86aa163a0c4c01f056a09ba072c045245e03942214173a5e65c2c072c6cb01c905ae03e98d282bb4e54b719338823f13ac9a1930681bf1f84b3540af803e037c057811f20ba6354714411f8cca047cc6a8b0120b5047e21a849f04ea388a057c0df015e38a44fc878920c902be33287890f16037c057801f013205ec08f8435056a2c042ba8e2502c254ac7108a47048210842078a54823f389c4fc906281bf02dc057c01f015e037c332811f04d622bc82d97c10cd241ba08fd81920b9037e21a849f30aa3b142ab8bbe815f1e2400f80af0cca037c4fc90651602418a06fcddf1c525c8c71340af81321e2c0bd80af2b4a037c7638feb3256413a06fd52b1d8665147f340af815e3b1c7f590652f4e418a057c55102c229ea00fc01301be40b408f80df003e057404c817b01ee02bc81381658aa205844b1401f816e007a0afc0131c55047e3c4811e82bb)))) (q (q (ReplayFast.packedGroup 6 0x379c33282651be6108412093b7044217d457386810cd237c42a78df880c30174714805d00c202f4057826b115e182c3408100817b00e405796670f66479413588af017a0406be286651d1502f63c586651c763a4c4f3948d176a39d2057c01f0186386a030cddf00bb02fc00fc013003e401c32f801f017a0174332911480bb19940e7801f015e0174080809902b2163c05d80bd00c206740a18473084e013426d8013010a34f469c9017312609949fb87a90f5e1e9c42587fb23ca20fc2fc91e9089e58943348297052a12b416191190b6610144074061817a0174057858f02020114030801f033e43ea0e7c0bd015e163c0ac805d008a018400f8e4b033f1114a4e859515e1050e05d858f0b3201b205ec01f200a02640578159020201742c780bb0b9a01b40a1804d003e182c03080bd08e6067c0e78227041e15dc13293f72d6247cc3d48293036e4acc12b940b2f2e19a491e420f8286073c113801f00c2056402e860b0176040404c80af0b1e173403680bd033e090433490d10aaa2b420e7c01f00ba02ec7fb419f88e601342e69831218e435c019857704ca4da48f996b10f521ebc0db829325661f943fd825709ce0a0487040bd809a43dc86a90c50aee4fdc13287a9256619a405e406d8c1601144e7827d264e06fc9b9931505561c3408b8397074e4c6c0fc8393128e16342d093db00da0bac23f84831281050e00f81591c2d017600f8143200a007c0ac805d1c2e01340cf866b0cca405c86d88e71579067e00f80af0b32400a0a1c10102b2007c0a18eef1c9a43f40c0866b21b906061b3944e8287007c0a1805d005205840c0866b217d060600f814302c2568c7fb416180624c24113891c8287007c0ac80611c92378c0a18e4104e215dcac487bb112e19a431087171c9d050e0ac809902c10406057806101ca04040ac801f013203143339002820302bc03085cd0286040405781430cd652749178b7f01321634305858f314a09f40df937308fe1c344ac414382b2050a0b0d5a301890566057806102e502f687e940b220102be057801f1ff502be32f80bd015e02ec0ac81610302067c0e7804d124607c63329016839f007c3328e4a833f007c0cec66521b50606350860b003e010c13e81bf26e64c5408b8397074e4c6c0fc82170ade2bfc70b416180c2007c7ff4159815e02ec05e8061003e05642488ff7039e385a0acd0d71c922c0488340bd816e02be00f8099017a05640b08491033a06040cf80af070a124400f8edf0afe54d4132883b112e198ca058ef0833f3bb486d89511495067600f83b11ddd060605e801f013205640c081610cca0e1477641818c160584248801f1dc2436c9f28663107240bc90885550e2e656c28a8fdd0272116c80f416180c2007c332910482b359a475c40bd80c2007c33580bd02b205843f6883d0f7a061c75c4161803e40120acc01f0cd63fda05ed0d71dd2441c1b388ae80c3007c00990070f1219940c0806f01ee0564030878b017a2dfc03e8160830301840ac8045003e060405b8445183a307c40b949c83030564030801f016e307460f80f702c3011491784430cd2488424c86091792159c1ae415982b2007c332900282b3197c0ac8161003e3fec01a8181015e2c042474181803e01840b081590f1601bc07b85cd148e090421089510302089c58086a712f1060604c817b00de03dc86c8a6b11e225920b0c01f1c2e02dc0304159817601860308013003e401a030c061028719ac13740bd803e02f47ee409d8cd60312030c09d0f161e2432f809902f65c2c00f80612e063ff480088f12dad0186b8592f316160184c1c414189e211b204ec65f0cca027205ec01f200223ac7fe409d817a017400f8ff7003e3fec00f8367013a400a05ec01f0132135402e40af803e3fda04ec8af2009017675c801f817a004c057805d024a0274050801f20be3fc40558e2b0aae2a3200fc01f0d4602f40578143013b02dc02e80bd003e02640a7814d0e7a050404e84eb29b60ca4a38807d2acd027605e80af013a050e00980a101ee02640bd81f112c1027600f80bd00ba053c05780990282525c979970b0bc6126428b809d065201f43944141803e02f402e814f0d4602bc05e801300d63fc4824994520cd017600f8141294602bc05e8013250e050c0ac80a100ba01aa0acc0bd015e004c94381430282007c4fe806b20be3fc421690548287004c0578143014203dc00f80bd0d4602640bd81f11289050e00f8141015e02f400992f302b201ac942814282b318b499c4143815e02f4009809902f607c44ee4141815e004c0a080b70286417c82498d51c55050e00980af003e050405e80b7014203dc04c8673028605ec0f8822a828302bc00f80130282050c11b801f015e02f40a08143002601ac82f8ff1070e41220a1c4eb0ce62d4a0a0c0bd015e007c009809902f607c40a086730cde19d40a1873d2dde107420189db14ea41d437190e2828719bc33985232e36004c0358181250a08744944141b2e2127c0cf89de824306144a2819d13b502f600f812102b201140a080af017a058405d81130faa004c107814320ce657482a4143802645fc1ff8142841f004c8b1916932ba456a0acc0af003e058405e8a630026057c0ac98d52091056600981592311067e82f84912091058605b81218242007c3ea81608313) (ReplayFast.packedGroup 6 0x50c5e784cf31a22f020a1c07d09d6460437189b5035a63449ca413b80360f8a070c6932fd1027e09787170e65016601d99410053199402c8029013e3d04026803b237e01bc335866922ce470c10c82270dc64bbc56b87af04821e7c9b59398813f199401d80290cd2086483980af20d50166014801f017e38a2014c665031203843358029204e016498481610f661edc8d191e5107e4ae4239860b25d257549d682930b5e0b34334968d25cd0166014805d1c4900a60c480e10076007c04c8477005209ac02c930902c2090c3d9829323ca20fcb84971302ae58546d98daf0286182c2c7919b0712136c2a4850122f1016602c801f017e389a02cc03b01c20624014847704d6007c042813b09ba15242318159017e059c02c84ab0822175c22688eb0bea055c42088491b121f24b60809f1c62394c149838882cf395c73896c112fa4b843d981b70526608c97f83611c6d0566135801f017e388402c8477010a4a942088841109217d46c487c9011e027c46b82932f3a57fc23684f909f60f4209dc03b01c20624014801f027602fc0ac8e591d026034b604159803e1e2c05f858f0cd213b425b81591cae3a1cb60857704421b8ca3d87ba827700ec0c4801f0cd20eac0b380bf1d023a4425586e3027623ac71c413b837e011c3f888ef1ce604ec38c8bec82cf011c00f80bf0f1606fc4778e2102b312ac4758e3f0a9e2f12014c18901c219ac01d8167009a00c40cf84dd0a9211a4280901f0052455c84897130fe2056442040298a921374280901f0062013423484ff005207348178717039e402a0e6c54909ba007c7f087f1224608a4a3e80eb082d067e00f807d033e35e48af814310b1067e0148669205e02bc1d5900a82cf059c00f41898076058c01d866b01c2062400f819f039a0584831419f803e02fc03e8d711cd2459401491270cd2011c1d593990b1a40bc22186e30c125a6c8ae4189803e00ec05f80e108ee19a40cf84dd0a920624135850103a20134018930902c2090c23487bb0f660a4c44b91e52e12055c83793f9206e3fb42fa838883a309ac71681d11c325b0471391df033907460239399088615bc2458aca831300ec33482190cd606220cfc03b16fe19a423b801f0cd602fc070819f04d6083c98482430f660a4c8f2961f2e12055c0b0823103a236fc857860b0b1e13e427d838907a20a443a2917b0482624c54d41d196fe07447f64231a3721e2c85c420f833e086400f80bf1c5a389c2a7801f017e1b8c03e820f0482103c575420f96fe011c9cc84430b1a1684107858f08fe514c1e88e3906c6279c739419f8432062681780af2051038633280e082c716e41c540e19d8e3b2433580e102c6067c3348ebd2c1208c411a81891d7606748f893f683133cd47818189254908d66f68df91bca4a9494d819c846300ec070866909fe3b3c38b81cf8dc6073a0cfc0e109fe05cc01d416381c2152427f803b0cd62dfc33481631bbe08ac36186690a92004c6418f49044e163c0cf8edd09f213ec1e8824115a108ae27f8f0f205e3c5437181cf048208ac56c96ef15ad073e1d5939917be168421b419d84ca289a0b1c07d039d03863328ec7007619ac0708ec5007619a400f8c6303a2058c2a7819c83a362dc0a141639e6a23ac76e40e1803e02fc0e880e10cd2058c10cd71b244211020b1cf3d015e3ce2070c01f16fe01f40a186690432090407088dd08ee583456881630a9e3b72115c22732dd086603e820f96fe14da0e8c01f1bde303c60681431bc207444758dec83a3379c6068df3181e19a46fc854f0dc62a946f282410aee0884575941715cd073e02083e33071067e26e84772c3e058c3e087c52c1a218c43980050ffe14d43a7866c833b3b0c2308eb682b3362455e9016828755e405ed349028102be2a793b2807702bc01d8665017a4112080d89325dd02f6823866b00ba387c0b09020815f3b0401dc03b015e02f4080804d028605640ce81ce82b300d427586652f861ea4b1f943c82872c0413595ed0cca1e24c1d4101817a00ec05780992cd240ac04c96690f3a1e24080900a817b00ec0578035017a050c0ac819f03a21ea4a1e81f18cca624a0e8cd89106a4bec9f18efa839f41744919018833f00d40268665312601d43d487a71b125f0c8f296c109e2279489f41598f3a2c040f84143828605640ced83f20ba57b4455812f1166294a0acc143006a0134332906b02b2089ca4f4159a0ca587c3c58fee828700d4580826b2cce57b43d9848b23ca1994c1d801f2af2418cb0f8fec817b026401d80af2cd202f40a19129229219948b54143817a0264b348035084a1e748938143224a12449f197c50a92137441988670c2a2a5a0a1c79d01321994bf081d110661e2c48c40bd813259a405e902a8203040441e978482031ef423295b3204a1fc4b7b40bd8cca02f43e08835020102f605e883d0203485c81440bd8f7a11945d5829328de409a057cecb015e00ec05e92091d7502f633280af007600d477f843b107a1ec4026866b1de6483478740af9d96199401d80af16023b22057d5a31d7901863499408807700ec030805d0cd619940578e5d2bb639b2057c0610076017433297e12f6619ac70d403b80c2017401d8def00c201746fa8de5092254d441d88970afe19ac6f38265281619a46fc403b9bea37942bf803b0cd6)) (q (ReplayFast.packedGroup 6 0x3dd2247c0071ee5121e0038fa8890b001c7ad4483800e326223cc0071f8111de0038c9a88e7001c7c64469800e3822231c0071c0911860038c1288bb001c7c84459800e3e3a228c0071c01113e0038f52889b001c6ff4447800e3e2a21dc0071ef510c60038f7e885f001c7e6442d800e3f4220bc0071eb1104e0038f608823001c7b2440f800e3e22202c0071f5d0fee0038fb287e7001c7d643f1800e3df21f6c0071f050f9e0038fbe87b3001c70343d1800e3e821e4c0071f850f060038fa6877b001c7e943bb800e382a1d9c0071f710ec60038fca872f001c7ea4395800e3e8a1c8c0071f890e2e0038f808713001c7e44387800e37ea1c0c0071c190dfe0038fd886eb001c7dd4365800e3e121aec0071f390d6e0038f9a86ab001c7bc4345800e3e7a1a0c0071f250cf60038f948663001c7ed4329800e384a186c0071f6d0c0e0038f9685ff001c60842f9800e323a175c00719590b9e0038c9c85cb001c65042e1800e32aa168c00719510b3e11082c283a311d40e8419faaea1ee43f0819e8597136ca97422b84d608aa164c0071ec50b1605882b2857b2364a7642b3800e3d52155c0071f2a555c75742a38442255a150c0071eb90a7e0038e2301623d7213ac27508d90a6e0c18504852f5ddc9198438852b1ddc5e9428d80f2141213cc60504fe4934ae986750c0509de29e9519265909d61be853f04e713d4382846c84df1d342a58aee84872184447986516522d4211bc1c125e508d614694a10086181499295d3007a0e9c164931a846317ac2f291eb0ad908ae04791df2bb908a65bf84f306761a0423884413226536a10aca5115a2063c561420f8bee09cc8ff41ff86c60f420ecd2f33215075e0038fd683a315440ad95b30f661ee442887e10a66538445541cf82722aa20e6c6e5012106de04184252dbe4f8a0cfc55726ad059e13392f882c31efc99f93e282bf087c01992b90fce075a0acc1bf04f6646c307406d8b1e1664ad180470c1662949b9806d0e1a2dfc221847f07a1050e2c7860b0886110400e9241133a095c97f85fd09f9031e13482c281573a7c73597c11d15027eae5818681330224c3e86410bc10216249996e80d70ffc38f86d4809b10949f440298e2e2eba00fc5bb0429004e33297e0800f01ac00f800700260564026815f005216640b0402982be01ac0ac804d00de007c01480070026026417c8160803f050c0af815900d600c400f93e3107a1ec4a1e883323ca5f140038013013e02ac15b92e8803f0564035815f003e01340038013018e027a00fc06b02b2057c0148007003e004c04f905f0156017481d8267284a090a035c007003e004c05c8ecc80bb1cf414598b102925e8c28f8bdb0ba500a60148013000e41c4042805d0b3201ac003801302b2013433d8161a05a031ea2b901a80bb057c02e806b018e004c003902d02c241b20afc0c3003d056602e80c6810b00a404240c7800e057a042c013000e41240db806b010a01ac0b3805d028605640098007036e067c06393cf20a9056638880992cd200e404f81b704d64b642fa8cd7000e004c0ac868120cd031e00380c682cf050c003801302ce41c20dbc013000e41c20b3c06b02ce021600f80c3000e004c042419f803e030c0038013013e2fe43d9883f254a41520b3c1672672651ca6d4167803e02fc0ec80070026419c0acc01f0186001c009809f17f21ecc8f28e2b2c3e3fc20a1c013000e4122085ce6f2e463a72035c00700d5027e003810a810b40b44b5905e800f197c0034059806200e470f40078052001a01dc2e1161100a605c801e800f1994003906b007600a400f8665000e19a410c8ecb00b200c40268695010a089c97787a91b12650404f86e3179e155482e409fa37a630485d40858cd219ac81786e302862f3c2aa916080b3007c05f86651c52001e01486950cd601640038159010a00c43348167013e416c98487b924221edc95c87b3107e09ac3da819f32b63fb20cfc031235642e423995b7276a04bc27184c92c91027e04f902e82cf00ec00f8059000e056404286690cd602fc0b0902f11f607fa042c02900b2007c05f80070cd61a540ac8669010a059c0ff818984d6235c38b8555011e1eec3dc889724224f749fc4167803e02fc3348e2c810b02148178e6b1c66399473386e332b6138c21384730e2e15544348861102221dc8f2883f0bea1decb1295d50e9612a42d785452bf219620acc1590076016433488fb1d8905663348ece800f016401d80290d2a19ac3348b7f043201f40ac8007009a059c0c493090f6e4ae4305865106860f4408041898062062404fd091013e457a0c4c6e3179e1554812416782b2001c334866b205e0584837400782b200a400f803b00fa19a410c8b7f00b21a5433580bf0306386c003860b0b1e19441a184db07a2059c71d8e8b202e04bc38b85550e0d059e1208e1b04d61b8c0b3983115ad059e38b855511ae2fd451e84131641001e13586691d3e3a4471f88d7011e1eec3d988970ff61fa48f1860b0ca20d0c1e88e610aee08844be80070c420b0c008832f06b250d20acc03b0cd2086402c8167007600a400f80bf00b2377c335866902b22dfc03e860b068619441e89893048208647a48f030aee2b4456b8ad3099a64b456741679d921b8c5e785551d8905661158f0a828701f427591810dc6) (q (ReplayFast.packedGroup 6 0x13fc22285a716fe006422a84b132361aac36787d308ae4e643d991e30ff617dc01892d90e2e02fc05981830a4a0254b9f812f09c6624c2e29687058607f407d8299132e0d64263853282d302cc0b48485028e17dc018826b25b21c5c98487b3010602ccbd6978909c6124c33b852a82d3051c04180c3016612741ca84e330da5e2424388610cee0eda0a4c41100f20b220a3c1490b0202cc0b4852d09d6051c28f846d00fa1e1430682f70a7d175e05982b282d305a40a480b30cfa0aca0b4c1690b9302cc05f838682d305a40a480b30cee104a0b4c03102d216040a48b3114a602cc11385d3261222bc3dd87b7112e4ae403a800d12fa105c0b4858102922cc452980b3089e4e64334856f296a10420b4c6730291034e069816885ef13ac8c0939508fa547a14dc26b2ff64b620a4c5810b920a6c03e85d70b9213ac350827501660bdc0ae841709d6052409280b30072030c46c80910f76225cbdf8b730565175e35185d381660b2214dc0b30535172627586a10b910bde27586a104ea19448c086a305ee052411483330976047c190875c8b9302cc208458181660a82199c333149d12a6254881a8657160419542038dae080a2ddc81b275916e6c4988de8b6b1af439f456786520eec3a685148acb03c4804455d8a92570a282c5052b6514ee44688868a0b5b843db43fd8e220ff2257d3e3013620f481787bd2611129605b852c889b45748cc91ad047e3cda1ecc42708de54321d8c6f91bbd0e9e3a68e9e845b11f425c991b04590dce2d393a885c302cc1c3428d8c4a146a142c74d159909a61358d8925660244aee81252ae1091e19d82f729b604942b34235a60a44e20ced39f013d063613593092e2e487457e87bb07120a4c2008897080a06745d5834082c314dc1f1413d80ce011c1b99398822704f481740e9895e0e444d08340812f17b41204043815a007600e865f0821007633a801c807b269c5d0818d14dd00761428635003a4c54021803c803b091c159827d003a181455f92570cde02e414280b70c6a624c120867303b61bfc20e8a91159a03a43a6809702820ec200ec0b9048e0acc14280b7003a19bc3398113046a107412098931522100c1f88401088d044e05c84d50cde044c0b0401d803a058211ac1bf04d10586150866f0501007600e80b90cde1354089c2470ce602dc31a823504820accc4984f50ab22b42074d03d04c20d1204bc4070ab22b143379892803b0acc05c828504d206fc1468247022605841428269003a025c092824701d2044a146c3f104c20d52134c5870c95091e05b8386822702dc08983d9323e02e422685b504d21132089c0b7051a0b842e680b9022610c414080f7048e0c32089c2852e76113cc35949d090a18d4ba7851702250b8620b991f08250a36a508043050a18d401e428189fe022414640e9af0e129203cc27d0306000405b8268808b2dbc90b4001816e0e1c044850501d20a8403c8045000203c40c180b701ee26cc2ad86770689011607896c5030602dc33b841d080603dc4d3400181d202240e380450b9a141403c800109f501161d380e9016e022428282b7008a0e1c159821f04ca060c05b8677050203dc17042eb8aa2156c1cb42e1a93a03c44d985510ab60b841cb82eb06750a061f384070f55011604482b70a0a0e9c074829f061a13ec022844504ca087c078856f050219dc2164281880e4974161855d0ff20a043f0973b024a59aa1d3c0e92eca0aca19ec55b133103a615080890a0a19ec03c40958cee13d2000c001202e0e9c132922f0ade0254c49853a812b02dc1c040018c2218d415a85cd000202541a080b7048211441138ad101d214f42108ad281d30ad405b82412d2e1844022949d245e0cdca0080e90aca58bc2dc89f10a2e155c19e45b9832a064c56191d512e1025605b80948b6b01e414f40958b9a088413282b504822a4c1108183056a02544f88ad1050206540c98ac3269e25c229dc2b500de09040af8a93012a1fdc56889f1032a0b0a1d3c3752eca405a15bc52d051a10ba13ec0b909a909a607b82478aae07fe00389b2800317dc2d88001274e07b442382930f3e07fc12382690ade105c021963b04fa06fc98a92db264607e41d3943e84d316c42fb800103da4e9c423879f10824acc2ec82b72969091e2d8987f0aea0adc2ec41ff8b6200049d388470f3e14ec22740018b621734224804b0002014c9ec81ff048e02dc22842478002003411085770fd6268a0ffc0430d0a18d413e81bf048e00b413e8b1704d202dc1ec846308c2527424081fe8b2f00d42ab85968b67166419b45a98d8e10da2d1d6ef2e36536a2cbd3e3092203c441e885b0f6212a4b74804b08a9164e2ba8a43242d15fe13582b28adb63b45814105820a4cec0a045678e2208aa147c55b11c9001e003828e8abb001c50f4547800e56c22a2c00711c10ba600382e88a7b001c7cc4535800e2fa2299c007118903fe00380fe8a63001c652452d800e3a92295c0071eed14a60038e0e8a2b001c7084513800e3f3a286c007193d05a600381688a03001c7d544fd800e3e1a27dc0071f4913e60038e0289eb001c7b344f3800e3222273c0071ebd135e0038f4e89ab001c7a844cd800e3d5a263c007191512d60038c8c895f001c7e344ad800e3ed2252c0071edd12760038f6c892b001c7b54493800e) (ReplayFast.packedGroup 6 0xa8ca6d93950e22049404787bb0d02225cbaf42a389d6460424595ed1c3e09b603e833a84c31b8c5e792311741096eb3698bb2c5656a4324813f2599096618a8321064a07943914221822e38a20e2c0b5070d070619483810dc60eec70b817b0e16086407b800712d1054e2a48aa8822f08841c382a50442490c70d865f0382054c1708e170ce6045c18b8c5b18ae3124cbb84070aa61d345d841178442574c1bd827f2b8a181423681c5022e0a7c29d8644822f054c1ee8df105c2385c6fc85531c36101c32f8df70e9a11d411095d306ae181423681c10fa23784b3d81171bd2107409b8a28838b088413f95c528be387c170860508da054c0e2906904b609642c5859d28a64e9471788b1053d096e170855b1c2d0716110827f28be387c30282e11c2e096c31982590a9a071212dc22104fe5714a2f8e1f2ba60d5c1708e170c0a11b42c5859d274a514c14f8e151c5e572c94c882284b3088413f86050c6609640e2c29f0e7a19120e0c22102a621f4ae9415385c2385c0a983dd04c211446f286050d4611b414f84db016a386c0e282e11c2e054c13086a3053e19cc0e085591cc1071672980570ce6398202bc71b04ce015a0e0c2e107ba054c1308de50d46181455f8e2f1c2a11b426d829f068618046118c27050609b470f81c10c661c4439c8cef0d5621840e2966123c6096c002978a84db054c13082e11c2e18141ee8de50d462afc71784ac84c30f746ef83db05c2385c351829f026a09840d58e1e84c30b8470b829f0c0a0b2c236425985c2385c236863309b60ff2110ce1902a719bc339849502a6071c1f5863504b20e0423182610ace19d470d824104c6088414181db1539098612c809504c1096629582cf012a09b41f58e2313b2180431a82b513f60a8c3d991e30c0a11b455f8e15074e0fd412c43a784da0fac71182cf012a27644fd87b323c61eec3fd82b51c2e0a8c0e3824104c6138c1d38e9f0c0a101c288846c874f098c041822125c223e454e863b0c7e2042167c26d07d6388c31a81c7043a02d470d8241059e098c4fd87bb0ff602cc70b82a3074e3a644898e92874f15341d342a39c2e0a8c70d43a7952a2c8c11083a6854714cc15143eb87d6386c2c086610a2916061f5852b816a386a1f5c03704da071c131865f0a2a0a7c75183eb059e02443dd87fb05c2359c70b42cf826a0a160598e1684db19cc1428e1b04da0b8470b8495059e18141318037028211b437c8e1501221eec3d987fb23c614442038e9f044250ec12c451185820a4c12c42cf9c2e386c31385330546050437c4285816a09b617082618cea0f740624153870e02d40a98261006e0b8470b826d0266386c04887bb0ff60ffc1b582cf1d2619cc2c0415384c20b8470b826d0266386c1ff836b07ba181433986a3157e107428881531405098632f867507ba0b8470b836b038e386c120808504c20ffc1428df10ce61074548852b05450a161ee8df7010a090417085250ce637e410e841d0509160632f8e9d0a4a087420e8e9f05461d3458a44ad88da0b2c14f42a39c3619bc32f85110546385c2568e970aa61602256ce1b0cde197c28882a307ba12b46f8874d0ba6385a256ce171c3619bc32f8511054612b4749874d0ba7154c10e8bb12da22902256c5111c3619bc32f862f0546385c12f85d3053e1564b6687bb0ff621dc6b38221095a1d343c085d5043a2f622e9c5111c3619bc31382a31c2e097c04787bb0f721fec3f08d670442050470a92b7095b09fc72d42a39d3e0b841ee8df91c2e0a0c81e82a30959160651596d11741144631383dd012a1a0455f8e170a220a0c0a98a208a670a0c37f452b812a385c092852b053e04d424a452b8d0218ac99c451183060a0c20e44c7abda387a256c27f1cc1015e2ac813500ae144224ac3dd1bbd124e94a94da87bb02b41c3425989b611ac12b825900460d5cbbd80a8876f4f8c796435d957e1954c3d4359844a089c85f418da836027a0a3c0953032135207dc01d02ca025604a80b301f6105a069c03131821edc95c87b323c604bc11393a125de1f2c07a80ef00160144a1a83dd1012034a07dc0fb016607f40c640fb81f602cc0c6801d0a5a051ca40844f0ce60f6cbeb803909ae13d4271812f3299063605980c3056602cc05c852d0ba60254059841712d6051a04ac0b3012a062605c852c812b02fc059809505c2062407d818d06b208fca27826704c612b40d5835c86b302cc04a81fd8cde104a0c6c095016619bc20980b3090a025403e80c3016619bc339821903120cdc2588b7f017e517c12082e101f6089c0a384ff15a22b5c3948441286e2b643b984f48313197c04ac5d3012a199405f80c3028e02cc34a8189025e235c24e849300624c243dd87b70fd21e7c95c818c8313030c05982b3017e02cc0c48031070d06262e98147012a1a5405f80b303fa0624334832883fb174c135808f0f6e4ae43dd879f0fd2025433280b3082606362e98095028e02cc0fe8669031907f604a85d3016605a6334822725de003402589a308ae16bc2ec85db0ade1b8c9cc8344812b174c05984110b92051c05985f7012a4b5cbeb84cc81f7030c2eb4095818602cc15985f70062051c059826b26124b643dd8717112e52d42b79399012a14ac24a86770aee124a04ac169028e09ac98487bb112e52d42b7844100fa))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c74b8e771bee1374221802f039e1534142409d855e163c988941505724e1a047c005038a0f74047809d04be09849828304813b0f7408b81c50166385c157931106ae0014035809d1be2379c6f78de90e3e4fd41ff8137034621a204ec0b31c2e001404e40a181ee2f22047c43500d60f7414f8e971cee37dc26e813900b2054a043c1c511a100160598191000a002428d87110a3a049424a81c51c56386c08b822b1c51001670b8191017a00141ee84db09e2385404781eb010e02840e88de9060e37b20e8ce17032202f40028e1f022e01640938a5301221ee43f081d12e3239da0e8ce17024e0742043c0871c3e10940e2811707ba379c736901f1cde016409385f708ea51e424b40a1800a02f40c88e1709b613c470a808f03d6021c2358e1f038a045c1ee867731765a5c2d78587130a4bac149822f024e0284715422f884a045c1ee8df51bee11d440941eb9c3e01ac0e2811707ba37c474a8e97024e0af433b8e92811f385c05e81c5083a001470f84f11c2a023c277806b03221d6c05e81c5080611ac08b83dd03d6056c11792eb014e07142018a6e845f13bc27684f128b25054a118321259a12fc5398a770a4e29c20f5c06b038a0f746f88e69206a41a474b81270e3208aa0c8c0bd00d6071408b83dd0c160abc350878b262213b427780b30cd219940f59459282a568470b84030cb20c8418f83112a7a171c25f86910dd22e7a05ec0051c3e00241ee8c1b017a148cabb851d0e760504b0181c1020a38ac0598e171c2a0ec40504105a7020eb4a3940bd80d638940a28e15024a001470f83dd014238acb828ddf022e5f3c71440a187ba377c08b8a5f084a5e64c9b408f822e0f741238df4800b045c7148005092a023c1428e151c3a01ac71281c51c36633cae64005892a023c004806b038a0f7470d8e251c2a02cc70b83b12b9a1eec3d987b90fd2478c3f08823256e0d5c71686770e6a0014117851a811f0f74278933d0442028405e808f1bbd02f600498952e6a41e460d8782811f02cc70b81410bea002405e88990f7a439c04740bdae2a186a050c009038a01f405e826b11b230ac05040bd801207141ee8c0f1bce0644050d7350f0641e2004c4950216122c00482771c3d00469b0883301060a5cbc48711054d002608b8e29001202f4bba400980d63894004806b00221124b8181170a5202cc2558e1701ee1a9c082400980d600442249703017a002428a80b30956385c07b80a1020b15444e04009851e1254085826b002211bc00484990936109c04182a50ade54dc30d84e9113238543de808f024a306c08242a582161254135806b00221124b8181c5022e0f749cc8445003600bcb3387b311fe385415282910aa212ac58f42a5a0f20022008ce21051e045c7148009054a387c5bf84990936042c24a80bd00d609ac1c3962b31e211c4100933b02820042152c4950216122c13bd5f1044100261ee82771bbd000e00180092f1909de13b82a3853e04d4147c2e11c2d09de0858277044209ac14f8e1700d6122c4c98e2484ef0a3c05e829f04ee387c085848b00d6045c1518e9527fe2184435883f0f7a27ec72e859905ae3a6ca4a8e848547042c135829f09160a8c04887b924224ffc03580b307750a8e147829f010601ac0048e250bee122c23a950c851f02f47154277886a127a0f7c4dd08ea17dc041842500720134bc697f10f7a20cc0488617087902f60e28e1b0442199405e98af092a09dc14782e11c2e02f413081ef05461be470a808f0f66214429b806b190e30ec16c8c4885471e2c14741ef851e0b8470b849504c21e2c008c06b0df2385404787bb0f661fa48f18e25000b533c008800503de389a147c48b092a09841708e170382264c71141c180d6389205ec49504c2122c26382e11c2e122c24a826100d60eec4c984690cd20bfc2308665017a070213bc49504c2122c2634261838a045c12f82610a5239b498282631cb9098612f81c504d609c4bd484f8848f01ac0e281171cda3a542b08ea082330fbc08c817c835f05c4403406b80d61252065c1bf2e0a0da4a39406b844201ac135810a813b027471140ab8bea621204ec135283101ae0358677012a07141ee80c51c5a042c03580951c2e199403e82212f820a7c275868104ea09642fa809d0f761ee444b87fb0fc2187438894db26724a540928067051d027604a8e170442045cae6808f1c2a049413b8b5480d701ac33481af013a088405588af1c3e025470b85570442045c06586ae835f02740358e8b038a399c04a8e170cd206bc748840704c1042e0e28e1a8157088404a8e17038a02aa04ec06b012a0f7404e806b04b601ac04a86810c0e19a42d184eb022e01f42ff82590a7e047c17b9295066603dca6d83c3039501ae0e28e1b1c56025470b82211c4e01ac37c855f0ade53b470f8e1502160a7c27591810442305c123410b812a385c1108af509c6238c70c848b2c3101ae1108e2715ea01ac13b87bb112e08842fb810b1c3109de04a8e172d9a023c14f8125308e0e1cc3c827702fd042e110861b2f5e15bc085406b812a385c110811705460a7c7b496cd0f76225c035822b296a63641d4856f0aea2b24085d3991c3d01ae04a8e17053e5b343dd8825112e3da411081c51d3a042c73b8e1f00d6255c1ff871f07365e5c72f821705e215bc9a242a38442) (ReplayFast.packedGroup 6 0xa7c0c185bd064a1c3c04784bd0bca1b62047c31f064e0c94a6d84eb0cee06cc11986250a86047c0bc90790665021ea478484809b4bcc29280870416017c04a867b087619bc27e9765009a00fcc1a8080810f10c404a83b2801f003c2e6800d0822021c296801d00020a042894087811e003404a808707da022400785cd0822024c28996690bee0aac186867d273210b491082c6812719d4047c00d012a021c1f68003011e144c339842d01e20cf2047c00d010e1044001800f09f608fc23c82e7011217dc13582ab246a023c1864071806201c2043c087012a024c35184fc8127003c04480870b9a02540b280c50cfa168c1638330810f021c0078411000600c404a8093090a01c426a409380fa08a2043c00f082213ac0018095012e021c049409780625c8c113826908621ea49ad4093811217342bf853480e30b7ca0e81fa801f01c40078095001a104400184130cde166407b80c503b2000404b850130560d6c10f897080e319ec209400f801a1044038800e810f026c20b4071856a19ec17482b6801f00342088003002a10bc2438375056e13ac01a800f00d717dc14d4015812a104433782c900f20312007c6a303ad0036006800f0a1a025405e82f8801b02740078087000601ac2968411001a01c4049801506060ecc0189675206a17342fb808305ae0f24029955d0b62138c0f697eb091d00560068071001e0254063804d000601ac2968087001e02740498431082200c4b3a80150bee020c27f80fd0716014caae85b109c61bec0f640c7812a02f6001855701e22662049d217013620f41e087bd012a55d421d4071813a02f404e800f00e20ef433d83c080e31044043800300d614b4018809d001e01c40499573026a1eec3dc889724226194a91857f091615bc04d80c706ea586480b40c7818e110422e40c78b32105a049c095009a10ec1b285990f0d01c620880870e2e17dc001806b012614b2006c411010e01ac29686b700d614b4043841115ea02740078087000601ac29680310822031cab987bb112e01c4006820f0ae601c406380312ae61ee490887b7257204d42ab819f26b64ddc0fa81cf2d220f5c10d8223009e13843d0407185a219dc172400d800601ac296800f013a031c043841103ea14b42fb82710062031cab987bb112e01c43f4800d06160c2410d81b9081249840e9400d8a5a031c09a800d07ae067a05ec0bd205e19ec1bf40bd8cfa19dc24340718e3a15f430f400d806255cc3dc87e10f6e4ae43dd87e9026a09c405e800d00e2088c204882d105620342ab819b01aa03a438984e12cc103a604195730f662c1409a827101d21234b2540e984e2020c22f84df0f3206ec0e488a10e3a5dc2063c0c7072e19f41e040c7812a111c33b8364801b00340638223065e074a063d637081102f619c80ed15c10276035800f013a135404a84e6813b0ad457d404d860602541aa4015a06a02541f8400f810e104400a806b0a5a17dc0019309010611d43de804d082e13fc0438411002a01ac296826b0bee000c98487bb112e186c2b780830f665394214800f085611d445197bb0f6e4ae426e97890fd21fec01892d90e2e1c4c38e92d7056a149404e810105ae58642418477080a08241b18158813b1664220848b1326113c01892d12d72087c3d28071057e20a419c829908150056208808700d614b400182b3013a020c2fb84dd0d76152405e8475018e1d3433d8015066e245412140c78cfa13d200ac08306820e441388577044a03a400a978d111d02f626e85250bee020c2cc82d70d7602f433e8388817b16643b283ab0a9613742fb80830d764ecc1c8409d882e11d426e85f7036d021e001806b0a5a00c420882c9013a02f407d810b018e045c1e88087025e070c24e4117882619cc2928227022e0f9c14181db0a9209bc371922b179d045e23a84dd036e17d4113847509ba00c42a493e317fa5f1441d8833107a1c4412f879f10a21ec431993a10ade22fc2ee86370995031e0858003082201ac29682c9013a02f407d841309ba149433981170506076c0d58241026e031c1438394826f0e2411f902e822f0b24339810b0006104404e80bd0826149419b945f1062090408b83450a92143a08bc74d018e11cc1128ada821719d416440fb817a0274001806b0a5a03ec085837500620fec09c8086821701ac29680bd01f60fec04e82c928be405c4b3867306fd03ee07d8673059103ee27a809d00d614b400180fb02161164112811707e650ac2bc8ab8822f027420880bd0e9a14943718219043a2f82085c54b09ba00c44a540fb813a0b2420880030a4a181413f81bf03b619d4a5482b3018f089c13740bd8cde0b2204ec2c901f6139a047c04707c616ca035c01d0291016611393a12696031a004c48b1319000e0018386800b5cd40a296bd0a160334a75874880070f746ef80051c4602741108003301e002470f805900d602443dc9211011e5cac72d408f844200240fb8e1e8007000cb82809d000a0a7c0048e1f044238ac248806b03de3892004c221011e042c04e8e2b04d6002422084430ade00bc0e6409d800a0a8a047c0032e0a0abc002800900d6071408b83dd0cca050a043c4dd0ab9000e0028117011e12547148e1d010e388c0e0871f0bee59d430e8003111d023e08b8e29000a002403581c5022e0f740478e1f013a)) (q (ReplayFast.packedGroup 6 0x4b8592f30592104c27a87170b4e5c6c371928117bd001e00a8003000e105c012852d028e0032012c01d0049001e00680950cee525c33d84f505920acc00384a4802b00340378014804b0b2403c866508210036006801109ce15240008435093e03fc5df401180020a82006c0010542105c006865f0022000c2738025090a014cb8988490f6200dc296806d0176113c9fb82b2806f0b242738025090a0044001971310823624984805e804b0b24008800302c6104c012852d00be00c498487bb0f6e1fa43cf92b902d1009600080e4802300040b9400d89ce105c00684332e165c0c02080010022104424282c90956525c2e1949108250046208854909ba0034b85800125e61b2c250848108fe10cc03c852d01060044092812f090a135c012811d10de055c34e401180f214b404185f7001a5c2c245843307b21212003d7c109a900060008665007e104c04092f3000601a401b8011011e001c29684e7090a650c26a4007807e4bcc001808f002258ecb81801101ee139c24284d50956154400389c0811f0624000866b090a0b24b8b82b2810300440008669282e13d405784e680d3197c00040378002197c01b803f27321634023844300022dfc03e8608806f00fc008800100d2527401b406980ba00640348445287250042df845280bb2dfc22a845731e216fc3044037800200fc58580110cd208642208443133a006422a8457239a16fca748037018a19ac00040378a5a19acbd1911f03c1000601f8037082213fc02e852d003a0a04000949d0b4a14c454f405d807e004401b843300ba03dc040800301e20224062867d05d626ca040c05d09a900de02e84d5006e017407b8003090a03c401f801109ce12acca1852d13625c0ca4e4037890a00fc008970b2e064bcc20880370b9a5a4ca4984e6806f00fc979856f0822104c2cc867b0b22113c16282c904ca01e42fb852d006e4b2cb33405d88220174242808f0102173401f801105ae113a047c0810b9a13fc0c181a5018600fc00881c7011e02fc19b80030482089457a80930b9a2b444b884cf09a60b245678ad70ce65c6a049c1ad239a4914276851c811f0174242408180ba00fc24280812b22104a040c03f00ba121403e849909360804209405d882201742d885cd0892030c0c1803f002213fc0d284e7056612ac11f8b2d0005017600884e709fe10440c181a5018600fc25580bf000616ec1598413043e1664227403f807e19d420b803f0176020201fc417056600fc02e80930592023c26a80bf0022000c20884e7007217dc98487b30106109423a881109b601aa047c03f00ba024c164808f09aa19942098575290e1722049c52d007e09f2047c2b3011e14b405c84fd07a609941f896c506a9023e159826b0591017601f84d5017e07f400e852d0566000c01f84d5044e5204227805d099a099c97d87bb0ff61424049403f807e105a040d6690a5900fe00884e70306154401f80f703fd00fe047852d0022139c01f82c90102135c33a82b30ac2024e33984f4810300fc164866f007e0b2420980810ade15e432f8279089d020601f82c9011e14b4a55878f0a8d00fe047852d0c2200fc20996690aea15fc9d1403f8126135c047852d00720044273867b0afe02343dd87b3114620fc04b8485095611bc94b95ed0f3a112c025848b089e16bc01f823b01025e7c11d85f30cee4ac4cb240978022139c9718cd72b4a19dc2d785f5082213d423a96428127023c296801109ce049c04984130cf619dc159856109e9024e30896690afe0e82047c0b70022139c0c180f7000e023c0bd84d702b62582047c01d059201e43c58410802313ac35084eb2302003c008807d1639004620b809500221352043d51b27290046008852d010e104c05b80158cf6199400a4087802214b400e82c9016e000c007921701e219ac41e82b30f624e82008c4eb00221a8420840118022121401c8087322a104c15993d90d460b22043c03909d619ec33782b300d60b22008c087000610d497198390022057425880c1024a0accad987bb0f72225c3f081290822023c3378677059213d4a79966b1412113a047c12509e602242759181012a104c42785c50ad25204a56869119ae113c1648bf70299021e01c84eb00de003cbe187a901e2584c0398077009612149678413044e017e33582b2803f14746a985228023021c00f970b0022082c02f80b7010214b401f80c1082e104c22794810565021e05f9834803f02fc00f404d8d4a1a44251401fb06a017c10580b70a5a0c4c00895fb063e0c6c193832525ca578405f80c1007e023c517848b063e0c4c19298390b824924a1c868f0d8e1b3c0ae8681024a17d400f86730c4e107c3ae930702f20444ba482e30a8a11641fd88f707e5007e29e943106ea411caab845c8023082c00884ff0cf6007c05f808e803f5c2c0088087017e02dc296843b070a10c2008c0112e160834108820b003e19ec04380b70a5a0c7c189866f0cee17942ef80bf081e10ec27e841f088e10c402683670bee00e496c95970e2224fa008c06f041a0844105801f053e021c2de848b0bbe4bcc05f866f0cf602dc296838b081e10ec27e843106ce00e40084087810e0c942de929503061794c1a8bc8811f017cc1a92e5093d021eb858417011e02dc29685bd010d023e0c1983500de0834108820b003e) (q (ReplayFast.packedGroup 6 0x16a403e80ff28ce5bccc5f86c10fa60d3c06984a1028611b4040872506c209340a981a71409020603680f7000604940aa811106d65d2412f8101013a29ac3538a871576020411587171ffd027604e810b13a61ddc4d6410b8ed21dc44d541018aca042c0b140ff800203ec0598441088a006401780a925e603dc056811b01fe04040a7411b800265c4080c16d28722f2207fc001088203ec059866f0b52017410e92f301ee000c4948565129d03ee00080ad0012110402e84990936039434086e100fa4cea017c00100ba029c017867701f64c1c13983f481f7000407d80ff01664bcc07b84412e0618341188bc881ff19dc220805d23a601f407f8313040e62fc2f940ff805e11042cc92f301fe01b418b823d0de103fe24d849902ca1ae207dc001088200bc24d84992c5663c4100402f8002024c22284410d36646c2d380a7005e006c2cc80b3015a017497986770cde5bb403e80fb28ce62fc36087d30b6a0d3c0a1846d04a2092cbe682e3078e053ccb889e081f703dc08080ff024a05545e4800100da5bb4149848b000650e423e9703062a0c941bb9437094262ec11e893f06c21b3c2d79069078e097c07d40ff800201b403e96ed0d36646c05380f700060dbc08d86cf0d8e2f24a1c837701fe092449f81530aca0cfa080c00101ee053ccb8837308da0ab41258251179211f4a1b810102a628120b9c06d205105ae036902682d301b4c4985b922d50596061851708d9058e4bf897712ea25bc293881f07bd056626784c915b9054e0369146828711fc9d284a080bb0004059805c82775afc00041219e723bb479f8f310aae03c41b6405d8cd20172047c973011e25da02ec66500ba5c6c220405d8276050c00086830242019c220805d0cbe3ef20a4c001088250e4b15413b800201b4090813b028662ec220962b0c9a50e41bb893e828f01b4189831f083d050e09092f308825c0c050413b80da1994979800301ee159409d939916d504ee036902f0cca4bcc0019399312504de2a8836c825f01b4535982b150e4c243db92b9025e4eb40788ffc826301b400180853126028c058412f80da29ac113812981e2400a090c1212c761e240044121812601f4402411fb19a047605787b882334e0400041178002029c07385390232097207dc0fb021623f408b87730ed21ddc5dd40fb80da0f1481780fb057d02c603680b0822f01b42a5855321ae4424774822b220d042e036902f20d2087c868913d13263c0a080c06d079619c41e640ff8002029cb5b40fd80da3af207dc7f50fe6362442980911e9664947a640ed80da434c1b38ee481d3156c0d040bf817e46fa072c4eb04e9038e17791ba81bf08cc07084ba81ab103400040d3862a5342064c7630e0a215a063c4dd13210316018856c8187126c4b640c1a2f644140998f38817f470416f91a4817303c480040b78a9e156c80040b58b3e164412040b186b2249204ec9cb13921dac4d44093800202b4004408f898225d2004c001012a023c0a79971001202c400180f7150e253a047c001001202540b881dd09ee029401f808f012d002600080930012026e02f80028013000404a80b71fba343405c809b1ff63ffc00480b51fed002604a8cb5197200c4292836701a6633480187b90cee484400485648137025405b8fff0002025405b8fdd1a1a02e404d80b5012a3fda04dc031012a0d9cc6687b70f724ae490893a120063fec33b900900131554cad88f500124012049c089012a05c427b80a50126026c04e408f8276023a05bc001012a02dc058800301e203dc000869502e226cc0bf827312c2063c4d3878d24dd02de0008095016203dc05b8002817b197c82f40b9800202e40588002817302e401c80952f7a10e441e87bd030e02ee0368ff68173025403780f701e2606405b8cdb19ba22f40369061204a588480980b91156141433b983a817300040bf875709ee05c40928c09023a4cb400380c9073e0e7420a832b125902de07880891a1a053c4a740af81e2037a052d87900010276000806706ba62ea04dc67700d1025e00098fd093e02c404a80f700062a1c4d7409381c6023e40a986e810303c40014079930e256c0c7898080db02d400040698002019c27b987b08da615c0bf40638002149427f86a3016a005600a803f00be000c04a803509d640148038ff700d63ae202fc0b10001010600084eb00ce018c052867f260e15043ab81b3092500fe0568000806f13ac99c815d0e6a09d200ac0150f12007632f8001003a009405a90d9030e1edc41b80b10006443c90b8665221900960598000803b0004056800101663baa00ad059012a3ffa008d3a530ed003e13588c2801b17ac2f29498800f04840c2816b032606544af40018022001c00680950002000c00786690cd6197c00a841309aa0b2427a82b30e2e156420386d5089e0eac07b80f1026100560068001001e197c33586690006001c04a841309aa0b2427a82b3082e164c90b97c1099a20e4296925724224e1426b4001801a025426a8001003a14b432f867500fa003400a8025096a181411b94ab082d00962b792f3000e104c20b8579037a113a000c007001a0254000867d0cd2104c26a82c90566104400a80790a5a09aca76855f05f6105a000c001000e003404a841309aa0b2427a84170aea1c5c2ac8865002b04d42524001800e) (ReplayFast.packedGroup 6 0x77c09b40918062060c9ad87a90f4e362441f9573233a038cca191af0d2a42c44fd809104be08b205ac05f26b6000a058c05f00064c243db92b926b60172019c0b1001216442cc805d00be000c2b7803301e22d7c80c805f000600242b780330162003c05c805d01e22d7ca6e8599202206dc80d406d80da02d200ac06d0029010603680408003096c000411380da044a065c0cb000106be0d78000845f01b4975422d846a0002082c105000104f609e8000845301b493f422380da1192087c06d021d01560368054814701b4051422195da000210fd87b0001086e4c28000843317ec00042118b060002107c239000108360368a6a841351cc0004201aa7a00020ffc2b1000107f60368946820701b408141f780da23620f7c06d080507b6b82800083d701b41d241e780da0aea0f0c06d07250776036828882ff05fc00041dba70e00020ecc06d06ed075e5a7800083a701b45bc406580ca00020e8c1dd0001073e03696a8839b01b480f41c980da40ba0e3c06d05a90716c5d800082eb05d400041c3ac5600020e0cda9000105be0b78000837b4b3400041bba2de00020dcc06d273906de8f68000836b4e2c00041b3a60a00020d6c06d2be506ae9898000834b01b495041a380da19fa054c0a900010686036916a833f01b48ae419b80da43620cac06d2121064e0369162832301b4785418980da40920c2c06d21ad0606036902082f701b46654179855200020bbc2af000105c6036841c82db01b420f416580da457a0b1c06d05210586156800082bf01b48a9415980da43520a4c06d2045050e0368244827f01b411e405b80b6000209bc06d048104c60369128825301b4805411b82e20002088c1770001029e0538000821701b4786410180da3c4a07fc06d1e1103ee0368ee0818701b4787406780ce0002019c001001200cc2ef98ba806702e427f80930012165405c84ff0b2219dc21b805d0aae02c402f80030186087c019803f069219942f585ed043a24aa079c00301e2060c07b8970818700fc2cc8eba817300fc2cc805d0306017c00180b9018603c433b80f7117a3c0a061c0f3017200fc762805d00be000c07886650162099433b80090ade017c00180b1043e03ec019803f0b2a161402e82c3080e32146418f4d274a11b4061933b0886564400d8f35091212a40fd40fb80661fd43fb87e5288503ce05c803f0012164476540b98172017c004859100ba060c35380f70b3219dc07988bd228503ce02f80090b2201740c186a7000600c4058856f043e098c97d87bb28ca1eda062d135328644fa05cc0010162166402e805f000600242b793090f6e4ae405c91ed01e200c45af977c817302c402f8003001215bc007859900ba060c55d8b5f203502ce03680c529ba4552058c06d01e601b40048591205601b401f8ebd00da17dc004856f0b3202b43dd88972f6e186a056c06d2b12402a02ec00101660172047c06d20550176000805f000601740568eb8805f130c35f85ad011e05640178ade80bb0004059809d00120d9c02e80b10172445411380c980da01bc07b982b13064e744b840b980da027405880090b3e624c03780b506ce106400440b18012164402e809d0b3243342b7982b16bd017604e80090ade003c058805d219e2aec5af405d81623fd4000805d23da027498487b72572087c9d68ffc80bb02c404e93090f6e4ae41b380090ade624c9d6805d02be431202ec0090ade017480b812916bd02c62cc80b1013a4c243db92b90c2200c404480bf017204bcb1c90fa817f00040238c872c565ad40b040b9a6121eec3cf889706ce00242b7944f15fa089c31085dd0eea19a488040b1801215bc04e800f06ce445ca27805d21fd0276000806d01663fda042c06d20590206b52800080bb0004b158031001215bc04687bb243a225c149861b259a17d409f40098012122c220402f898a2b8a004c441001200bc275918104d900be000806d001202cc97980f7005e02b402e80030102321c19b98bb0882052409e98f12cca0c841928393019215a40a0816501620274543808512e102c603682cd017225c204ec003013a03c42a88953026225da04ec0b11fba27540969003200e3fe47fa87910d310206000800901664bcc07b802f015a01740018081013a413c7fe855105b502760368031013a028405f902d00e2459205fc031013a02840fd87a7107e1ea46c4966702ce21b405f40a180da443486c97ad2221027603693f120063fdcbd69006810301b407b80031d7a2a1c75c80811e6204dc79f4081a6ba1e9c41f808103aa3cba040d71305be3d0a004c00101664bcc07b802f015a0174001800901fe02045438eb9020226ca040c00100da02b400480ff005e02cc979800300620204c61809d1fee06047fe408180024bcc0018031015a002407f802f0166017407d8101010202841139002820301b42a881e70aae113207dd39900024bcc0018031015a002407f802f016603ec05880a081ff00bc02e8337045a110207dc00125e6000c07880b3133100be33b802e814302041b380910f6e4ae49d690f9036a43da04ec13530964fc4826408180da435c0da90d8805f00042208445003200bc05480fb2cca4bcc059808101421b6cc5f830f01a6030c0a040818002017407d821d088a006401780a901664bcc220848b0b3202b4c8d869b0cde)))) (q (q (ReplayFast.packedGroup 6 0x1eca0c4d109220606dcb8990f6830b20fcb898ffc830300e4041842500d611d4a774017802e35020aec025029a0d9c0ae417d813600fc012803d1d7202741b381870f6e4ae4801817b80be02fc9778293009602a20bac17514f2149c53d41758a5e0bd45e2416b80fa019432c831f0b8d057e275853e82bb57b40a64159b07e22aa0a6c0251d71052617683c304a9050e302970d04ba0a0c10d4097812e009a09fc4f7023617fc33b81e52a324d9c0dd413da836061a031c063012500261b38008826f0c3c18c816c8263443cbc790fc81d7138c095953b013500f6075803d12c2063c4d940eb81d600f40cb818b14f504a60498078823344740db910081934eb487440a58bd2082c1a98102811f2c54588876d161901e60c1809b00f203c404d8005093e63f403789bc80f3155c2a88f3680835c8cc2140278136045c27b811b25ee074434a809500820324091808f260e01bc543801b0042009c13981bb0eba1a04052821f023201e4397933a80f31a8c340930704e60014a6d804d08ce092cc9981530f1a01e208cc0951d710106049811702361a5498395190d021a8c12880a90cee010208bc093012a045c08c831d096605341f041178126025408b812909d614fc09b81e2822f024c275853f022e1b6409881370f0a1ad209bc68109d614fc38286a10e620df2098c0950253053499c4119812613ac99e86810c161a8c0948005013602540988677023231d46398c7d190202d463d41318d02182c35184eb23020ccc25d80670442068c369807d2a9904a604984eb0d020254187933d0233053417b4117812a0456037809a822703c44a640f7869a65b2064c11b0191025e0028695012e051401b40e7837e09ec05380e704aa4a44107835f096205f2037c06f01ed040e037814281ff01bc09f405b80de04da001c05b000503f6235862481f709ac593405980b2011a01bc005006d03ce235811681c7141402340d7800a0572067c6df0421032604a98e6817f48740234045808a011a00ac4ff002902f602f935a800306dc00040b589b2011a059d175005d02c6a668046815b4e8402340a380be5a22048c05f23f5023e27b81ae811b05e4c0f406982ee4dba02fc227008d012608c839f041100b603384570b7a070c012803f16fe001402480a932ee0f3c016849e809308a4bff81752cc900b602f81c308fa019c22b85b70b7a4b3c00286770a32145c49d962f00fa2cec2ef81f3005a017c0128067000a01240a68069022a2a0a016c51900ce051402480cf005a093c12981bd105e0f1a042c0891156071a039d82b150e09ac457807181e23fea036c09d008e00fc017866f3032030a00ac02f0a4a005202ad225014e21ea023c09d00ba0154012806f01e204cc0e6804701ee028cc2388bd0391011e02a803f008d017601f80fc80ab00fc07e802f295a023c2e6802f013a03c4a5595b30f6e4ae49ad85d50ce607242ad8bcf15ca26ca023c0550311004e0198067259e00bc00981eb026100ce0198025007e00bc01a8047032203fcc3880fa808f00cc0498033004a00bc023805d030a5e3c0cd405d805e00d4c0c93f1033d011e0198025005e057c0ac8491016500ce0a4809d005e014c9bc802f013a00fc01a8d89106a03f4ad99361024a122c9ca93f102d500be002818080231f849ac4009806a4becaf687b30f6e20fc95c93b4800b00fc00280fd00be00cc0018009312604dc079805c8013017402f818301ee002401785ef00be00cc0f0805d000603c400893a10f5e1e7c11380470ade17642d781c5145e110a017c01100be000c02e80f1044e25c2008c03f00663b24002c00500ba017c00180310306002400885a10b1a167c017822700fa05ec047808d0292014c106807329ba01c4ca187a903120214463816b25661824036408d811a0042036c46d0bea01740c1805f01ee000c002802f044e0044023803329b6044c508873503ed00be00480110b3e017402f800300660234018817320d6184c82840118066001402f80033126004411281288023017c0018033000a624c0b9400580ba017c00196ab00da00440178005011d023601980bf02790016008807d00ba017c0018031006600240568223011a022c2c6825f02f6049405181b306c655949ca813d000900be008805d00be000c018802f2ae60622036c05d00be000c008800900da060c07b820d12e100be3db805d257202d2008c02f0122017402f8003006200cc004801126b61ea46c4966720d500462c4859b19c6339c008402f812213fc019805d0306017c001800901ee02c4017848b087e126405e982b26b61eb44b880c910be07f409b81e9037217bc1318a5304ce0b742c6898f020626d4b5e833501ae26da05ec18301ee02f4001402f80ba060c02f80f70006002401780bd80da595a017c0bd00ba017c019800901c6077c2f7802e83bf060cb2040e380660024071899d096e12e403381c5064a039c054856302ee1712071c047088502f6058805d0306017c001982b012200c49ca8125289a01da05cc4eb10fd024604881c300ce017402f800301e202e2048c09100ba017c001803101c602f448b904c817b00c49b497ad0f523624ab980bc81c7017402f80030066416ca6e9050812302c402e805f000600cc0c1982b0122019c0e180b980ba060c02f80f70066002404992c312e2) (q (ReplayFast.packedGroup 6 0x4112006c025000a3fec0128037004a00740068025013a5c8c0679007036e400a006c025001a007601f8eb8801b009404d803500160494045801d030a1eca005c00d09e2007c028800b005a611c28e81f72e4d00b6006814109e200f428f851d00fe1ad40669078801b009404d806f0142003401680f1117a3fca016c00d004a026c0378051024e1742006c03d007e00340428067015605dc30581ed005902ae005809d00a2009400f80cf200d028604d86770cd2028402381728143007c028800b013609ac5fc95ed0f761edc2458897106e148c90b87112bba41b2042c01f00a2002c01f8025013600cc1358bf90f761edc3dc889725721f8404295ed0cd2122c9ca85230e22577455d90072c264a1c8d3935921550216028801f0016026c0198bf90f721f843db92b9007e009401e804d010a014cb09812f0cca5ba406d4085b08a3ff4b188032809b1594b099056805b0454054401f803e070c06b802c806f00f4802402d813600f4012982b00de007c02881c3129e4b0cc12979b20f241fa00fc09b0066002c01a8025007a007c029802d0f5260f2016c00b00a2026c01a8025007a362441a81870872122c9ca93f120c9007e01e9052801b01440058005004a026c01e800d003e4ce428f852309da13c4245802d0386473496194392cca05f4af68085006e0d9c09380fb03cd00de04e8047024e0652016c01f0a46122c99c8051001602acaf6401f801a0144005803f0e22007c0e9873b02ee1a8408296012c05007e04d805b007a058c0a996110f76225c55381691525003601f807d000a009401e80f3005a4e54290851d0a4613b427880a1006e003400f86ab02c6054c35e81ca801b02cc006804c816716dc0e2404d81e600b428e80b90db100de04d803d062e03fcbf9402d80a2002c24595ed0cee1994028803f00fa001401e825f02a62f6c02680370156070ca1c847d24920c54b5e86cf005902ae012809b007a00cc1b3826b04c60312050c325064e0c4c18f817901a9021e04d80f10ab615448348677013600f47a080451e7d01fe99e807d000a14745ed951e80a3009404d806f00a200fc75c80f103aa3b1a038c3f724be06aa028c00b007e021c013400b807e002c0288071006e009a038c03f000a002c012809b1d7203c4792855105390146012809b007e002c75c80f1007a001479481770c161a843c5868109b613bc76a8f2502b61544a3e8f210cca06f47938a8901a6032c02f80a101fe285421089788017001402880ab0c161e2c340800b024e01c484e400b8156182c340878b005e002c02884070eca001404d80b30276199403f40b3804a002c3b280ab0f16182c34080b3005e0144203809b01b2073c08940d983e227ba059c17103b20124cb0802303b502ae00587650156035c07240ab800a410c038c0510016026c018802f000a00f403880ab2612411a055c051001600bc002809b007a1eec3dc87fb0fc202ac09980f132865eac0ab80b32142426413580d9052606f2059d2ed206102ae0179631013501c6093980b256d01460128015800a3fea005c09b006200fc0028025007a01c407690f1001613c40a080ab0a3d002e01f8005004a01c4076809b25f61edc95c90f500623f7400590ed09d64ce406b875501ee1c4400a400b8136009400292fb0f6e4ae43d991e30f761fec87a8d2d1a5200bc274867721de017c05692ef057e0b0c07780f502f6002c02883d5101a055c086882d020e0dc42054071807e009400280b32512026c038806f129d02ce04d8025000a01c4037803f00fa00f42788141022e4cf428e8bdb2a3e03343929079049a02cc4a44117800a04cc8259847206104562369415045d03de012800501361a0401b80d702be194c2298ffb03f640fa043c03f004a3ae40438681006e035c0af865308a63b0a043c09b006a07ec9f887a9106a021c7634015807e045c0028025007a005403189e921e608ac87840db800a009404d803d30562aec7fd80cf83020072051c0f1013501fe01798cd0f761ee43fd87e10586017c8ca918d256e427a01ec65f00fa19cc067803d09d6039412c9181252a0a3201ec0cf007a1b84b81887f051900f6339866f007a1bbc32f821d0136009403f80f71792028606d996c80ff1bbc8348bc932da076403f403d8cbe19cc10e809b0086028c067866f004a00c418a84bd0c0a050406980f301ee0b4c01e80a121f103de0ba8bd305ea29fa079c0250229033e339865f038a1b9c0e1866f2d2e001401286050d46192c0a180cf01ee03cc66b84ed0b0e1c040b88645049212e48e686310d2224fc18a817d060241a481e90f50aa20de2051c0a3013503de32f84232dda1342051c66f0146030c3398f49029a101c012814d01e2156c5d089b303b203da051c025029a017c051864b0ce6197cb4b81c50386033c07981710c8a016c10a40a3814600d4096c0051d81028e7618ec90cbe028c76640fd8ad6050a01cc207020500760318025003a443c01c819b06ce5e7c3c84039804a007488780391fba40d409686452192173c337910c8073066c1b38d3709e2050407e97be803b0074012819b06ce34dc01c808300fa4444bb298010bee43248868893013615bc97d95ed25b201ac3d9848b0e2211ac26d85232f1243e40d481c50cee4e942f29069043a1b4449f82fd0349060601281870302) (ReplayFast.packedGroup 6 0x12e40e1403d801600fc012814f32e2288a014c765005100ee00580010eca1a7a014c22932ee02a2010c00b008e01b40b2400780021d9437e951907ea4cac00586dd00021d9493d925106420c640dd802300ce1bf41fa9519000e008412e846b01bd008639c862b06861aaa003c7650002494418f927b03761b7419083190622008c0da400380021d94003927b24a206ec18f831101fe000a003c0250136016c3378006803f06749d6401980166334b08812500aa0262003c00706a60d4418a809b00b6179c0058765000203840e28a8a800f026c00380ff040a082c103800b064e0c7c18d8065007e001400087110eca052400f825f05060eb4070937504ba1af42fa81c50066288c01084071d72140c00c92d90236441c098904680432e9c4a18ba0803f002c0008327063e0c6c0328149007e1d940eb968f04ae5e842fa85b5038a00cc5118019080e02840474019801600fc00280010e223ae41b3850325b242c2003c7650696001c0a380ff0135001e00083a307720d2c2e480ff040a081c12a4001804a1d94000801f028e05c4003834b03b204dc04d80cd01fd00460ab81aa800300ec01f80110136001401080191e5200d4003821700023ccc02997dc8043026c00080330042101c0088559005100ee008809b0042000406e80328043026c0008033007e00940028007042e3ae41b392fb0f6e4ae406480110002009404d803f1d7204f401940118016026c0008033007e0094003821700223ae41b3944b21ed000604d80070eca019c010893f000200e610e81bb0155008605281c48023026c01984070032026c03e80070eca00445d08ba50dba1dcc5d183530be200e40d1800d00ca0e0c2ff40198136001c3b2866f0cbe0044055800d863e0c440814007804a026c005803b007a24fc3b28005007e01c4328960b009202aca8c83210622044411081bb265665b401080190046084c12a84d104ba068c1be800d0be612ec03b8061000e09ec0a840498eca01c401f865f0002129c34a80770066101c5cf403d80d600ec3b2803d0ec2016201ec03d0eca05c40ed80230091016605b893c807b00ec02c83e90eca00f404087690ee62f82040cbdf0eda2f8a02ccbd1179e1d9c5e9876507d200f61c1876503c900ee0058765004a00fca33806b016e0344069803d0102051c1a780a332ee0f9437598bf015206f499586930d5a1afc0108023096e172c12e8255036211ac02c8a0f148228cc51d89f3147e285c51c8a310de611ec31e803a81031d9403580d101a6004201ec76500d603440699467007e026c3058177019e076c040865f015e00f406540d3a4be06acad540d1804a01ac3b280d107ee0042068c34f0451033e3b2802501460042066c1bf04f606d2065c16101520fe4011835f02c6095a038c07104390316005809b006602740db855902c902e60ff8383015102be100834f0db61994442869102d500460578ba500222e9a057c0af17a21dc45f140af8ed60a52055c41b04e61d72051c34f02d902860058efb026a04ac76d82651da1022e1dc8170810f002c05b8765206a43b438d8491175e48a45d4408580160e3c81a407f801600143b281dd03de1004870849102b901de005800500c63ae42818fdd21d6567c04c873280df002c34686970e7d01ae005809280b3002c09280d08097002ccb8403d80ce029493194c8803f0c5c191816c80231da45d0400d827e05fa005c025013601bc00680f1117a002c025814b00223b3c04d801f0016012c0a28077001a01640088035024a009401e95b30f6e1ee48398ff325721f849ac804d20d206dc275806b20e9012e006809b00b2004400f800b024a07bc078807f115656cc24587b70f724ae43f096e92c624c840cc804b20d2055c34094db01524c1c341865707e901fe006801f007e009c043800d0022043a03bc00d002201dc03f803f010a3d242ad810e810b003404d8059002201fc00f800b024a021203fc00d0136007c005812500fe03c4071407f801a026c02c8011003e002c092803d01e202b401f80450f5a02bc7a540778136016400f800b024a0014012803d0296022c02f807300ee011403f87a88117002c0a5800d01360164008801f024a3b24042d5b30f7202bc837405981360094106806f0022072445e800c80a307bc0e6803f0392011c01980f101d21f746c495b3004e030c08581b7043a193c080401181360044023867702e5004604d801f00a200fc006800b024a001433b8085008a01640a28735035a3b247f6848b2b66536c3dc801120c50166006809b003e021402880450cee01641ff903680b3007c006809b0016049404595b30f721f84042826b00b219dc02880452642418a045c09b003e021402880450cee00fc76440858cee026c028803f003e002c092803d00fe1ea4056906a80ff3624ad98eca80b3007c04d800b024a22ac24580350d02536c2fa871125a50146051800c803f007c005800500a2052c7604051801a026c00f800b024a001401e8051007e3ca40f780f1005e00140138f171e5a3c9402c80e90e323c9c3f187db10ee20fc34597131e5606dc7904051801a026c078801f005e001401e8037007e3c5c1ff80590cee3c9a01bc005208d007e002803d003e411a016c26b15f9007e017809b26121ee43f087b7257200340058125000a58c405e904b0cee))) (q (ReplayFast.packedGroup 6 0x43d201cc005230500de0058005230900c6002800b0002462a015c0051da900a60058164804f0014877402380060b02010c0010016468200fc00b000244f200ec0051e4d006e00280011e5900660058f38802f004c00b801300da00940c68025000600140fa8ffa802f0004005867320c1004e0058017006e05640094017804a004c00598432009004e01f8013001601e40a640138016001401f8f29029a3cec04b80eb1db5003e0058f23008a3cea001c013007e000c0078015801604a2007c00b001e0014820809b0062005c00180152ae5005e00780052089003e0058003001e005cc0c905a802f00fc764800f807e000c04d800f003219cc00b40198016026c023803f000600140c18019008201cc07140198ce6003a00bc1831d962a1c02240158f6e4ae405e40138cee003a008c0011d9d003e000800f007e3b3a007c00b0002003c0058001001a000ca929060801f024c834400d800200148254003804a007400a800b013602ec1b396110f6620fc0318003001a003c09e8188801f0d9cb0887b7106e1eec44b87b300c61094041836b002217dc00795dd0af615c49f1800b000234cc69a910308ea00ac272881080230004005813d221619cc883400d8016026c05d83672c221edc41b8011001a000405d83672c221edc95c87bb0f3e00c4001836b2fa6017c05f80ad002e57b403a83d50672013c205882d04065dfa008c001001602ec04d83672c221edc41b8011242e4f8c88591070cba4422008c00b001b4f8c88240038176000c0058001000a43d48858491007e0572001c09b0016001400186730cd219dc006910721d6442405a9104801b000c00283d3001a43c487998d911321ef497d801c801b0f4c6028007807e0532001c09b0016001486f90e1007e04f477140018eca000c0098089000207bc012807f013900060058013011200043b280030e8a026c01281710d06499c006800700da006c3dd8825002240d409c82672d0a0d5c00c805709b611b40aa834680331d940018007001a00440128171000a021a008c00700361ee490880130002000c01287111182202c7fc4007801600640068003004a026c0098007206a440c099811d02cd001e005800100061d943a2866f0016006400180010026026c012800701121c44882917b0182099c0b387bb0f72209443b87e107321a2c4798357002246da00cc00b001a000c3b280010e8a00940b8809b006600840cf80670cb6008c3278192801b002c3b28003004a05c404d80130032007c604800d00a200ba00fc00b000a018c875400d8016006404d8013000630240069033023d006e0058013013600043b280030e8a01b40188025000a022497d9573013e03b200cc00b0026026c000876500061d140368019146a5ae200cc00b001a000400187650e8a001c084400d801600043b2800307b61d12003c0070016000c3b280010136011c0098031004a0014044871103ba07bc2008063206a021487084dd001a5982003c0030eca026c012817100be2b0c0058003004a1d9400087450d06026c2e6805b0e861af40b8865f0c62001c49740138016000c012803f1d72009c03c400d8016069a001c00304f6002c006800300021d9400986c90031004e005801f0026003400180010eca569c1b181bf03da16d40fc801b004600f422d929106c211ac0538122804700043b2927b0376494200fc00b001a000c00087650d8a00661b1873e8027002c006803b0eca000403780e100060ed41dc800500fa00940a381d900260064107838c8033569c0f980f90151004e00083a30772000c0539322801b000c00089350cde00343168000801b000c145865f000e000439c8765126224ba003c09b00fa00043b286dd24f6494401c800d05e64cca001c0030cbe000c332800b0eca001400085ab0006001c00980250136016cc49801f00320f0c4fa89ef080e254200cc0010006007c0058019000e000c000876500d21c0c1d785b51445006600181770031004e04d8033002606dc010401f87720e8c034401980061d9400085ff0172008c0824013801600fc04d80010e2200cc02380c5002606dc80b81a102ca030c1389770800f002c0008007075a0efc3b28025011600fc03e800301360dac32f8665003216a4037805b0d7a04140bb860b011a1a840d58023017265c492c98c302de017c023832d14162b445678507155d001e01f80250006001c0344019801600043b2865f086d001e1b0804a8007026c01480030cde0082001c049000200a40018007004a0014035805500b2007c20382c30fea362400c800b0006001c024806b0052000402a8059003e00fc03c401f801600fc01280051d72007c3a690cf221243cc04f87b70cde20dca15911680b318c454e401f8016009401f8eb9000a440c86490ed003e487c87c8293038a19bc07e4055807e009403d800b009200a40018007007e01ac02a807900021c4413180591086002c89b899109b6192a02cc00b0aa6156489b405580d60004388805904c601542a9914080b3002c01f812880ab002c1319141018e44ea024c0290cde624c01040298eca068c0058003000e01ac0248765000a00042d584370d7a17cc014803b0eca00942e5814700a900a601280670052015605b876e80530094014404980161d9400280010b5610dc35e85f30076038418a83130b96) (q (ReplayFast.packedGroup 4 0x2652004c00f00121f746c493090fbe4ae441a800b007e00149f180bd0039002e00780090fba36249848835000a00fc33b8068801300240028063007e001433b859700350026005803f000a015c09580088017018c0024009801e002c07880971db201140154005807e00240078611002600640a680f10009004e0098009008e00a2009c0130012003c001826b00ca57b2004c677007e0094004805b001e017c010804b009e02cc984826b038a070c3dd87b90b7a1fec3f080590046007c14981bd00e2015409980f100c1004e01f8031005e003c0288003002d002600980090029005e33b80368013003c00484490066005c01f805300d60104a149308802f0094009804b0cee0122004c03f002e0094224803308de00b4004814c805b656400bc013002b00dc33b803080271124019800f0006004c01f80508027014c058800f8026005c021801500860532002c005001d000e001802c80030004026407380020462005c00b00f101c603e80e680df002c090406d800241a2034c001000a0eda033c001095d0196005983a80c7000c0fa40618006086202fc0010391016e00581c080b3000cb5c405780064eaa02ac0012079014600580051e45013e00580011e79012e000800b2215012600591048083002c79b403d800a463201dc0050002) (ReplayFast.packedGroup 3 0x4d80070066003c00293090f6e002401292b900060002004c00300190016001803f0021000e0358677000e00cc00780050012000c98480392e1e00f2004c005007e04b2002c677000a4f8c41e87b10922002401a8025000e002c04880bd007e3b9a005c009004a001c01f806e8013001c019800512d6003a003c005000e0274031805d000f00140078009000e00fc0058eb90cee019c01d400b800e00fc04a86770015001e01f800700120094002800f1d7225ac01340078012003c001800680170024224806d004a00140078eb9007601cc0419309084a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37003 : (runProg 6 (evenMask 217) (s37003,get4 s37003 0) p37003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h72 h74 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R (R Z7197 u10 10) u74 74),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z5090,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1621,Z5862,Z1621,Z1621⟩,⟨(R u101 Z2732 101),Z6734,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z191 u100 100),Z3786,Z7308,(R Z191 u100 100)⟩,⟨(R u85 Z1129 85),(R Z5292 u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2100 121),Z6094,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),Z6850,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z621,(R (R Z4332 u36 36) u100 100),Z7460,Z621⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨Z2332,Z6240,Z2332,Z2332⟩,⟨(R u121 Z3137 121),Z6956,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z775,Z4955,Z7730,Z775⟩,⟨Z1511,Z5661,Z1511,Z1511⟩,⟨Z2563,Z6494,Z2563,Z2563⟩,⟨(R Z3289 u56 56),Z7073,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3599,(R (R Z7228 u10 10) u74 74),(R u65 Z25 65)⟩,⟨Z1002,(R (R Z5138 u36 36) u100 100),Z1002,Z1002⟩,⟨Z1658,Z5973,Z1658,Z1658⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6755 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3823,Z7359,(R Z324 u8 8)⟩,⟨(R u85 Z1175 85),Z5329,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6153,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),Z6882,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4560 u36 36) u100 100),Z7502,(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),(R Z5491 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u102 102),Z6304,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3181,Z6992,Z3181,Z3181⟩⟩,⟨⟨(R Z803 u8 8),Z4997,Z7786,(R Z803 u8 8)⟩,⟨Z1529,(R (R (R Z5710 u36 36) u100 100) u112 112),Z1529,Z1529⟩,⟨Z2587,Z6562,Z2587,Z2587⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R (R Z7251 u10 10) u74 74),(R u65 Z65 65)⟩,⟨Z1038,(R Z5177 u112 112),Z1038,Z1038⟩,⟨(R (R Z1759 u100 100) u102 102),Z6007,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2827 u56 56),Z6779,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3873,Z7400,(R u104 (R u72 Z398 72) 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5361,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2224 44),(R (R Z6179 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2975 121),(R (R Z6907 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z705,Z4728,Z7559,Z705⟩,⟨(R u27 Z1404 27),Z5526,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2430 u103 103) u112 112),Z6337,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3206,Z7028,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z866 65),(R Z5029 u112 112),Z7846,(R u65 Z866 65)⟩,⟨Z1545,(R (R Z5758 u36 36) u100 100),Z1545,Z1545⟩,⟨Z2639,Z6666,Z2639,Z2639⟩,⟨Z3384,Z7139,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R (R Z7282 u10 10) u74 74),(R u65 Z118 65)⟩,⟨Z1106,Z5241,Z1106,Z1106⟩,⟨(R u37 Z1883 37),(R (R Z6034 u10 10) u74 74),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2889 120),Z6805,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4096 u112 112),Z7438,(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5387,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),(R (R Z6217 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6934,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z733,(R (R Z4927 u36 36) u100 100),Z7675,Z733⟩,⟨(R u85 Z1481 85),Z5587,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2499 57),Z6390,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3262,(R (R Z7049 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨Z918,Z5065,Z918,Z918⟩,⟨(R u27 Z1570 27),(R (R Z5787 u36 36) u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2675,Z6715,Z2675,Z2675⟩,⟨Z3472,(R (R Z7176 u10 10) u74 74),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R (R Z7201 u10 10) u74 74),(R u1 Z7 1)⟩,⟨(R u91 Z970 91),Z5100,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1628,Z5894,Z1628,Z1628⟩,⟨(R u101 Z2740 101),Z6742,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z247,Z3794,Z7317,Z247⟩,⟨Z1138,Z5300,Z1138,Z1138⟩,⟨Z2112,(R (R Z6102 u10 10) u74 74),Z2112,Z2112⟩,⟨(R u57 Z2927 57),Z6869,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z642,(R Z4396 u112 112),Z7477,Z642⟩,⟨(R u27 Z1364 27),Z5443,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2345,Z6251,Z2345,Z2345⟩,⟨(R u121 Z3144 121),Z6973,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z781,Z4963,Z7757,Z781⟩,⟨Z1515,(R (R Z5671 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2573,Z6512,Z2573,Z2573⟩,⟨(R u120 Z3295 120),Z7080,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R (R Z7234 u10 10) u74 74),(R u65 Z32 65)⟩,⟨Z1011,Z5147,Z1011,Z1011⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5982,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2784,(R (R Z6761 u10 10) u74 74),Z2784,Z2784⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3833,Z7366,(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1186 85),Z5338,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2170,Z6165,Z2170,Z2170⟩,⟨(R u121 Z2944 121),Z6889,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,(R (R Z4584 u36 36) u100 100),Z7509,Z674⟩,⟨(R u91 Z1392 91),Z5498,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,Z6309,Z2389,Z2389⟩,⟨Z3192,Z6998,Z3192,Z3192⟩⟩,⟨⟨Z809,(R Z5005 u112 112),Z7791,Z809⟩,⟨Z1533,(R Z5718 u112 112),Z1533,Z1533⟩,⟨Z2591,Z6580,Z2591,Z2591⟩,⟨Z3352,Z7114,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3651,(R (R Z7255 u10 10) u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1070 85),Z5185,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R u120 Z2833 120),Z6787,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3880,Z7406,(R u65 Z443 65)⟩,⟨(R u72 Z1233 72),Z5370,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2230 44),(R (R Z6187 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2979 121),(R (R Z6913 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,Z4906,Z7641,Z713⟩,⟨(R u91 Z1424 91),Z5537,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),Z6345,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3210,Z7033,Z3210,Z3210⟩⟩,⟨⟨Z887,(R Z5040 u112 112),Z7852,Z887⟩,⟨Z1549,(R (R Z5765 u36 36) u100 100),Z1549,Z1549⟩,⟨Z2645,Z6682,Z2645,Z2645⟩,⟨Z3390,Z7144,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R (R Z7286 u10 10) u74 74),(R u65 Z129 65)⟩,⟨Z1110,(R Z5251 u112 112),Z1110,Z1110⟩,⟨(R u101 Z1899 101),Z6044,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6824,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4164 u112 112),Z7444,(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5398 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z6221 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,Z6940,Z3100,Z3100⟩⟩,⟨⟨Z749,Z4934,Z7680,Z749⟩,⟨Z1496,Z5595,Z1496,Z1496⟩,⟨(R u121 Z2525 121),Z6450,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3267,Z7053,Z3267,Z3267⟩⟩,⟨⟨Z924,Z5071,Z924,Z924⟩,⟨(R u91 Z1585 91),(R Z5799 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2682,Z6720,Z2682,Z2682⟩,⟨Z3495,(R (R Z7182 u10 10) u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R (R Z7206 u10 10) u74 74),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z5115,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1632,Z5958,Z1632,Z1632⟩,⟨Z2753,Z6746,Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),Z3811,Z7339,(R Z272 u38 38)⟩,⟨Z1147,Z5316,Z1147,Z1147⟩,⟨(R u44 Z2128 44),Z6114,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2932 121),Z6873,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,(R (R Z4476 u36 36) u100 100),Z7481,Z647⟩,⟨(R u91 Z1379 91),Z5461,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),Z6282,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,Z6979,Z3158,Z3158⟩⟩,⟨⟨Z789,Z4983,Z7762,Z789⟩,⟨Z1519,(R Z5688 u112 112),Z1519,Z1519⟩,⟨Z2579,Z6533,Z2579,Z2579⟩,⟨Z3303,Z7085,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7238 u10 10) u74 74),(R u1 Z36 1)⟩,⟨Z1026,(R Z5158 u112 112),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5990,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2794 120),Z6765,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3854,Z7385,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1194,Z5346,Z1194,Z1194⟩,⟨Z2207,(R (R Z6171 u10 10) u74 74),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6896,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z681,Z4612,Z7525,Z681⟩,⟨(R u27 Z1396 27),Z5509,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,Z6314,Z2403,Z2403⟩,⟨Z3198,Z7005,Z3198,Z3198⟩⟩,⟨⟨(R u72 Z817 72),(R (R Z5013 u36 36) u100 100),Z7835,(R u72 Z817 72)⟩,⟨Z1537,(R Z5737 u112 112),Z1537,Z1537⟩,⟨Z2600,Z6587,Z2600,Z2600⟩,⟨Z3359,Z7122,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R (R Z7261 u10 10) u74 74),(R u1 Z91 1)⟩,⟨(R u85 Z1083 85),(R (R Z5198 u36 36) u100 100),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1811,Z6016,Z1811,Z1811⟩,⟨(R u120 Z2841 120),Z6794,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z512,Z3886,Z7410,Z512⟩,⟨(R u120 Z1240 120),(R (R (R Z5375 u36 36) u100 100) u112 112),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u44 Z2239 44),(R (R Z6193 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2998,Z6918,Z2998,Z2998⟩⟩,⟨⟨(R Z720 u74 74),Z4913,Z7649,(R Z720 u74 74)⟩,⟨(R u91 Z1428 91),(R (R Z5546 u36 36) u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2442 44),Z6355,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3234,(R (R Z7038 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z901,Z5049,Z901,Z901⟩,⟨Z1553,(R (R (R Z5772 u36 36) u100 100) u112 112),Z1553,Z1553⟩,⟨Z2651,Z6698,Z2651,Z2651⟩,⟨Z3449,Z7162,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3753,(R (R Z7290 u10 10) u74 74),(R Z162 u8 8)⟩,⟨Z1114,Z5260,Z1114,Z1114⟩,⟨(R u37 Z1970 37),Z6056,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2898 120),Z6830,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4220,Z7450,(R u44 Z583 44)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R (R Z6226 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,Z6945,Z3105,Z3105⟩⟩,⟨⟨Z765,(R (R Z4942 u36 36) u100 100),Z7691,Z765⟩,⟨Z1503,Z5606,Z1503,Z1503⟩,⟨Z2547,Z6476,Z2547,Z2547⟩,⟨Z3274,Z7058,Z3274,Z3274⟩⟩,⟨⟨Z930,(R (R Z5078 u36 36) u100 100),Z930,Z930⟩,⟨(R u91 Z1592 91),(R Z5841 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2691 120),Z6726,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3515,(R (R Z7186 u10 10) u74 74),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R (R Z7212 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z990,Z5122,Z990,Z990⟩,⟨Z1653,(R (R Z5963 u10 10) u74 74),Z1653,Z1653⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6750 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z300,Z3817,Z7353,Z300⟩,⟨Z1157,Z5324,Z1157,Z1157⟩,⟨Z2148,Z6134,Z2148,Z2148⟩,⟨(R u121 Z2936 121),Z6877,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z660,(R (R Z4516 u36 36) u100 100),Z7485,Z660⟩,⟨(R u91 Z1383 91),(R (R Z5472 u36 36) u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,Z6295,Z2374,Z2374⟩,⟨Z3173,Z6983,Z3173,Z3173⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4992 u36 36) u100 100),Z7782,(R Z798 u8 8)⟩,⟨Z1524,Z5696,Z1524,Z1524⟩,⟨Z2583,Z6553,Z2583,Z2583⟩,⟨Z3317,Z7091,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R (R Z7245 u10 10) u74 74),(R u1 Z42 1)⟩,⟨Z1030,(R Z5172 u112 112),Z1030,Z1030⟩,⟨(R (R Z1734 u36 36) u38 38),Z5995,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2819,Z6773,Z2819,Z2819⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3862,Z7394,(R u104 (R u72 Z394 72) 104)⟩,⟨Z1203,Z5352,Z1203,Z1203⟩,⟨(R Z2219 u108 108),(R (R Z6175 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z6902 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z691,(R Z4668 u112 112),Z7554,Z691⟩,⟨(R u27 Z1400 27),Z5519,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,Z6333,Z2421,Z2421⟩,⟨Z3202,Z7023,Z3202,Z3202⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z5020 u36 36) u100 100),Z7839,(R u1 Z833 1)⟩,⟨Z1541,Z5750,Z1541,Z1541⟩,⟨Z2626,Z6594,Z2626,Z2626⟩,⟨Z3376,Z7132,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R (R Z7278 u10 10) u74 74),(R u1 Z101 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5228 u112 112),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1815 u100 100),Z6026,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2858 u103 103),Z6800,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z541 91),Z4056,Z7429,(R u91 Z541 91)⟩,⟨(R u120 Z1245 120),(R (R Z5380 u36 36) u100 100),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6209 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6928,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z726,Z4921,Z7657,Z726⟩,⟨(R Z1469 u21 21),Z5572,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2451,Z6377,Z2451,Z2451⟩,⟨Z3251,(R (R Z7043 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z908,Z5061,Z908,Z908⟩,⟨(R u27 Z1560 27),(R (R Z5778 u36 36) u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6710,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3465,Z7169,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3757,Z7296,(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),(R (R Z5269 u36 36) u100 100),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1974 37),Z6082,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2903 120),Z6839,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4255,Z7456,(R (R Z614 u74 74) u108 108)⟩,⟨Z1344,Z5415,Z1344,Z1344⟩,⟨(R u101 Z2320 101),(R (R Z6231 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3117 57),Z6950,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z771,Z4946,Z7701,Z771⟩,⟨Z1507,Z5641,Z1507,Z1507⟩,⟨Z2557,Z6480,Z2557,Z2557⟩,⟨Z3283,Z7068,Z3283,Z3283⟩⟩,⟨⟨Z934,Z5085,Z934,Z934⟩,⟨Z1603,(R Z5852 u112 112),Z1603,Z1603⟩,⟨(R u37 Z2706 37),Z6730,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3548,(R (R Z7191 u10 10) u74 74),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R (R Z7198 u10 10) u74 74),(R u1 Z4 1)⟩,⟨(R u27 Z954 27),Z5091,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1622,Z5866,Z1622,Z1622⟩,⟨(R u101 Z2734 101),Z6736,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3787,Z7310,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1130 85),(R Z5293 u112 112),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2102 121),Z6098,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2923 57),Z6852,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z622,(R Z4344 u112 112),Z7474,Z622⟩,⟨(R Z1356 u74 74),Z5431,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,⟨(R u121 Z3138 121),Z6958,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,(R (R Z4956 u36 36) u100 100),Z7737,Z777⟩,⟨Z1512,Z5662,Z1512,Z1512⟩,⟨Z2568,Z6498,Z2568,Z2568⟩,⟨Z3291,Z7076,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3602,(R (R Z7229 u10 10) u74 74),(R u65 Z26 65)⟩,⟨Z1003,(R Z5141 u112 112),Z1003,Z1003⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u120 Z2780 120),(R (R Z6758 u10 10) u74 74),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z326,Z3824,Z7361,Z326⟩,⟨(R u85 Z1176 85),(R Z5333 u112 112),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6154,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2941 121),Z6883,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R (R Z4564 u36 36) u100 100) u112 112),Z7503,(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),(R Z5493 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6305,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3182,Z6995,Z3182,Z3182⟩⟩,⟨⟨Z804,Z4999,Z7787,Z804⟩,⟨Z1530,(R (R Z5714 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2588,Z6566,Z2588,Z2588⟩,⟨Z3339,Z7109,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R (R Z7252 u10 10) u74 74),(R u65 Z67 65)⟩,⟨Z1039,Z5178,Z1039,Z1039⟩,⟨(R (R Z1760 u100 100) u102 102),Z6008,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2829 u56 56),Z6781,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z3874,Z7401,(R u104 (R u72 Z399 72) 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5363 u36 36) u100 100),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2226 44),(R (R Z6180 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2976 121),(R (R Z6908 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,Z4732,Z7565,Z706⟩,⟨(R u91 Z1421 91),Z5529,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2432 u103 103) u112 112),Z6338,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3207,Z7029,Z3207,Z3207⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5030,Z7847,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1546,(R (R Z5760 u36 36) u100 100),Z1546,Z1546⟩,⟨Z2641,Z6676,Z2641,Z2641⟩,⟨Z3385,Z7140,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3743,(R (R Z7283 u10 10) u74 74),(R u65 Z125 65)⟩,⟨Z1107,Z5244,Z1107,Z1107⟩,⟨(R u37 Z1885 37),(R (R Z6036 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2890 120),Z6819,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4112,Z7440,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5390 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6218 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u44 Z3069 44),Z6935,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z739,(R Z4930 u112 112),Z7676,Z739⟩,⟨(R u85 Z1482 85),(R (R Z5588 u36 36) u100 100),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2516 121),Z6394,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,(R (R Z7050 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z920,(R Z5066 u112 112),Z920,Z920⟩,⟨(R u27 Z1572 27),(R (R Z5788 u36 36) u100 100),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2677,Z6716,Z2677,Z2677⟩,⟨Z3473,(R (R Z7177 u10 10) u74 74),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R (R Z7203 u10 10) u74 74),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z5104,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1629,Z5910,Z1629,Z1629⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6743,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3799,Z7334,(R (R Z269 u8 8) u38 38)⟩,⟨Z1139,Z5304,Z1139,Z1139⟩,⟨Z2117,(R (R Z6103 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z6870,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z643,(R (R Z4432 u36 36) u100 100),Z7478,Z643⟩,⟨(R u27 Z1371 27),Z5452,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2348,Z6258,Z2348,Z2348⟩,⟨(R u121 Z3149 121),Z6976,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z783,Z4967,Z7758,Z783⟩,⟨Z1516,Z5675,Z1516,Z1516⟩,⟨Z2574,Z6517,Z2574,Z2574⟩,⟨Z3297,Z7081,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R (R Z7235 u10 10) u74 74),(R u65 Z33 65)⟩,⟨Z1013,(R (R (R Z5150 u36 36) u100 100) u112 112),Z1013,Z1013⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5984,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2788,(R (R Z6762 u10 10) u74 74),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z381 72),Z3835,Z7368,(R u72 Z381 72)⟩,⟨(R u85 Z1187 85),Z5340,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2175 44),Z6166,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2945 121),Z6891,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z675,(R (R Z4588 u36 36) u100 100),Z7512,Z675⟩,⟨(R u91 Z1393 91),Z5506,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z6310,Z2392,Z2392⟩,⟨Z3193,Z6999,Z3193,Z3193⟩⟩,⟨⟨(R u72 Z811 72),Z5010,Z7793,(R u72 Z811 72)⟩,⟨Z1534,(R Z5732 u112 112),Z1534,Z1534⟩,⟨Z2592,Z6584,Z2592,Z2592⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R (R Z7256 u10 10) u74 74),Z88⟩,⟨(R u85 Z1072 85),Z5190,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1786 u36 36),Z6013,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u120 Z2834 120),Z6789,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7407,(R u65 Z447 65)⟩,⟨(R u120 Z1234 120),Z5371,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 Z2233 44),(R (R Z6188 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2980 121),(R (R Z6914 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z717,Z4909,Z7646,Z717⟩,⟨(R u91 Z1425 91),Z5540,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6346,Z2438,Z2438⟩,⟨Z3211,Z7035,Z3211,Z3211⟩⟩,⟨⟨Z894,(R Z5041 u112 112),Z894,Z894⟩,⟨Z1550,(R (R Z5767 u36 36) u100 100),Z1550,Z1550⟩,⟨Z2646,Z6689,Z2646,Z2646⟩,⟨Z3441,Z7158,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R (R Z7287 u10 10) u74 74),(R u65 Z130 65)⟩,⟨Z1111,Z5252,Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z6046,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6825,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z565,Z4180,Z7447,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5400 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z6222 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),Z6941,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z754,Z4935,Z7682,Z754⟩,⟨Z1500,Z5596,Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z6454,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,Z7054,Z3268,Z3268⟩⟩,⟨⟨Z925,Z5072,Z925,Z925⟩,⟨(R u91 Z1586 91),(R Z5820 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 Z2684 120),Z6721,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3496,(R (R Z7183 u10 10) u74 74),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R (R Z7209 u10 10) u74 74),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z5116,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1635,Z5960,Z1635,Z1635⟩,⟨Z2758,Z6747,Z2758,Z2758⟩⟩,⟨⟨(R u72 Z285 72),Z3813,Z7341,(R u72 Z285 72)⟩,⟨Z1148,(R (R Z5317 u36 36) u100 100),Z1148,Z1148⟩,⟨(R u44 Z2129 44),Z6122,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2933 121),Z6874,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z648,(R Z4488 u112 112),Z7482,Z648⟩,⟨(R u91 Z1380 91),Z5462,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),Z6286,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3166,Z6980,Z3166,Z3166⟩⟩,⟨⟨Z790,Z4985,Z7763,Z790⟩,⟨Z1520,(R Z5690 u112 112),Z1520,Z1520⟩,⟨Z2580,Z6534,Z2580,Z2580⟩,⟨(R u120 Z3305 120),Z7086,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R (R Z7242 u10 10) u74 74),(R u1 Z38 1)⟩,⟨Z1027,(R Z5165 u112 112),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5991,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2804 u102 102),Z6767,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3858,Z7387,(R u104 (R u72 Z388 72) 104)⟩,⟨Z1199,Z5347,Z1199,Z1199⟩,⟨Z2209,(R (R Z6172 u10 10) u74 74),Z2209,Z2209⟩,⟨(R u57 Z2950 57),Z6897,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z685,Z4648,Z7528,Z685⟩,⟨(R u27 Z1397 27),Z5510,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,Z6325,Z2404,Z2404⟩,⟨Z3199,Z7006,Z3199,Z3199⟩⟩,⟨⟨(R u72 Z820 72),(R (R (R Z5014 u36 36) u100 100) u112 112),Z7836,(R u72 Z820 72)⟩,⟨Z1538,Z5741,Z1538,Z1538⟩,⟨Z2616,Z6588,Z2616,Z2616⟩,⟨Z3372,Z7124,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R (R Z7262 u10 10) u74 74),(R u1 Z92 1)⟩,⟨(R u85 Z1086 85),(R Z5201 u112 112),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6018,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2843,Z6795,Z2843,Z2843⟩⟩,⟨⟨(R u27 Z518 27),Z3890,Z7424,(R u27 Z518 27)⟩,⟨(R u72 Z1241 72),(R (R Z5376 u36 36) u100 100),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2242 44),(R (R Z6194 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6920,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z721,(R Z4914 u112 112),Z7654,Z721⟩,⟨(R u91 Z1429 91),(R (R Z5548 u36 36) u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,Z6357,Z2445,Z2445⟩,⟨Z3240,(R (R Z7039 u10 10) u74 74),Z3240,Z3240⟩⟩,⟨⟨Z904,Z5056,Z904,Z904⟩,⟨(R u27 Z1554 27),(R (R (R Z5773 u36 36) u100 100) u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2656,Z6702,Z2656,Z2656⟩,⟨Z3456,Z7163,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3754,(R (R Z7291 u10 10) u74 74),(R (R Z163 u8 8) u36 36)⟩,⟨Z1115,(R Z5261 u112 112),Z1115,Z1115⟩,⟨(R u37 Z1971 37),Z6058,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6833,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4228 u112 112),Z7451,(R u44 Z584 44)⟩,⟨Z1329,Z5406,Z1329,Z1329⟩,⟨(R u101 Z2313 101),(R (R Z6228 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z6947,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,Z4943,Z7693,Z766⟩,⟨Z1504,Z5607,Z1504,Z1504⟩,⟨Z2548,Z6477,Z2548,Z2548⟩,⟨Z3276,Z7063,Z3276,Z3276⟩⟩,⟨⟨Z931,(R Z5081 u112 112),Z931,Z931⟩,⟨(R u91 Z1596 91),(R Z5844 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2697 u100 100),Z6727,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3545,(R (R Z7187 u10 10) u74 74),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R (R Z7213 u10 10) u74 74),(R u65 Z21 65)⟩,⟨Z992,Z5125,Z992,Z992⟩,⟨Z1654,(R (R Z5964 u10 10) u74 74),Z1654,Z1654⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6752 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3818,Z7356,(R Z321 u8 8)⟩,⟨Z1158,Z5325,Z1158,Z1158⟩,⟨Z2160,Z6136,Z2160,Z2160⟩,⟨(R u121 Z2937 121),Z6878,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4528 u112 112),Z7487,(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),(R Z5474 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6296,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3174,Z6986,Z3174,Z3174⟩⟩,⟨⟨(R Z799 u8 8),Z4994,Z7783,(R Z799 u8 8)⟩,⟨Z1526,Z5699,Z1526,Z1526⟩,⟨Z2584,Z6554,Z2584,Z2584⟩,⟨Z3321,Z7092,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7246 u10 10) u74 74),(R u1 Z45 1)⟩,⟨Z1031,(R Z5173 u112 112),Z1031,Z1031⟩,⟨(R (R Z1735 u36 36) u38 38),Z5996,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2821,Z6775,Z2821,Z2821⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3864,Z7396,(R u104 (R u72 Z395 72) 104)⟩,⟨Z1206,(R Z5356 u112 112),Z1206,Z1206⟩,⟨(R Z2220 u108 108),(R (R Z6176 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2956 57),(R (R Z6903 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4672 u112 112),Z7555,(R Z694 u10 10)⟩,⟨(R u27 Z1401 27),Z5521,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,Z6334,Z2424,Z2424⟩,⟨Z3203,Z7024,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z840 1),Z5021,Z7840,(R u1 Z840 1)⟩,⟨Z1542,Z5751,Z1542,Z1542⟩,⟨Z2627,Z6598,Z2627,Z2627⟩,⟨Z3378,Z7133,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R (R Z7279 u10 10) u74 74),(R u65 Z115 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5232,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1878 37),Z6028,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2886 120),Z6801,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4076,Z7430,(R u91 Z544 91)⟩,⟨(R u120 (R u72 Z1246 72) 120),(R (R Z5381 u36 36) u100 100),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2276,(R (R Z6210 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6929,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z728,Z4922,Z7658,Z728⟩,⟨Z1470,Z5578,Z1470,Z1470⟩,⟨(R u44 Z2454 44),Z6378,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3258,(R (R Z7044 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z909,Z5062,Z909,Z909⟩,⟨(R u27 Z1564 27),(R (R Z5780 u36 36) u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6712,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3469,Z7171,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3763,Z7297,(R u72 Z173 72)⟩,⟨(R u85 Z1126 85),(R (R (R Z5270 u36 36) u100 100) u112 112),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u57 Z2067 57),Z6086,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6842,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4275 u36 36) u100 100),Z7457,(R (R Z615 u74 74) u108 108)⟩,⟨Z1348,Z5416,Z1348,Z1348⟩,⟨(R u101 Z2322 101),Z6233,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),Z6953,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,Z4947,Z7719,Z772⟩,⟨Z1508,Z5644,Z1508,Z1508⟩,⟨Z2558,Z6482,Z2558,Z2558⟩,⟨(R Z3285 u56 56),Z7070,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z935,Z5086,Z935,Z935⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨(R u37 Z2712 37),(R (R Z6731 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3550,(R (R Z7192 u10 10) u74 74),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R (R Z7199 u10 10) u74 74),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),(R (R Z5092 u36 36) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1624,(R (R Z5886 u10 10) u74 74),Z1624,Z1624⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6737,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3789,Z7311,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1131 85),(R Z5295 u112 112),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2106 121),Z6100,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2924 57),Z6853,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z639,Z4368,Z7475,Z639⟩,⟨(R Z1357 u74 74),Z5432,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2341,Z6247,Z2341,Z2341⟩,⟨(R u121 Z3142 121),Z6971,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z778,Z4957,Z7755,Z778⟩,⟨Z1513,(R (R (R Z5665 u36 36) u100 100) u112 112),Z1513,Z1513⟩,⟨Z2570,Z6509,Z2570,Z2570⟩,⟨(R u120 Z3292 120),Z7078,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3603,(R (R Z7232 u10 10) u74 74),(R u65 Z27 65)⟩,⟨Z1005,Z5145,Z1005,Z1005⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5975,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2781 120),(R (R Z6759 u10 10) u74 74),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3825,Z7364,(R u72 Z331 72)⟩,⟨(R u85 Z1177 85),Z5334,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2168 u74 74),Z6158,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2942 121),(R (R Z6884 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R (R Z4572 u36 36) u100 100),Z7506,Z671⟩,⟨(R u91 Z1390 91),Z5494,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z6306,Z2382,Z2382⟩,⟨Z3184,Z6996,Z3184,Z3184⟩⟩,⟨⟨(R u72 Z805 72),Z5000,Z7788,(R u72 Z805 72)⟩,⟨Z1531,(R (R Z5715 u36 36) u100 100),Z1531,Z1531⟩,⟨Z2589,Z6577,Z2589,Z2589⟩,⟨Z3341,Z7112,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R (R Z7253 u10 10) u74 74),(R u65 Z68 65)⟩,⟨Z1040,Z5180,Z1040,Z1040⟩,⟨(R (R Z1761 u100 100) u102 102),Z6009,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2830 u56 56),Z6782,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u72 Z400 72),Z3875,Z7402,(R u72 Z400 72)⟩,⟨(R u120 Z1231 120),(R Z5366 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u44 Z2227 44),(R (R Z6185 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2977 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,Z4904,Z7633,Z707⟩,⟨(R u91 Z1422 91),Z5530,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6340,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3208,Z7030,Z3208,Z3208⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5033,Z7848,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1547,(R (R (R Z5761 u36 36) u100 100) u112 112),Z1547,Z1547⟩,⟨Z2642,Z6677,Z2642,Z2642⟩,⟨Z3386,Z7141,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R (R Z7284 u10 10) u74 74),(R u65 Z126 65)⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨(R (R u37 Z1888 37) u38 38),Z6038,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6820,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4156,Z7441,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5394,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),(R (R Z6219 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3074,Z6936,Z3074,Z3074⟩⟩,⟨⟨Z742,Z4931,Z7678,Z742⟩,⟨(R u85 Z1487 85),Z5589,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2519 121),Z6398,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R (R Z7051 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z921,Z5067,Z921,Z921⟩,⟨(R u91 Z1580 91),(R Z5789 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u120 Z2678 120),Z6717,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3489,(R (R Z7178 u10 10) u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R (R Z7204 u10 10) u74 74),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),Z5106,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1630,Z5954,Z1630,Z1630⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6744,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3800,Z7337,(R (R Z270 u8 8) u38 38)⟩,⟨Z1140,Z5305,Z1140,Z1140⟩,⟨(R u44 Z2118 44),(R (R Z6104 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2930 121),Z6871,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z644,Z4460,Z7479,Z644⟩,⟨(R u27 Z1377 27),(R Z5457 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z6269,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3150 121),Z6977,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z784,Z4979,Z7759,Z784⟩,⟨Z1517,Z5684,Z1517,Z1517⟩,⟨Z2577,Z6518,Z2577,Z2577⟩,⟨(R u120 Z3299 120),Z7083,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R Z7236 u10 10) u74 74),(R (R u65 Z34 65) u69 69)⟩,⟨Z1016,(R (R Z5152 u36 36) u100 100),Z1016,Z1016⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5986,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u120 Z2790 120),(R (R Z6763 u10 10) u74 74),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3837,Z7383,(R u104 (R u72 Z383 72) 104)⟩,⟨(R u85 Z1188 85),Z5341,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2179 44),Z6168,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2946,Z6892,Z2946,Z2946⟩⟩,⟨⟨Z679,Z4592,Z7519,Z679⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨Z2398,Z6311,Z2398,Z2398⟩,⟨Z3194,Z7000,Z3194,Z3194⟩⟩,⟨⟨(R u72 Z814 72),Z5011,Z7833,(R u72 Z814 72)⟩,⟨Z1535,(R Z5735 u112 112),Z1535,Z1535⟩,⟨Z2593,Z6585,Z2593,Z2593⟩,⟨Z3355,Z7118,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R (R Z7259 u10 10) u74 74),(R u1 Z89 1)⟩,⟨(R u85 Z1077 85),Z5191,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1787 u36 36),Z6014,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2837 120),Z6790,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,Z7408,(R u65 Z450 65)⟩,⟨(R u120 Z1236 120),Z5372,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2235 44),(R (R Z6189 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2981 121),(R (R Z6915 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4910,Z7647,(R Z718 u74 74)⟩,⟨(R u91 Z1426 91),(R (R (R Z5544 u36 36) u100 100) u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,Z6353,Z2439,Z2439⟩,⟨Z3219,Z7036,Z3219,Z3219⟩⟩,⟨⟨Z896,Z5042,Z896,Z896⟩,⟨Z1551,(R (R (R Z5769 u36 36) u100 100) u112 112),Z1551,Z1551⟩,⟨Z2647,Z6690,Z2647,Z2647⟩,⟨Z3443,Z7159,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z139,Z3750,(R (R Z7288 u10 10) u74 74),Z139⟩,⟨Z1112,Z5255,Z1112,Z1112⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6048,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u120 Z2896 120),Z6826,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z570,Z4188,Z7448,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5401 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6224 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3102 u108 108),Z6942,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z761,Z4939,Z7683,Z761⟩,⟨Z1501,(R Z5601 u112 112),Z1501,Z1501⟩,⟨Z2537,Z6458,Z2537,Z2537⟩,⟨Z3270,Z7056,Z3270,Z3270⟩⟩,⟨⟨Z927,Z5075,Z927,Z927⟩,⟨(R u91 Z1590 91),Z5835,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 Z2686 120),Z6722,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3508,(R (R Z7184 u10 10) u74 74),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R (R Z7210 u10 10) u74 74),(R u1 Z17 1)⟩,⟨Z985,Z5119,Z985,Z985⟩,⟨Z1645,(R (R Z5961 u10 10) u74 74),Z1645,Z1645⟩,⟨Z2762,(R (R Z6748 u10 10) u74 74),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z287 72),Z3814,Z7347,(R u72 Z287 72)⟩,⟨Z1154,(R Z5320 u112 112),Z1154,Z1154⟩,⟨(R u44 Z2131 44),Z6126,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2934 121),Z6875,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z650,Z4504,Z7483,Z650⟩,⟨(R u91 Z1381 91),Z5463,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),Z6293,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3167,Z6981,Z3167,Z3167⟩⟩,⟨⟨Z793,Z4986,Z7765,Z793⟩,⟨Z1521,(R Z5691 u112 112),Z1521,Z1521⟩,⟨Z2581,Z6545,Z2581,Z2581⟩,⟨(R u120 Z3308 120),Z7089,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7243 u10 10) u74 74),(R u1 Z39 1)⟩,⟨Z1028,Z5170,Z1028,Z1028⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨Z2806,Z6769,Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3859,Z7388,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1201,Z5349,Z1201,Z1201⟩,⟨Z2214,(R (R Z6173 u10 10) u74 74),Z2214,Z2214⟩,⟨(R u57 Z2952 57),Z6898,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z686,(R Z4656 u112 112),Z7536,Z686⟩,⟨(R u27 Z1398 27),Z5516,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,Z6327,Z2406,Z2406⟩,⟨Z3200,Z7008,Z3200,Z3200⟩⟩,⟨⟨(R Z826 u112 112),(R (R Z5018 u36 36) u100 100),Z7837,(R Z826 u112 112)⟩,⟨Z1539,Z5745,Z1539,Z1539⟩,⟨Z2618,Z6589,Z2618,Z2618⟩,⟨Z3373,Z7126,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R (R Z7263 u10 10) u74 74),(R u1 Z99 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5202,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6022,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2845,Z6796,Z2845,Z2845⟩⟩,⟨⟨(R u27 Z524 27),Z3891,Z7425,(R u27 Z524 27)⟩,⟨(R u120 Z1242 120),(R (R Z5377 u36 36) u100 100),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6195 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6922,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4916,Z7655,(R Z723 u74 74)⟩,⟨(R u91 Z1430 91),(R (R Z5550 u36 36) u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),Z6362,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3245,(R (R Z7041 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨Z905,Z5057,Z905,Z905⟩,⟨(R u27 Z1558 27),(R (R Z5774 u36 36) u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2662,Z6704,Z2662,Z2662⟩,⟨Z3460,Z7166,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3755,(R (R Z7292 u10 10) u74 74),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1122 85),Z5265,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1972 37),Z6062,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6835,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u44 Z585 44),Z4244,Z7452,(R u44 Z585 44)⟩,⟨(R Z1330 u10 10),Z5407,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),(R (R Z6229 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3110 57),Z6948,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z768,Z4944,Z7694,Z768⟩,⟨Z1505,(R (R Z5616 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2553,Z6478,Z2553,Z2553⟩,⟨Z3277,Z7064,Z3277,Z3277⟩⟩,⟨⟨Z932,Z5082,Z932,Z932⟩,⟨(R u91 Z1597 91),(R Z5850 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,Z6728,Z2700,Z2700⟩,⟨Z3546,(R (R Z7188 u10 10) u74 74),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7214 u10 10) u74 74),(R u65 Z22 65)⟩,⟨Z1000,Z5127,Z1000,Z1000⟩,⟨Z1656,Z5970,Z1656,Z1656⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6753 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3820,Z7357,(R Z322 u8 8)⟩,⟨Z1167,Z5326,Z1167,Z1167⟩,⟨(R Z2164 u108 108),Z6146,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2938 121),Z6879,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4544,Z7488,(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),Z5478,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6301,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3175,Z6988,Z3175,Z3175⟩⟩,⟨⟨(R Z801 u8 8),(R Z4995 u112 112),Z7784,(R Z801 u8 8)⟩,⟨Z1527,Z5705,Z1527,Z1527⟩,⟨Z2585,Z6555,Z2585,Z2585⟩,⟨Z3322,Z7093,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R (R Z7247 u10 10) u74 74),(R u65 Z62 65)⟩,⟨Z1036,(R Z5175 u112 112),Z1036,Z1036⟩,⟨(R Z1737 u38 38),Z6005,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2824,Z6776,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z396 72),Z3866,Z7397,(R u72 Z396 72)⟩,⟨Z1212,Z5357,Z1212,Z1212⟩,⟨(R Z2221 u108 108),(R (R Z6177 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z700,Z4692,Z7556,Z700⟩,⟨(R u27 Z1402 27),Z5523,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,Z6335,Z2427,Z2427⟩,⟨Z3204,Z7026,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z859 65),(R Z5022 u112 112),Z7841,(R u65 Z859 65)⟩,⟨Z1543,Z5752,Z1543,Z1543⟩,⟨Z2630,Z6657,Z2630,Z2630⟩,⟨Z3380,Z7134,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,(R (R Z7280 u10 10) u74 74),(R u65 Z116 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5235,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6030,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2887 120),Z6803,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4084 u36 36) u100 100),Z7431,(R u91 Z546 91)⟩,⟨(R u120 (R u72 Z1247 72) 120),Z5382,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u37 Z2278 37),(R (R Z6212 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6931,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z729,Z4924,Z7673,Z729⟩,⟨(R Z1473 u21 21),Z5579,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2490 57),Z6379,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,(R (R Z7047 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z910,(R (R Z5063 u36 36) u100 100),Z910,Z910⟩,⟨(R u27 Z1565 27),(R (R Z5782 u36 36) u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6713,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3470,(R (R Z7173 u10 10) u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3780,Z7303,(R u72 Z179 72)⟩,⟨(R u85 Z1127 85),(R (R Z5271 u36 36) u100 100),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2093 121),Z6090,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6844,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4276 u36 36) u100 100),Z7458,(R Z616 u108 108)⟩,⟨Z1351,Z5417,Z1351,Z1351⟩,⟨Z2325,Z6237,Z2325,Z2325⟩,⟨(R u121 Z3132 121),Z6954,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z773,Z4949,Z7720,Z773⟩,⟨Z1509,(R Z5656 u112 112),Z1509,Z1509⟩,⟨Z2559,Z6486,Z2559,Z2559⟩,⟨(R Z3286 u56 56),Z7071,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z936,Z5087,Z936,Z936⟩,⟨Z1615,Z5860,Z1615,Z1615⟩,⟨(R u37 Z2714 37),Z6732,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3551,(R (R Z7193 u10 10) u74 74),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R (R Z7200 u10 10) u74 74),(R u1 Z6 1)⟩,⟨(R u91 Z967 91),Z5093,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,Z5890,Z1626,Z1626⟩,⟨(R u101 Z2738 101),Z6738,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3792,Z7315,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1132,(R Z5296 u112 112),Z1132,Z1132⟩,⟨(R u121 Z2109 121),(R (R Z6101 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2926 57),Z6855,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z640,(R (R Z4384 u36 36) u100 100),Z7476,Z640⟩,⟨(R u27 Z1363 27),Z5441,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2342,Z6249,Z2342,Z2342⟩,⟨(R u121 Z3143 121),Z6972,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,(R Z4959 u112 112),Z7756,Z780⟩,⟨Z1514,(R (R Z5669 u36 36) u100 100),Z1514,Z1514⟩,⟨Z2571,Z6510,Z2571,Z2571⟩,⟨Z3294,Z7079,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R (R Z7233 u10 10) u74 74),(R u65 Z31 65)⟩,⟨Z1008,Z5146,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5976,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2783 120),(R (R Z6760 u10 10) u74 74),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u72 Z334 72),Z3830,Z7365,(R u72 Z334 72)⟩,⟨(R u85 Z1178 85),Z5337,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6162,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2943 121),Z6887,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,(R (R Z4580 u36 36) u100 100),Z7507,Z673⟩,⟨(R u91 Z1391 91),Z5496,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z6308,Z2388,Z2388⟩,⟨Z3187,Z6997,Z3187,Z3187⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z5002 u36 36) u100 100),Z7789,(R u72 Z808 72)⟩,⟨Z1532,(R (R Z5716 u36 36) u100 100),Z1532,Z1532⟩,⟨Z2590,Z6579,Z2590,Z2590⟩,⟨Z3351,Z7113,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R (R Z7254 u10 10) u74 74),(R u65 Z71 65)⟩,⟨Z1041,Z5184,Z1041,Z1041⟩,⟨(R Z1763 u102 102),Z6011,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2831 u56 56),Z6783,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3879,Z7405,(R u1 Z424 1)⟩,⟨Z1232,Z5367,Z1232,Z1232⟩,⟨(R u44 Z2229 44),(R (R Z6186 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2978 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z712,Z4905,Z7640,Z712⟩,⟨(R u91 Z1423 91),(R (R Z5532 u36 36) u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),Z6342,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3209,Z7031,Z3209,Z3209⟩⟩,⟨⟨Z883,(R Z5039 u112 112),Z7850,Z883⟩,⟨Z1548,(R (R Z5763 u36 36) u100 100),Z1548,Z1548⟩,⟨Z2644,Z6678,Z2644,Z2644⟩,⟨Z3388,Z7143,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R (R Z7285 u10 10) u74 74),(R u65 Z127 65)⟩,⟨Z1109,Z5249,Z1109,Z1109⟩,⟨(R u101 Z1898 101),Z6042,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2892 120),Z6823,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4160,Z7442,(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5397 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z6220 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3099 u108 108),Z6937,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z747,Z4932,Z7679,Z747⟩,⟨(R u85 Z1493 85),(R Z5591 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2523 121),Z6449,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,(R (R Z7052 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨Z922,Z5070,Z922,Z922⟩,⟨(R u91 Z1584 91),Z5793,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u120 Z2680 120),Z6719,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3491,(R (R Z7179 u10 10) u74 74),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R (R Z7205 u10 10) u74 74),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),(R Z5108 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1631,Z5956,Z1631,Z1631⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6745,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3810,Z7338,(R (R Z271 u8 8) u38 38)⟩,⟨Z1141,Z5310,Z1141,Z1141⟩,⟨(R u44 Z2119 44),Z6111,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2931 121),Z6872,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z4468,Z7480,Z645⟩,⟨(R u91 Z1378 91),Z5458,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z6272,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3155,Z6978,Z3155,Z3155⟩⟩,⟨⟨Z787,(R (R Z4981 u36 36) u100 100),Z7760,Z787⟩,⟨Z1518,(R Z5687 u112 112),Z1518,Z1518⟩,⟨Z2578,Z6526,Z2578,Z2578⟩,⟨(R u120 Z3301 120),Z7084,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R (R Z7237 u10 10) u74 74),Z35⟩,⟨Z1018,(R (R Z5156 u36 36) u100 100),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5989,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2792 120),Z6764,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u72 Z385 72),Z3839,Z7384,(R u72 Z385 72)⟩,⟨(R u85 Z1190 85),(R (R Z5342 u36 36) u100 100),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2196,(R (R Z6169 u10 10) u74 74),Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,(R Z4596 u112 112),Z7520,Z680⟩,⟨(R u27 Z1395 27),Z5508,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,Z6312,Z2401,Z2401⟩,⟨Z3196,Z7004,Z3196,Z3196⟩⟩,⟨⟨Z815,(R (R Z5012 u36 36) u100 100),Z7834,Z815⟩,⟨Z1536,(R Z5736 u112 112),Z1536,Z1536⟩,⟨Z2594,Z6586,Z2594,Z2594⟩,⟨Z3357,Z7119,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R (R Z7260 u10 10) u74 74),(R u1 Z90 1)⟩,⟨(R u85 Z1081 85),Z5192,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z1788 u36 36),Z6015,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2839 120),Z6792,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z455 u74 74),Z3883,Z7409,(R Z455 u74 74)⟩,⟨(R u120 (R u72 Z1237 72) 120),(R (R Z5373 u36 36) u100 100),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u44 Z2236 44),(R (R Z6190 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2982 121),(R (R Z6916 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4911 u36 36) u100 100),Z7648,(R Z719 u74 74)⟩,⟨(R u91 Z1427 91),(R (R Z5545 u36 36) u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2441 44),Z6354,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3233,(R (R Z7037 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z898,Z5048,Z898,Z898⟩,⟨Z1552,(R (R (R Z5771 u36 36) u100 100) u112 112),Z1552,Z1552⟩,⟨Z2649,Z6694,Z2649,Z2649⟩,⟨Z3446,Z7160,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3752,(R (R Z7289 u10 10) u74 74),Z141⟩,⟨Z1113,(R (R Z5258 u36 36) u100 100),Z1113,Z1113⟩,⟨(R u37 Z1969 37),Z6054,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6827,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4216 u36 36) u100 100),Z7449,(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5402 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6225 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3103 u108 108),Z6943,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z764,Z4940,Z7685,Z764⟩,⟨Z1502,Z5605,Z1502,Z1502⟩,⟨Z2541,Z6469,Z2541,Z2541⟩,⟨Z3271,Z7057,Z3271,Z3271⟩⟩,⟨⟨Z929,Z5077,Z929,Z929⟩,⟨(R u91 Z1591 91),(R Z5840 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2688,Z6725,Z2688,Z2688⟩,⟨Z3512,(R (R Z7185 u10 10) u74 74),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R (R Z7211 u10 10) u74 74),(R u1 Z18 1)⟩,⟨Z989,(R Z5120 u112 112),Z989,Z989⟩,⟨Z1648,(R (R Z5962 u10 10) u74 74),Z1648,Z1648⟩,⟨Z2771,(R (R Z6749 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3816,Z7349,(R (R Z298 u69 69) u102 102)⟩,⟨Z1156,Z5321,Z1156,Z1156⟩,⟨(R Z2142 u10 10),Z6130,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u121 Z2935 121),Z6876,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z654,Z4512,Z7484,Z654⟩,⟨(R u91 Z1382 91),(R (R Z5468 u36 36) u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2362,Z6294,Z2362,Z2362⟩,⟨Z3172,Z6982,Z3172,Z3172⟩⟩,⟨⟨Z796,Z4988,Z7768,Z796⟩,⟨Z1523,Z5695,Z1523,Z1523⟩,⟨Z2582,Z6547,Z2582,Z2582⟩,⟨(R Z3313 u112 112),Z7090,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R (R Z7244 u10 10) u74 74),(R u1 Z41 1)⟩,⟨Z1029,Z5171,Z1029,Z1029⟩,⟨(R (R Z1733 u36 36) u38 38),Z5993,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2817,Z6770,Z2817,Z2817⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3861,Z7390,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1202,Z5350,Z1202,Z1202⟩,⟨(R Z2217 u108 108),(R (R Z6174 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z6901 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z687,(R Z4664 u112 112),Z7552,Z687⟩,⟨(R u27 Z1399 27),Z5518,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2420,Z6332,Z2420,Z2420⟩,⟨Z3201,Z7022,Z3201,Z3201⟩⟩,⟨⟨Z830,(R (R Z5019 u36 36) u100 100),Z7838,Z830⟩,⟨Z1540,Z5746,Z1540,Z1540⟩,⟨Z2623,Z6590,Z2623,Z2623⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R (R Z7264 u10 10) u74 74),(R u1 Z100 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5205,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6024,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2847,Z6797,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z531 27),Z4052,Z7428,(R u27 Z531 27)⟩,⟨(R u120 (R u72 Z1243 72) 120),(R (R Z5379 u36 36) u100 100),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z6197 u10 10) u74 74),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6923,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,Z4919,Z7656,Z724⟩,⟨Z1447,(R Z5567 u112 112),Z1447,Z1447⟩,⟨(R u44 Z2448 44),Z6366,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3247,(R (R Z7042 u10 10) u74 74),Z3247,Z3247⟩⟩,⟨⟨Z906,Z5060,Z906,Z906⟩,⟨(R u27 Z1559 27),(R (R Z5776 u36 36) u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6706,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3463,Z7167,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3756,Z7293,(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1123 85),Z5267,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1973 37),Z6066,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6837,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4252,Z7455,(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1331 u10 10),Z5409,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2317 101),(R (R Z6230 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),Z6949,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z770,(R Z4945 u112 112),Z7699,Z770⟩,⟨Z1506,(R Z5636 u112 112),Z1506,Z1506⟩,⟨Z2554,Z6479,Z2554,Z2554⟩,⟨Z3280,Z7067,Z3280,Z3280⟩⟩,⟨⟨Z933,Z5083,Z933,Z933⟩,⟨(R u91 Z1598 91),(R Z5851 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),Z6729,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3547,(R (R Z7190 u10 10) u74 74),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R (R Z7227 u10 10) u74 74),(R u65 Z23 65)⟩,⟨Z1001,Z5136,Z1001,Z1001⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨(R Z2778 u38 38),(R (R Z6754 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3822,Z7358,(R Z323 u8 8)⟩,⟨Z1168,Z5327,Z1168,Z1168⟩,⟨(R (R Z2165 u74 74) u108 108),Z6151,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2939 121),Z6880,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4556 u36 36) u100 100),Z7501,(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),(R Z5481 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6302,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3178,Z6989,Z3178,Z3178⟩⟩,⟨⟨(R Z802 u8 8),Z4996,Z7785,(R Z802 u8 8)⟩,⟨Z1528,(R (R Z5709 u36 36) u100 100),Z1528,Z1528⟩,⟨Z2586,Z6558,Z2586,Z2586⟩,⟨Z3326,Z7094,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R (R Z7248 u10 10) u74 74),(R u65 Z64 65)⟩,⟨Z1037,(R Z5176 u112 112),Z1037,Z1037⟩,⟨Z1758,Z6006,Z1758,Z1758⟩,⟨Z2826,Z6778,Z2826,Z2826⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3868,Z7399,(R u104 (R u72 Z397 72) 104)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5360,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2222,(R (R Z6178 u10 10) u74 74),Z2222,Z2222⟩,⟨(R u121 Z2974 121),(R (R Z6906 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z701,Z4724,Z7558,Z701⟩,⟨(R u27 Z1403 27),(R Z5525 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2429 u103 103) u112 112),Z6336,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3205,Z7027,Z3205,Z3205⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5026,Z7843,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1544,(R (R (R Z5754 u36 36) u100 100) u112 112),Z1544,Z1544⟩,⟨Z2632,Z6658,Z2632,Z2632⟩,⟨Z3382,Z7136,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R (R Z7281 u10 10) u74 74),(R u65 Z117 65)⟩,⟨Z1095,(R Z5240 u112 112),Z1095,Z1095⟩,⟨(R u37 Z1882 37),Z6032,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6804,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4088,Z7434,(R u91 Z548 91)⟩,⟨Z1254,(R Z5383 u112 112),Z1254,Z1254⟩,⟨(R u37 Z2281 37),(R (R Z6216 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6932,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z732,Z4926,Z7674,Z732⟩,⟨(R u85 Z1475 85),Z5584,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2493 57),Z6381,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3260,(R (R Z7048 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z913,Z5064,Z913,Z913⟩,⟨(R u27 Z1566 27),(R (R Z5786 u36 36) u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 Z2674 120),(R (R Z6714 u10 10) u74 74),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3471,(R (R Z7174 u10 10) u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3784,Z7304,(R u72 Z184 72)⟩,⟨(R u85 Z1128 85),(R (R Z5276 u36 36) u100 100),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2096 121),Z6092,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2907 120),Z6845,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4328,Z7459,(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1354 u74 74),(R (R Z5421 u36 36) u100 100),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2329,Z6238,Z2329,Z2329⟩,⟨(R u121 Z3136 121),Z6955,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z774,Z4951,Z7721,Z774⟩,⟨Z1510,Z5660,Z1510,Z1510⟩,⟨Z2560,Z6489,Z2560,Z2560⟩,⟨(R Z3288 u56 56),Z7072,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u27 Z941 27),Z5089,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,Z5861,Z1620,Z1620⟩,⟨(R u101 Z2729 101),Z6733,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3563,(R (R Z7196 u10 10) u74 74),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37003 ok37003)

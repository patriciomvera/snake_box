import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 140746616209416) (lf 57349)) (node (lf 125906229436579) (lf 878307491996762156) (lf 891802890871013412) (lf 125906229436579)) (node (lf 12819226783) (lf 9371972895929856196636) (lf 12819226783) (lf 12819226783)) (node (lf 57731139051561) (lf 1144037459111051360) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 4899151881) (lf 3244349) (lf 999876089398984716) (lf 4899151881)) (node (lf 130304007577741) (lf 1116999922857476160) (lf 11811717168) (lf 130304007577741)) (node (lf 127556839325832) (lf 1135009369000722472) (lf 127556839325832) (lf 127556839325832)) (node (lf 131407411994799) (lf 9932529684) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371454885892) (lf 3309935) (lf 891790797451083790) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 9297870665461944008728) (lf 1153043558988234820) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 8412616112101741101100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974951) (lf 2023492) (lf 974951) (lf 974951))) (node (node (lf 10537361549) (lf 864776899690758172) (lf 8560289130689348747284) (lf 10537361549)) (node (lf 35738222026805) (lf 6641602571436743295004) (lf 35738222026805) (lf 35738222026805)) (node (lf 2105569) (lf 1135009369001164858) (lf 2105569) (lf 2105569)) (node (lf 141304358756543) (lf 639585918440816648) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204359) (lf 3293461) (lf 7305577262904345001996) (lf 1204359)) (node (lf 15503515811) (lf 954870335063883822) (lf 140748495257636) (lf 15503515811)) (node (lf 12953559225) (lf 1116979577059868702) (lf 12953559225) (lf 12953559225)) (node (lf 136355080093896) (lf 806221308240166920) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155211) (lf 3342661) (lf 122055186694156) (lf 1155211)) (node (lf 91276186993368266130636814) (lf 1144030866671910996) (lf 127555160834096) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 116555749425192) (lf 1679437) (lf 1679437)) (node (lf 70926084153393) (lf 1071955127940530202) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 2080563219) (lf 3449251) (lf 8781343814799604269076) (lf 2080563219)) (node (lf 93696104730989123072213014) (lf 9297996766251510611992) (lf 9445732873716808532038) (lf 93696104730989123072213014)) (node (lf 66526426767385) (lf 9150593961442522431532) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445854497302812360888) (lf 122057803939928) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579279) (lf 1134992877333479452) (lf 9445525683944693301274) (lf 10671579279)) (node (lf 33538661785629) (lf 9150368772665060474908) (lf 33538661785629) (lf 33538661785629)) (node (lf 64328745918533) (lf 1026926275673751616) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023743073) (lf 6936714436824497684488) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 8191093036038052151308) (lf 2483134469)) (node (lf 32438613270563) (lf 1026919680415924276) (lf 5906137130) (lf 32438613270563)) (node (lf 97926090784102505085681668) (lf 8412724190796216795166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68727060930661) (lf 999897532694511624) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96217938911367) (lf 3490135) (lf 81373390077966) (lf 96217938911367)) (node (lf 3288719405) (lf 125353654616164) (lf 1071960072789721148) (lf 3288719405)) (node (lf 15034056904) (lf 1135033558256893992) (lf 15034056904) (lf 15034056904)) (node (lf 2023603) (lf 16576446506) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 3539327) (lf 1062930883167993876) (lf 10268893333)) (node (lf 1515577) (lf 9150593950447406153752) (lf 129757271130206) (lf 1515577)) (node (lf 1126021967331868826) (lf 7822320302841473335342) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114816699) (lf 15973376110) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100797085) (lf 86870747643934) (lf 10335485978) (lf 15100797085)) (node (lf 106115557138589) (lf 9150422815860589019164) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 9150611991234194735176) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 7305703361494888349704) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 96766418878476) (lf 2617368583)) (node (lf 59926403964941) (lf 1116994971498381370) (lf 14898937898) (lf 59926403964941)) (node (lf 1646665) (lf 954858784151683112) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598604) (lf 1044933529236733964) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 3424615) (lf 1062927584633110542) (lf 10134659219)) (node (lf 11879694508) (lf 136352529055856) (lf 8781713131959281877052) (lf 11879694508)) (node (lf 48933972254741) (lf 9297969755648862617644) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 16577331248) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957988797898440714) (lf 83572212760600) (lf 1044916484390289428) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 711654510547943452) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 7822284280641524072506) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606975724) (lf 6051162634893771505672) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6644129827) (lf 123154631229480) (lf 90165859401764) (lf 6644129827)) (node (lf 4362592315) (lf 8486457122796149047324) (lf 4362592315) (lf 4362592315)) (node (lf 1908841) (lf 1135023662652325972) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 1071931485487398920) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 9445777875628221857800) (lf 286727)) (node (lf 125906229436549) (lf 1026915282369413164) (lf 1062939679261229092) (lf 125906229436549)) (node (lf 70922862567473) (lf 9371981903129110954012) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500509225) (lf 1035953266137808996) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187370119) (lf 3375425) (lf 1152998479011282956) (lf 110511187370119)) (node (lf 130304812884109) (lf 1144021520621748288) (lf 1071953475719954480) (lf 130304812884109)) (node (lf 745539) (lf 105560632983592) (lf 745539) (lf 745539)) (node (lf 131407344877742) (lf 1044933529773604884) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339658901) (lf 3482023) (lf 1152999578523074574) (lf 99516339658901)) (node (lf 101716973625493) (lf 1026904284635398168) (lf 1071986461069115460) (lf 101716973625493)) (node (lf 48934106603545) (lf 7896161321232462676012) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023655) (lf 135805256138820) (lf 2023655) (lf 2023655))) (node (node (lf 10537312397) (lf 954870333855924252) (lf 738675005847797786) (lf 10537312397)) (node (lf 33539064504365) (lf 7895981168451274506268) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772459235) (lf 9298059838636526469184) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106302) (lf 5682263782215928414216) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3195163) (lf 693631311247785996) (lf 1335435)) (node (lf 1035923583015338118) (lf 1035935128356700206) (lf 96761587040298) (lf 1035923583015338118)) (node (lf 12953526449) (lf 7822194193255813709854) (lf 12953526449) (lf 12953526449)) (node (lf 7315742763) (lf 74770213584904) (lf 7315742763) (lf 7315742763))) (node (node (lf 3020136461) (lf 3260743) (lf 140746884644876) (lf 3020136461)) (node (lf 105015240155279) (lf 1117010368419266646) (lf 8560289146082511536176) (lf 105015240155279)) (node (lf 1495254455082844172) (lf 1026938369496236072) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 13577380161132188991536) (lf 98417297260580) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14429659287) (lf 3187075) (lf 7305649324896429572116) (lf 14429659287)) (node (lf 1515671) (lf 9298023787849274884120) (lf 9445795924111591833670) (lf 1515671)) (node (lf 103972048137830297584074776) (lf 9150611975841031946284) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056315) (lf 130853897093208) (lf 2056315) (lf 2056315))) (node (node (lf 14966579351) (lf 86870747054110) (lf 8781496940485470027802) (lf 14966579351)) (node (lf 95507501207548606221221916) (lf 7084360458003596869660) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 130307766132963) (lf 1144019866925006912) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590881) (lf 9445471630853560107016) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630814725) (lf 3408169) (lf 792710503452721164) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 1116999922052169780) (lf 129749620391978) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 9298275992726942973982) (lf 1630279) (lf 1630279)) (node (lf 68726792429613) (lf 806229005090111500) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206178758790) (lf 3162463) (lf 84671925010446) (lf 783713206178758790)) (node (lf 4362477615) (lf 1135032459752079460) (lf 999902477678215228) (lf 4362477615)) (node (lf 5839167571) (lf 1135043453861691432) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 122052099334186) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 878287699444989976) (lf 8560081965106489327636) (lf 12416393365)) (node (lf 8120639541) (lf 1035911484695953432) (lf 130857453863016) (lf 8120639541)) (node (lf 69825498701855) (lf 7084387492795500675124) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 1112516666208354398) (lf 2072701) (lf 2072701))) (node (node (lf 12953297049) (lf 1134993976845107230) (lf 122056126218266) (lf 12953297049)) (node (lf 139101174472861) (lf 864776897878818844) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777123) (lf 1135017065582559304) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358772929) (lf 8707655911099364409352) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134560903) (lf 3506485) (lf 9445525676248111906828) (lf 10134560903)) (node (lf 33538393350157) (lf 1144021520219095098) (lf 17180917802) (lf 33538393350157)) (node (lf 57730333745223) (lf 1116988373152940072) (lf 57730333745223) (lf 57730333745223)) (node (lf 9298226494919463764140) (lf 1071955127001006092) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161240211) (lf 3342697) (lf 8781442890692871716878) (lf 14161240211)) (node (lf 1466419) (lf 139651063988336) (lf 1153030364848504900) (lf 1466419)) (node (lf 134154714497172) (lf 8264979109117012951084) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712114405) (lf 12616958003) (lf 16712114405) (lf 16712114405))) (node (node (lf 6862900449933387776138) (lf 1135014318682636312) (lf 891794095985967124) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 774704900767809564) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479638) (lf 8412670162993851039802) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1139548161054703804) (lf 630578719186059272) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351717) (lf 126453166161960) (lf 1062939679261016100) (lf 1351717)) (node (lf 4228341807) (lf 9371900838335818137628) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498665) (lf 9150593984532266614870) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 8560181037701221892104) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3457297) (lf 6493893502061884063756) (lf 548899)) (node (lf 1026919682161262724) (lf 1116999921515298860) (lf 11006574628) (lf 1026919682161262724)) (node (lf 11806492703664705568816) (lf 9298275991627431346204) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 108807751488355205353373736) (lf 9298276031209849946212) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 109960357789828) (lf 3506497) (lf 8707754992490189996044) (lf 109960357789828)) (node (lf 1062952877965025420) (lf 1135017070347386952) (lf 8560181059691454447664) (lf 1062952877965025420)) (node (lf 1794253) (lf 963880277192015912) (lf 1794253) (lf 1794253)) (node (lf 70926084202605) (lf 98416626008090) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 130851414065166) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 7822194189957278826520) (lf 1044943972181147718) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 9298113870836938735660) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943320) (lf 135805658841156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 846763051944411276) (lf 1008892084880957468) (lf 891797393312661530) (lf 846763051944411276)) (node (lf 68723570860077) (lf 9150359765465805717532) (lf 68723570860077) (lf 68723570860077)) (node (lf 8634112179769926238370) (lf 9150539929242110165056) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2105473) (lf 666607517547266056) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597603) (lf 3326235) (lf 84671790792716) (lf 1597603)) (node (lf 57727649128457) (lf 1144021519413788718) (lf 1062946276330831914) (lf 57727649128457)) (node (lf 9445602264933595545776) (lf 8486276979910565527582) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255266859) (lf 1112492471180820488) (lf 8255266859) (lf 8255266859))) (node (node (lf 918820095354028164) (lf 3162443) (lf 8707908114877520871436) (lf 918820095354028164)) (node (lf 131404458745999) (lf 1026943873429831776) (lf 8781695110963702595632) (lf 131404458745999)) (node (lf 6375989319) (lf 1117015860944044072) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 999897534573559844) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 3416479) (lf 8560027921910960783380) (lf 14429708439)) (node (lf 1466519) (lf 8265096191712208519192) (lf 15972810840) (lf 1466519)) (node (lf 8255168603) (lf 1116987273641852972) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 14899142750) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 878300893987373086) (lf 999883785980379162) (lf 87421577519247)) (node (lf 106115557187741) (lf 9297969746852769595420) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307766132901) (lf 7896161336625625464904) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889394241) (lf 74772696612872) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 999876089398771724) (lf 10000375941)) (node (lf 33538393350187) (lf 864793392365174842) (lf 13288128554) (lf 33538393350187)) (node (lf 98531217785703672605851654) (lf 1008900880973791272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623630434348) (lf 1112485874379390988) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3288440841) (lf 3440993) (lf 738668408778031118) (lf 3288440841)) (node (lf 4362477613) (lf 1144039662764933220) (lf 127555966140476) (lf 4362477613)) (node (lf 14295916691) (lf 7379481350381815316524) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 135805256138794) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 878297595049787416) (lf 8191201126827155750932) (lf 1269787)) (node (lf 3825541145) (lf 1134990677303492632) (lf 140753461313646) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 9297996781644673400884) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 1071984266676387944) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105563720745112) (lf 107213926793256) (lf 140747824168986) (lf 105563720745112)) (node (lf 139100905906333) (lf 7822320292945868685340) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608413863) (lf 963886876006727764) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956119745) (lf 846751502642413576) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 103363488743436) (lf 11208351879)) (node (lf 59927477723173) (lf 1008911878976176192) (lf 1062977062656868394) (lf 59927477723173)) (node (lf 48933166948361) (lf 98963563118632) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 12013649934) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004497941) (lf 3260781) (lf 8707709957593427836942) (lf 29139004497941)) (node (lf 417811) (lf 1144050657881211000) (lf 130849266401348) (lf 417811)) (node (lf 48934106587207) (lf 8265006130714777223212) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549845) (lf 1112516663926652988) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618172539877081226) (lf 85771235426332) (lf 9932832788) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 954848888546983964) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088606) (lf 9298113878533520130106) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023726655) (lf 8190984947447971807240) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 55528894308389) (lf 136348770959400) (lf 792723698934480932) (lf 55528894308389)) (node (lf 8523341855) (lf 8412724189696705167388) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755017) (lf 9371981935014948159574) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211529) (lf 999873890375893000) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 666609713483513868) (lf 1204357)) (node (lf 3154452519) (lf 1144021519279570988) (lf 122056797306916) (lf 3154452519)) (node (lf 12953575601) (lf 810734797835272222) (lf 12953575601) (lf 12953575601)) (node (lf 136904835899593) (lf 1144050653250650224) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 106507) (lf 3195205) (lf 1044912086343942156) (lf 106507)) (node (lf 26941189349391) (lf 116557561593940) (lf 999895880608448560) (lf 26941189349391)) (node (lf 1925315) (lf 1117002666804314152) (lf 1925315) (lf 1925315)) (node (lf 70926084202545) (lf 12013748250) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 6493947549655459119124) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 9297933715856727310360) (lf 127556637229126) (lf 9002857884217955877012)) (node (lf 66526426865737) (lf 9150548925446248644652) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956283625) (lf 13289021510) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551816850382935736334) (lf 107212853608476) (lf 1071941381091835930) (lf 10551816850382935736334)) (node (lf 68723839311925) (lf 7822203199355556839452) (lf 68723839311925) (lf 68723839311925)) (node (lf 55531981545509) (lf 1008911877164236864) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023841345) (lf 84671522357256) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 6936714439023520940044) (lf 1409359877)) (node (lf 89464347826474012186542088) (lf 900827139937992756) (lf 1044938474622779434) (lf 89464347826474012186542088)) (node (lf 1728707) (lf 9371720695450234617886) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 9127223304) (lf 16040943843) (lf 16040943843))) (node (node (lf 1171471) (lf 3293515) (lf 9445804899425009385484) (lf 1171471)) (node (lf 1071961176731410574) (lf 1135030260728823904) (lf 103359999148092) (lf 1071961176731410574)) (node (lf 6375989263) (lf 1117018059967332392) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 135801497583658) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346057) (lf 3383707) (lf 81368424202260) (lf 48929945346057)) (node (lf 1368215) (lf 9150539907251877609496) (lf 1062977062656868440) (lf 1368215)) (node (lf 16846151899) (lf 9372062976718496792620) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 16577790056) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592719) (lf 878307491057238046) (lf 891797394520850458) (lf 122608365592719)) (node (lf 103916399599773) (lf 8264979100320919928860) (lf 103916399599773) (lf 103916399599773)) (node (lf 1062977070778040484) (lf 9371900862525073948744) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926084087873) (lf 1062924286098227208) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1105927) (lf 3309867) (lf 6936768482219049484300) (lf 1105927)) (node (lf 24741897609229) (lf 963877535123947578) (lf 127550328864810) (lf 24741897609229)) (node (lf 1035945575462789314) (lf 1116987273641295912) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307900350637) (lf 12013633548) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 149536802701320) (lf 3391845) (lf 9445471634152094990350) (lf 149536802701320)) (node (lf 7583703081) (lf 1117019164512288870) (lf 8560289152679581302844) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 9297942734051098345516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 98418102403120) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707987) (lf 954870333587488792) (lf 891794094777991188) (lf 50031738707987)) (node (lf 12416622745) (lf 6420178592157042720796) (lf 12416622745) (lf 12416622745)) (node (lf 105785658223678075989245982) (lf 9298059832039456702516) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224768189) (lf 1153057310265835630) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123158188490904) (lf 107215269134376) (lf 792723697592254500) (lf 123158188490904)) (node (lf 9298023808194401632412) (lf 9150485866255372320796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266394278) (lf 9150611997831264501844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564758855778496) (lf 8707709954294892953608) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 9445579719443640451084) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1035935129564659776) (lf 1153052355081388074) (lf 97318390243469)) (node (lf 15638012103) (lf 1026922976333217832) (lf 15638012103) (lf 15638012103)) (node (lf 110620845065368920025317422) (lf 1071955127135223822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 3211631) (lf 999877188910612494) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 6346382606463792283672) (lf 15972810820) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 9298023798844391161900) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443416757) (lf 135802974158916) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025421) (lf 810733704162213916) (lf 127553281785876) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 85769423487004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193522637217880) (lf 9298185936127558189114) (lf 193522637217880) (lf 193522637217880)) (node (lf 141304358985967) (lf 6051171642093026263048) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88255274414894044026257412) (lf 878297596391964716) (lf 846766894463025188) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 9371954881531346681884) (lf 17114341567) (lf 17114341567)) (node (lf 62129454227529) (lf 9298185957018279116896) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195149) (lf 122054918258696) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 9445732839631948070920) (lf 155653)) (node (lf 99517413499013) (lf 954870334929666092) (lf 90165859614756) (lf 99517413499013)) (node (lf 17114325167) (lf 1035913683719208988) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 9298276029010826690656) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 4899282953) (lf 3277117) (lf 1044912086343778316) (lf 4899282953)) (node (lf 103915460010125) (lf 1135012668542779456) (lf 999895880608284720) (lf 103915460010125)) (node (lf 745549) (lf 954868679756480552) (lf 745549) (lf 745549)) (node (lf 140203773485231) (lf 12013699092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371656237060) (lf 3342703) (lf 108861181181966) (lf 83418980840616371656237060)) (node (lf 93091568007182266614972436) (lf 774702701744554008) (lf 1062977062656868420) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 900814490990870572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 122057803939908) (lf 974935) (lf 974935))) (node (node (lf 12684861595) (lf 878307490923020316) (lf 8707908119275567382548) (lf 12684861595)) (node (lf 35738222026797) (lf 6862963500321660567580) (lf 35738222026797) (lf 35738222026797)) (node (lf 6913040483) (lf 9298276008120105762874) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 78074452492296) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335431) (lf 3408153) (lf 81373255860236) (lf 1335431)) (node (lf 11745419399) (lf 963877534318641198) (lf 8781695104366632828964) (lf 11745419399)) (node (lf 12953559217) (lf 1134993975837786142) (lf 12953559217) (lf 12953559217)) (node (lf 136355080077512) (lf 806225706286743560) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1171595) (lf 3162439) (lf 127552744914956) (lf 1171595)) (node (lf 91277957943850287122137102) (lf 1008923977362178134) (lf 129754184122416) (lf 91277957943850287122137102)) (node (lf 7315497029) (lf 1117009263874179112) (lf 7315497029) (lf 7315497029)) (node (lf 111225898279995991999184944) (lf 1112519960179884058) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5838725143) (lf 3473785) (lf 9445426601454356086804) (lf 5838725143)) (node (lf 1515699) (lf 7379562404179991855128) (lf 8707908146763358076998) (lf 1515699)) (node (lf 103972048137830297584173128) (lf 9371954890327439704108) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284664) (lf 135804584968280) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12819095707) (lf 1135014318951071772) (lf 846761396904886298) (lf 12819095707)) (node (lf 68723570810925) (lf 9297942725255005323292) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930162274341) (lf 1035933474928508992) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023743041) (lf 7305649318299359805448) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8560027917512914272268) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1026927929504596020) (lf 557098) (lf 90067113590792198824411146)) (node (lf 97926681079912863791333380) (lf 9298167906335885885470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722662957) (lf 1044933528968298504) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86871016292486) (lf 3211609) (lf 8191020979543525720078) (lf 86871016292486)) (node (lf 35737416622121) (lf 125357412712548) (lf 108864268189756) (lf 35737416622121)) (node (lf 1671368) (lf 136347495825448) (lf 1671368) (lf 1671368)) (node (lf 2056419) (lf 12013207594) (lf 2056419) (lf 2056419))) (node (node (lf 84122774184073) (lf 3309953) (lf 1071938082556952596) (lf 84122774184073)) (node (lf 4362543157) (lf 8486529178191163850776) (lf 130856782774366) (lf 4362543157)) (node (lf 1826911) (lf 7896161322331974303790) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 16577839214) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953313433) (lf 107212987826206) (lf 1044919782925336602) (lf 12953313433)) (node (lf 139101174472885) (lf 9297996768450533867548) (lf 139101174472885) (lf 139101174472885)) (node (lf 61029942616135) (lf 1035937872975020104) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 792708307113869320) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 8191147079233580695564) (lf 4764852231)) (node (lf 33538393350181) (lf 1116999922454822970) (lf 15570108458) (lf 33538393350181)) (node (lf 48933166964805) (lf 1008901980485435432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135037413930598572) (lf 1112516660705427468) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403094675) (lf 3178857) (lf 1152999578522697742) (lf 10403094675)) (node (lf 105564995961004) (lf 138547794247792) (lf 13288128580) (lf 105564995961004)) (node (lf 16376307922) (lf 9371756731943835041836) (lf 16376307922) (lf 16376307922)) (node (lf 7852564533) (lf 1112518862144634928) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957989897410068490) (lf 107212585173016) (lf 1062930883168206868) (lf 85232590957989897410068490)) (node (lf 1116998273120764056) (lf 9150296715071022415900) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 140202833862815) (lf 9298023806540972556346) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 630578717441228808) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11208532131) (lf 123158389325864) (lf 11006197796) (lf 11208532131)) (node (lf 4362592303) (lf 954848890426392604) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243941) (lf 1144030862041284692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293443) (lf 891787498916200456) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3375377) (lf 8781713103371979554824) (lf 548871)) (node (lf 810742502000967812) (lf 1026927928967725100) (lf 1071946878650187812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 1116978477548830748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 108807751488355205487820872) (lf 9150621013826612281444) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 110511187370117) (lf 3408193) (lf 891789697939456012) (lf 110511187370117)) (node (lf 846773498580074636) (lf 954873081494143048) (lf 1153018270220582960) (lf 846773498580074636)) (node (lf 876635) (lf 1135012667535654952) (lf 876635) (lf 876635)) (node (lf 139654017663150) (lf 1062947928283119636) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516071190661) (lf 3539313) (lf 122055320911886) (lf 99516071190661)) (node (lf 103915996881045) (lf 1035911484024356888) (lf 1153051255569743940) (lf 103915996881045)) (node (lf 66526963769431) (lf 8412670155297269645356) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023639) (lf 129754385449028) (lf 2023639) (lf 2023639))) (node (node (lf 12684861589) (lf 963856091493089308) (lf 738675007189975066) (lf 12684861589)) (node (lf 33539064504349) (lf 8264916049926136627228) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 9371846814931498893376) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 6051198663690790535176) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597579) (lf 3244315) (lf 6493947545257412608012) (lf 1597579)) (node (lf 26940786647049) (lf 107214061568046) (lf 891809487940616234) (lf 26940786647049)) (node (lf 141300197695665) (lf 7895981169550786134046) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449960547) (lf 98415417835528) (lf 7449960547) (lf 7449960547))) (node (node (lf 5167620109) (lf 3293511) (lf 8560289126291302236172) (lf 5167620109)) (node (lf 131404458762415) (lf 1135024766928781398) (lf 8781650074967428808752) (lf 131404458762415)) (node (lf 1941709) (lf 117655261069352) (lf 1941709) (lf 1941709)) (node (lf 1007733) (lf 11006271524) (lf 1007733) (lf 1007733))) (node (node (lf 10671546515) (lf 3219847) (lf 738671708655091732) (lf 10671546515)) (node (lf 2023609) (lf 9371810764144247308312) (lf 14898937944) (lf 2023609)) (node (lf 103972048137830297449857048) (lf 9371972904725949218860) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523849851) (lf 140749501890648) (lf 8523849851) (lf 8523849851))) (node (node (lf 12819095695) (lf 107212987236382) (lf 891797393312874522) (lf 12819095695)) (node (lf 95509714830349899919622172) (lf 7379508363183486566428) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108474425509) (lf 9298276011418640646208) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590849) (lf 792708304429465608) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 846753699786473484) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1135006071473012788) (lf 130849266237482) (lf 90068884532267569981440010)) (node (lf 56630687899719) (lf 837764092583575592) (lf 56630687899719) (lf 56630687899719)) (node (lf 110016824881924623630630988) (lf 1112473779751305228) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1006739465) (lf 3211615) (lf 738668407033200654) (lf 1006739465)) (node (lf 62126769446959) (lf 1135032458745249859) (lf 1062952873400926268) (lf 62126769446959)) (node (lf 6107603027) (lf 1144050653250650152) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 122057803939882) (lf 1859763) (lf 1859763))) (node (node (lf 101715094446217) (lf 878288798956634136) (lf 9445525680646158417940) (lf 101715094446217)) (node (lf 4362543145) (lf 9150620972045170425880) (lf 140753058660456) (lf 4362543145)) (node (lf 52232909938719) (lf 7379535397975390371892) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889607277) (lf 1062971569863491678) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15100780697) (lf 1135014319085289502) (lf 127553684439066) (lf 15100780697)) (node (lf 103915996946589) (lf 9150449837458353291292) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608643271) (lf 1144024264971518024) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751841) (lf 8781442887394336833544) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 846753700323491852) (lf 11208302727)) (node (lf 59927477755949) (lf 900827140743299136) (lf 1044957166320730154) (lf 59927477755949)) (node (lf 48933166964745) (lf 1135002771930857512) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413527748780) (lf 1112519959240359948) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 9445525677347623534606) (lf 7748434236364146507923)) (node (lf 434227) (lf 1135043454868357240) (lf 720964) (lf 434227)) (node (lf 134154714497172) (lf 9150422824656682041388) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712114389) (lf 12617932860) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043492070650799079562) (lf 1144021517937393688) (lf 108861583835156) (lf 8043492070650799079562)) (node (lf 67623924883483) (lf 783712100156768284) (lf 67623924883483) (lf 67623924883483)) (node (lf 1008928926708973726) (lf 8486457139288823463994) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1153060609204256956) (lf 7305541231908302716936) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 29139809902627) (lf 126456924258344) (lf 1071946878649974820) (lf 29139809902627)) (node (lf 4228341791) (lf 8265105201110486532124) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642343) (lf 9298167937122211463254) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 8707754990291166740488) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 78074720927756) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1135001673426501676) (lf 999889283538681892) (lf 8412526040113556504708)) (node (lf 11806492703664571351088) (lf 9372062967922403770396) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 136904835916005) (lf 1117019159479058534) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 900803497552822404) (lf 3522881) (lf 9445624755439914237964) (lf 900803497552822404)) (node (lf 1062952877763625100) (lf 963886881576763476) (lf 8781541988576371720240) (lf 1062952877763625100)) (node (lf 1925325) (lf 1026930672914726952) (lf 1925325) (lf 1925325)) (node (lf 62129856946225) (lf 135800021352474) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 140747018862606) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 7895981166252251250712) (lf 1062958370959065158) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 9371900847131911159852) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943288) (lf 140754065293380) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 84668301262874) (lf 1302559)) (node (lf 68723570860061) (lf 9297933718055750565916) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 9298113881832055013440) (lf 1876069) (lf 1876069)) (node (lf 70927023841401) (lf 81372987424776) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 8707556834106585333772) (lf 7158066364012550996100)) (node (lf 89462576903014139050622984) (lf 837768496066019380) (lf 103358656905258) (lf 89462576903014139050622984)) (node (lf 565315) (lf 774706004842872862) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 891787497708085256) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3195211) (lf 8781695091172493295628) (lf 918828891447050372)) (node (lf 855780697969049742) (lf 123158389456992) (lf 8781713125362212110384) (lf 855780697969049742)) (node (lf 7449731143) (lf 1135030259721961512) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1062947929356861476) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 3441021) (lf 8707601874500905631764) (lf 14429642887)) (node (lf 1564839) (lf 8412670144302153367576) (lf 17180917848) (lf 1564839)) (node (lf 6376087579) (lf 1135001672419770412) (lf 6376087579) (lf 6376087579)) (node (lf 8255135803) (lf 16577708126) (lf 8255135803) (lf 8255135803))) (node (node (lf 105014032031887) (lf 837756401438113822) (lf 1044919782925172762) (lf 105014032031887)) (node (lf 139101174472891) (lf 7084387479601361141788) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705812644005) (lf 8412670170690432434248) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926621089889) (lf 9127149576) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 1062926485121482764) (lf 11074117765)) (node (lf 26941055131661) (lf 878307492936286266) (lf 999907975236206634) (lf 26941055131661)) (node (lf 127008023060679) (lf 1026915279751708712) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824868412175078228012) (lf 1112492471449255948) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1225005487863463944) (lf 3490145) (lf 90169483231246) (lf 1225005487863463944)) (node (lf 7583703085) (lf 126453166243942) (lf 129754989428796) (lf 7583703085)) (node (lf 14698602707) (lf 8264925065921484406828) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 130849266098218) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 878300893584719896) (lf 8560136008302017871892) (lf 32437673631771)) (node (lf 8120639529) (lf 1143997876692451352) (lf 8781713156148537688168) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 9371783757939645825076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020102025499227619388) (lf 1071986465699643500) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 123155906789528) (lf 107214061027368) (lf 8560289133987883630618) (lf 123155906789528)) (node (lf 7084401006900703232156) (lf 8412616103305648078876) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526599) (lf 9150548947436481200212) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410592) (lf 103363220307976) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 8560136003903971360780) (lf 13355835527)) (node (lf 59926403915789) (lf 1008913531800387648) (lf 1071984262045827114) (lf 59926403915789)) (node (lf 57729259970569) (lf 1135006070465789992) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856897071) (lf 9530433550) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190542357) (lf 3309933) (lf 9445579720543152078862) (lf 46731190542357)) (node (lf 1482931) (lf 1144052853146370172) (lf 14898937924) (lf 1482931)) (node (lf 52232775721031) (lf 8412580083304722071596) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 1071960077420576828) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 107212853018652) (lf 1044916484390453268) (lf 1286173)) (node (lf 138001394393243) (lf 1008892084880736284) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 1008908578629353530) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747998) (lf 8559919828922833928200) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 55528894341157) (lf 136352529055784) (lf 96768029491236) (lf 55528894341157)) (node (lf 12953575611) (lf 1008892085954936860) (lf 12953575611) (lf 12953575611)) (node (lf 66527500754985) (lf 1117010363386036310) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293449) (lf 1044909887320686600) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 6493920523659648335884) (lf 1335429)) (node (lf 6912548903) (lf 878300895061114926) (lf 127554355527716) (lf 6912548903)) (node (lf 141300197744817) (lf 864777994169024542) (lf 141300197744817) (lf 141300197744817)) (node (lf 136355080093924) (lf 1144052852273938544) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 122891) (lf 3227973) (lf 1062926485121859596) (lf 122891)) (node (lf 61026184060971) (lf 116561319690324) (lf 1062946276331159600) (lf 61026184060971)) (node (lf 1925339) (lf 963886874261880872) (lf 1925339) (lf 1925339)) (node (lf 70926084186217) (lf 16577151002) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230220957885309060) (lf 3375481) (lf 693635711039127572) (lf 7822230220957885309060)) (node (lf 516153) (lf 7822230218754297856024) (lf 129755660517446) (lf 516153)) (node (lf 48933972287513) (lf 9371909854331165917228) (lf 48933972287513) (lf 48933972287513)) (node (lf 136905641238713) (lf 1112516664597741638) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613777399822) (lf 1116978478823964700) (lf 7305703371390492999706) (lf 10551960982613777399822)) (node (lf 35738221912093) (lf 8264925057125391384604) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930430971973) (lf 9150593972437638709312) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808625) (lf 9445426594857286320136) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 738667309266403340) (lf 2483101701)) (node (lf 89464347826477860678582280) (lf 954870335466537012) (lf 1062952873400696874) (lf 89464347826477860678582280)) (node (lf 1859779) (lf 7822320294045380313118) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 12013600776) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080497671) (lf 3342667) (lf 6936642382528994508814) (lf 2080497671)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 12617023548) (lf 1071961176664227982)) (node (lf 7449731087) (lf 1135032458745249832) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 103366105989162) (lf 2056439) (lf 2056439))) (node (node (lf 48929945329673) (lf 3408255) (lf 81369766379540) (lf 48929945329673)) (node (lf 2023591) (lf 8265105198911463276568) (lf 1153049056546455640) (lf 2023591)) (node (lf 14967070875) (lf 8412526041208705155118) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 15839158380) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 954870333990141982) (lf 108861986488346) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 8412553052910864777244) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099005867797004452) (lf 963880278936961096) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 116061638510497148659695712) (lf 1071931485487185928) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 792710504794947596) (lf 1006706695)) (node (lf 59926403964965) (lf 1026922978950807610) (lf 129749620555818) (lf 59926403964965)) (node (lf 963880284776317062) (lf 1135001672419213352) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127639725) (lf 16577036300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3457381) (lf 846754799298101262) (lf 1204243)) (node (lf 7583834161) (lf 1135033563021803622) (lf 9445732868219250393148) (lf 7583834161)) (node (lf 1744981) (lf 6862999537914772619308) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 135801497747504) (lf 8389566565) (lf 8389566565))) (node (node (lf 85231410240267290920763402) (lf 963877532842246168) (lf 81369766592532) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 7895918118056491204636) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 1026919678603984948) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180221) (lf 5239505895649074839560) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1335331) (lf 109964249595944) (lf 846766893926006820) (lf 1335331)) (node (lf 9298010295745849426076) (lf 9298059818845317169180) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076843046387410583718) (lf 9298185950421209350228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157563659344150720) (lf 9445579717244617195528) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1122313) (lf 3506491) (lf 891789696731480076) (lf 1122313)) (node (lf 130304007577765) (lf 105562445316160) (lf 846773491532791856) (lf 130304007577765)) (node (lf 13490512009) (lf 1035930175722176552) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332567638062) (lf 806234503185203220) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980732527781374738436) (lf 3244399) (lf 1044913185855406094) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 7379400274593406222360) (lf 17180917828) (lf 1482805)) (node (lf 1108007568553951430) (lf 9371810775139363586092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 12013207620) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537050976269) (lf 878300893853155356) (lf 129752305074196) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 1116978477548240924) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17248821471) (lf 1035930176393625658) (lf 17248821471) (lf 17248821471)) (node (lf 141304358985951) (lf 639585916695986184) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88255274414894044227608580) (lf 878300894926897196) (lf 846766895805202468) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 8486529180390187106332) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 9298194964217533874272) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244301) (lf 127552476479496) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 8707908112678497615880) (lf 286725)) (node (lf 125906229502117) (lf 1008900883859898412) (lf 11006410788) (lf 125906229502117)) (node (lf 17114325151) (lf 9150620974244193681436) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 9372063005305799114848) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 40134926082057) (lf 3309885) (lf 1062926485121695756) (lf 40134926082057)) (node (lf 130304812884133) (lf 1135014321366990912) (lf 1044931877553078320) (lf 130304812884133)) (node (lf 876621) (lf 1026926274868150312) (lf 876621) (lf 876621)) (node (lf 140203773452463) (lf 16577101844) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 3441009) (lf 9445624756539425865742) (lf 99516071190675)) (node (lf 103916265447589) (lf 864774695634141208) (lf 1071984262045827140) (lf 103916265447589)) (node (lf 53332287348821) (lf 9150485875051465343020) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 135804584968260) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186389) (lf 900827138327379996) (lf 9445804903823055896596) (lf 103914386186389)) (node (lf 35738222026781) (lf 7084324429206577840156) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181475939) (lf 7822320312737077985344) (lf 7181475939) (lf 7181475939)) (node (lf 140204578824383) (lf 8707502788712033533960) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597575) (lf 3490073) (lf 8559955859918876213260) (lf 1597575)) (node (lf 15503581351) (lf 1026916381881040942) (lf 9445804912619148918820) (lf 15503581351)) (node (lf 141300197728433) (lf 7084324430306089467934) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925227) (lf 806229004821676040) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 3211591) (lf 129751768203276) (lf 1269899)) (node (lf 97318524477583) (lf 1026938375871692886) (lf 130853695766576) (lf 97318524477583)) (node (lf 5167947789) (lf 1135023662652096552) (lf 5167947789) (lf 5167947789)) (node (lf 13577380161132323242032) (lf 98417297096740) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10268893331) (lf 3506553) (lf 738671705568083988) (lf 10268893331)) (node (lf 1564857) (lf 8412580072309605793816) (lf 8781695123058330501190) (lf 1564857)) (node (lf 103971162662587912732344344) (lf 8486529189186280128556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933496) (lf 127555362160728) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966579355) (lf 1144000076588236828) (lf 103364428267546) (lf 14966579355)) (node (lf 68723570810909) (lf 9371729701549977747484) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328208785445) (lf 1116998268758130752) (lf 64328208785445) (lf 64328208785445)) (node (lf 70927023611969) (lf 90169080578056) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 8707601870102859120652) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1035935128759353396) (lf 122052099473450) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 1026907583976079390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 1112516660436992008) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95667109314694) (lf 3277145) (lf 6936669404126758780942) (lf 95667109314694)) (node (lf 3288719401) (lf 1117018061242564708) (lf 8707755018878469062716) (lf 3288719401)) (node (lf 1835212) (lf 138546787516456) (lf 1835212) (lf 1835212)) (node (lf 2056403) (lf 417834) (lf 2056403) (lf 2056403))) (node (node (lf 10268893321) (lf 125353654517827) (lf 792714902841458708) (lf 10268893321)) (node (lf 3825639465) (lf 1026904285441196056) (lf 140752387571806) (lf 3825639465)) (node (lf 69825498701911) (lf 8265096203806836424750) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 17181335680) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100797081) (lf 1116979578335592478) (lf 1062934181703254042) (lf 15100797081)) (node (lf 106115557073053) (lf 9371783744745506291740) (lf 106115557073053) (lf 106115557073053)) (node (lf 108203214782563847118798886) (lf 9150620998433449492552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 96766150443016) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 8560081960708442816524) (lf 4765048839)) (node (lf 26941055082509) (lf 1135009370007896122) (lf 15838576682) (lf 26941055082509)) (node (lf 57729259987013) (lf 1026916379263352872) (lf 57729259987013) (lf 57729259987013)) (node (lf 1067481769849749676) (lf 1062947927746248716) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 3211625) (lf 792711605648752654) (lf 14161191059)) (node (lf 12886352046) (lf 138551552344176) (lf 999907975236206660) (lf 12886352046)) (node (lf 14295908500) (lf 7084387488397454164012) (lf 14295908500) (lf 14295908500)) (node (lf 7852433461) (lf 103366106054716) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008792731) (lf 1116999920173121560) (lf 1071938082557165588) (lf 102815008792731)) (node (lf 1531963) (lf 9297870667660967264284) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 900822187572265018) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609606975676) (lf 6493884492663606050824) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15235063971) (lf 125353654517800) (lf 999889283538305060) (lf 15235063971)) (node (lf 4362592287) (lf 9150539909450900865052) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755045) (lf 9298276022413756923988) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 108860778528776) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3408145) (lf 9445804897225986129928) (lf 286739)) (node (lf 1026919682631049378) (lf 107213927350316) (lf 891802892078989348) (lf 1026919682631049378)) (node (lf 96718788228421268288241712) (lf 1134992876326748188) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807456308923179341512744) (lf 1117018059967430756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83572078723204) (lf 3440961) (lf 108861046964236) (lf 83572078723204)) (node (lf 1062952877965025444) (lf 109964249923656) (lf 108863462883376) (lf 1062952877965025444)) (node (lf 99740291233317385855844362) (lf 1144019866924613672) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139654017630382) (lf 1112518860265586708) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117110136316053) (lf 3359091) (lf 127552879132686) (lf 117110136316053)) (node (lf 134702859460757) (lf 83570400231448) (lf 13288276038) (lf 134702859460757)) (node (lf 53332287348761) (lf 954857686519414828) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 135805524607044) (lf 2039929) (lf 2039929))) (node (node (lf 12684861581) (lf 963877533110681628) (lf 90170288537626) (lf 12684861581)) (node (lf 68723570860085) (lf 8412490002516081475612) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 7896161332227578953792) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 6493920521460625080328) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335443) (lf 3277083) (lf 6936669403027247153164) (lf 1335443)) (node (lf 57727649128485) (lf 1116999921649516590) (lf 11811553322) (lf 57727649128485)) (node (lf 17248559289) (lf 8264916051025648255006) (lf 17248559289) (lf 17248559289)) (node (lf 8255299691) (lf 1112485874110955528) (lf 8255299691) (lf 8255299691))) (node (node (lf 81000834017453136196747268) (lf 3342663) (lf 8707863078881247084556) (lf 81000834017453136196747268)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 9445732861622180626480) (lf 131403519221903)) (node (lf 1679501) (lf 1117010363385823272) (lf 1679501) (lf 1679501)) (node (lf 958563) (lf 12013830180) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 3375485) (lf 90169885884436) (lf 14429642899)) (node (lf 1564851) (lf 900803495874592792) (lf 15570108504) (lf 1564851)) (node (lf 1794139) (lf 1035922479812231212) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 14898937907) (lf 8389615675) (lf 8389615675))) (node (node (lf 14966579343) (lf 878296495940796446) (lf 84668301475866) (lf 14966579343)) (node (lf 106115557187765) (lf 7822230220953321111580) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 9372062987713613070400) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525345) (lf 846751500763217928) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10000343173) (lf 3457321) (lf 76970377691148) (lf 10000343173)) (node (lf 1417261) (lf 1135014320561684532) (lf 140746078847018) (lf 1417261)) (node (lf 98531217821735768226848834) (lf 864785690750451752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630630956) (lf 98415686270988) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3288457229) (lf 3277151) (lf 6493992582353198022670) (lf 3288457229)) (node (lf 7583703087) (lf 1135032463510175844) (lf 1071960072789884988) (lf 7583703087)) (node (lf 14430150867) (lf 1144052852273938472) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 135804584968234) (lf 1728691) (lf 1728691))) (node (node (lf 12416393353) (lf 107212584583192) (lf 846758098370002964) (lf 12416393353)) (node (lf 4362543129) (lf 9298194924635115274264) (lf 130857722298476) (lf 4362543129)) (node (lf 69825364451359) (lf 8486340042399976734772) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492541) (lf 1071978769118249054) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15101075613) (lf 1144001176099864606) (lf 129752707727386) (lf 15101075613)) (node (lf 139100905971885) (lf 9298023790048298139676) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777095) (lf 8265105231896812109908) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751809) (lf 846751501300236296) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 7305757406889440149516) (lf 13355786375)) (node (lf 59926672416781) (lf 954870336271843392) (lf 1062971565098647594) (lf 59926672416781)) (node (lf 57729259986953) (lf 1144009971319816232) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 98415820701710) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3195245) (lf 103363622961166) (lf 1220629)) (node (lf 483379) (lf 1135043458626453624) (lf 122052099637316) (lf 483379)) (node (lf 16376307860) (lf 9297996777246626889772) (lf 16376307860) (lf 16376307860)) (node (lf 16712114357) (lf 16577429564) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618172539944263818) (lf 711654512359882780) (lf 8707754996888236507156) (lf 8043618172539944263818)) (node (lf 94905178124558541550665770) (lf 864776894657396764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621479582) (lf 954865383100809274) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 2089087) (lf 630578720528236552) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 9329049640) (lf 1153011673150603300) (lf 29140078370853)) (node (lf 8523341883) (lf 9150548916650155622428) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243913) (lf 1026938370301657174) (lf 62129454243913) (lf 62129454243913)) (node (lf 3383707) (lf 9445624753240890982408) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3490067) (lf 5682263784414951669772) (lf 1106053)) (node (lf 1026919682631049348) (lf 1135014320024813612) (lf 1062939679261392932) (lf 1026919682631049348)) (node (lf 106115691421873) (lf 9372080982320913285148) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608659657) (lf 1144040757645934694) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 109961364447366) (lf 3547567) (lf 9395961868) (lf 109961364447366)) (node (lf 8707709976289488437388) (lf 1008922877850550356) (lf 9445624775231123537968) (lf 8707709976289488437388)) (node (lf 1679499) (lf 1035937872303685672) (lf 1679499) (lf 1679499)) (node (lf 70926084202601) (lf 98416626171930) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957885309074) (lf 3506547) (lf 8560289127390813863950) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 8412490000317058220056) (lf 1153030364848652358) (lf 9002857885867424759956)) (node (lf 66526963769429) (lf 8265105209906579554348) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950812216) (lf 108863664357446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 1026906486276390940) (lf 10335109146) (lf 52228882915343)) (node (lf 35738221977645) (lf 9371720694350722990108) (lf 35738221977645) (lf 35738221977645)) (node (lf 57731139264581) (lf 9371900858127027437632) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023841393) (lf 8781316786604770230280) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1089541) (lf 3359007) (lf 9445426597056309575692) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 878304193998700596) (lf 103359999082538) (lf 89464347826477860678582308)) (node (lf 581699) (lf 9150359766565317345310) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 891811141637423112) (lf 15906726115) (lf 15906726115))) (node (node (lf 918828892453707914) (lf 3244363) (lf 9445777877827245113356) (lf 918828892453707914)) (node (lf 1071961176731410598) (lf 1117015862219309152) (lf 9445795912016963928112) (lf 1071961176731410598)) (node (lf 5302181903) (lf 1035953265466703912) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 1071955128611618852) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 8781388850795878055956) (lf 7895918115861830975622)) (node (lf 1564823) (lf 8486457120597125791768) (lf 1062971565098647640) (lf 1564823)) (node (lf 12765696389844703002650) (lf 1144008871808729132) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114833147) (lf 15570108467) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 878304192522305566) (lf 1071941381092048922) (lf 122606218076303)) (node (lf 103916399665325) (lf 7379535384781250838556) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079461) (lf 954873079682203720) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089857) (lf 999873890375516168) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 1071933684510441484) (lf 11074183301)) (node (lf 59926672416811) (lf 954865384912748602) (lf 1062958370958917674) (lf 59926672416811)) (node (lf 127007083520135) (lf 1035922479140667432) (lf 127007083520135) (lf 127007083520135)) (node (lf 110016824881924623227781164) (lf 98415686483980) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 149536802717708) (lf 3514795) (lf 8560027918612425900046) (lf 149536802717708)) (node (lf 4362477609) (lf 126456924340326) (lf 130854501072956) (lf 4362477609)) (node (lf 14430134419) (lf 783720900679024684) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 130853897093162) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738724379) (lf 878304192119652376) (lf 8707709960891962720276) (lf 50031738724379)) (node (lf 8120639513) (lf 711654505716105244) (lf 9445804950002544263272) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 9298023803242437673012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14020102025499227553852) (lf 1112519965682810988) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 123158188507292) (lf 107214463729704) (lf 8707908122574102265882) (lf 123158188507292)) (node (lf 9298023808194401697964) (lf 8486403079600620503068) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 9150593983432754987092) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124410560) (lf 8191201120230085984264) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 8707709956493916209164) (lf 13355901063)) (node (lf 59927477723149) (lf 1026926277485690944) (lf 1153049056546455594) (lf 59927477723149)) (node (lf 57730333745161) (lf 954865381221548072) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574767) (lf 16577052686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 3342701) (lf 891790796243107854) (lf 46732801155093)) (node (lf 1532083) (lf 1144052856904466556) (lf 15570108484) (lf 1532083)) (node (lf 48934106488855) (lf 864785693971841068) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 1112519962461585468) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944730714125) (lf 878296495806578716) (lf 1062930883168370708) (lf 15944730714125)) (node (lf 855787295844221082) (lf 1026906483658653724) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329689) (lf 9298167921729048674362) (lf 70925010329689) (lf 70925010329689)) (node (lf 115457138711704186634747966) (lf 8707493781512778776584) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88253503491431971867082756) (lf 138551552344104) (lf 8191147092427720228900) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 9150593952646429409308) (lf 12953575599) (lf 12953575599)) (node (lf 57731273269289) (lf 1144031961552912470) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326217) (lf 1062924286098604040) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 6936642381429482881036) (lf 1597573)) (node (lf 6912598055) (lf 878304193596047406) (lf 129753378816036) (lf 6912598055)) (node (lf 17248559295) (lf 954849988058611742) (lf 17248559295) (lf 17248559295)) (node (lf 128108541542600) (lf 9372081032898448162936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 221195) (lf 3260741) (lf 1071933684510818316) (lf 221195)) (node (lf 61026184060943) (lf 1117009268907638868) (lf 1071953475720118320) (lf 61026184060943)) (node (lf 1925259) (lf 1008922871206674472) (lf 1925259) (lf 1925259)) (node (lf 62129722695729) (lf 1112511164086730778) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080579607) (lf 3408249) (lf 693635712381304852) (lf 2080579607)) (node (lf 466983) (lf 8412526029114077249560) (lf 130855172161606) (lf 466983)) (node (lf 66526426865689) (lf 8412724198492798189612) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956185273) (lf 1071965574978715718) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10551960982613777367054) (lf 1116978477548462108) (lf 96767358402586) (lf 10551960982613777367054)) (node (lf 68723839311917) (lf 8412499009715336232988) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930430971941) (lf 9298167925027583557696) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808609) (lf 738665108498317320) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 7305649320498383061004) (lf 4630585349)) (node (lf 89464347826477860678565896) (lf 963877534721294388) (lf 1071960072789655594) (lf 89464347826477860678565896)) (node (lf 55531042054213) (lf 7896161313535881281566) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126030764565946594) (lf 9127780360) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 3154370575) (lf 3391821) (lf 7305577264003856629774) (lf 3154370575)) (node (lf 1450033) (lf 1144037463741677664) (lf 1044938474622844988) (lf 1450033)) (node (lf 15101173961) (lf 126451354222632) (lf 15101173961) (lf 15101173961)) (node (lf 2023651) (lf 135802302988330) (lf 2023651) (lf 2023651))) (node (node (lf 10330428896601853558792) (lf 3441023) (lf 9932455956) (lf 10330428896601853558792)) (node (lf 2023575) (lf 963853890657894424) (lf 1071986461069115480) (lf 2023575)) (node (lf 14698569883) (lf 7822257252446690033710) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 16577822828) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671595673) (lf 1026907585788018718) (lf 8707755000186771390490) (lf 10671595673)) (node (lf 139100906021021) (lf 8486340029205837201436) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008066820260004) (lf 8486529204579442917448) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510494949099438144) (lf 1152996279987814408) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 7305703363693911605260) (lf 4764803079)) (node (lf 33538124898317) (lf 102263910432826) (lf 130849266401322) (lf 33538124898317)) (node (lf 1035937878814244998) (lf 837765192095219752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127590605) (lf 999897532962947084) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1812111379) (lf 3359079) (lf 9529802766) (lf 1812111379)) (node (lf 106114751783085) (lf 1144040762276560998) (lf 8707908141265799938108) (lf 106114751783085)) (node (lf 48933972369477) (lf 7084360466799689891884) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 11811577904) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590831888008332066826) (lf 1008913529116033048) (lf 9932668948) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 8264852999531353325596) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 9298185932829023305780) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224653501) (lf 5460866824533992112136) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2885984291) (lf 116557561364520) (lf 90164517224484) (lf 2885984291)) (node (lf 9298023808193998979228) (lf 8265096193911231774748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266164902) (lf 9371972926716181774420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 74772696825864) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666164743) (lf 3522875) (lf 76971720081420) (lf 22541666164743)) (node (lf 103915728511117) (lf 107215269527616) (lf 103365904662576) (lf 103915728511117)) (node (lf 128106595147913) (lf 102262098051112) (lf 128106595147913) (lf 128106595147913)) (node (lf 110621361578709332299202606) (lf 98416223354900) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980840616371656237074) (lf 3260783) (lf 1062927584633323534) (lf 83418980840616371656237074)) (node (lf 33538661720085) (lf 6641539518842936737816) (lf 1044957166320730180) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 7822320301741961707564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 16576610372) (lf 991351) (lf 991351))) (node (node (lf 1279055281468375052) (lf 837755301926486044) (lf 130851816718356) (lf 1279055281468375052)) (node (lf 1126004372998078618) (lf 1134992876326158364) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 9150620990736868098106) (lf 1843423) (lf 1843423)) (node (lf 141304358887647) (lf 6493893499862860808200) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413499043) (lf 878304193461829676) (lf 103365099356196) (lf 99517413499043)) (node (lf 12819325087) (lf 1026906484464451612) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738633) (lf 1117015860944175200) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260685) (lf 129751499767816) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 8781695088973470040072) (lf 155655)) (node (lf 125905692565637) (lf 1008913530458210348) (lf 999889283538518052) (lf 125905692565637)) (node (lf 1581121) (lf 9298194926834138529820) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 9372081019704308629600) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 1071933684510654476) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 1144019867797536832) (lf 1062946276330995760) (lf 130303739076749)) (node (lf 876623) (lf 1035933474257109032) (lf 876623) (lf 876623)) (node (lf 139654017663206) (lf 999897533499818004) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626131) (lf 3457393) (lf 9530179598) (lf 99516339626131)) (node (lf 103916265447573) (lf 954846689523728408) (lf 1153049056546455620) (lf 103916265447573)) (node (lf 66526426882133) (lf 9371846803936382615596) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089207) (lf 127555362160708) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186381) (lf 954848892238331932) (lf 738675004102967322) (lf 103914386186381)) (node (lf 68723839311931) (lf 7822194192156302082076) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 900825486107148352) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106334) (lf 9445372551661757775880) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3162395) (lf 6051225687487578062860) (lf 1204363)) (node (lf 15503515783) (lf 1026927929101942830) (lf 846773490995822634) (lf 15503515783)) (node (lf 17248559293) (lf 7379472335485979164702) (lf 17248559293) (lf 17248559293)) (node (lf 7449976939) (lf 806234502379896840) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3227975) (lf 130851279847436) (lf 1155085)) (node (lf 131403519221927) (lf 117660831318102) (lf 140749300564016) (lf 131403519221927)) (node (lf 7315496973) (lf 1008923970718318632) (lf 7315496973) (lf 7315496973)) (node (lf 13577380161132323209264) (lf 135800692441124) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10671562903) (lf 3539321) (lf 738671707312914452) (lf 10671562903)) (node (lf 1515687) (lf 864774698855563288) (lf 8781713137456840015942) (lf 1515687)) (node (lf 103972048106303450790821912) (lf 1026915280557473836) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153058410315186360) (lf 129754385449048) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671546511) (lf 1144021518205829148) (lf 8560136011600552755226) (lf 10671546511)) (node (lf 68723570745373) (lf 6862999529118679597084) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280612) (lf 1135012667536048192) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590897) (lf 8707601867903835865096) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4630683653) (lf 3375401) (lf 8781388846397831544844) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 107214464221236) (lf 127550328700970) (lf 90068884532267570048622602)) (node (lf 97926681115943859833552900) (lf 1116979577060458526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930605) (lf 1062947927477813256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95668115988618) (lf 3490139) (lf 693632412504244238) (lf 95668115988618)) (node (lf 62125695688745) (lf 1117018065000661092) (lf 12617187388) (lf 62125695688745)) (node (lf 1835208) (lf 139646433361960) (lf 1835208) (lf 1835208)) (node (lf 2056371) (lf 2023466) (lf 2056371) (lf 2056371))) (node (node (lf 10268876937) (lf 702645114081869848) (lf 96766955749396) (lf 10268876937)) (node (lf 3825639449) (lf 9298185917435860516888) (lf 129757942218856) (lf 3825639449)) (node (lf 53332690001951) (lf 954858786031042606) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 17181892736) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15101075615) (lf 1116999920575774750) (lf 1071941381092212762) (lf 15101075615)) (node (lf 139101174472877) (lf 7822284264148849655836) (lf 139101174472877) (lf 139101174472877)) (node (lf 108203214755541699262988326) (lf 1117002666804641864) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969537) (lf 8560081958509419560968) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9597689991) (lf 3473717) (lf 8707655913298387664908) (lf 9597689991)) (node (lf 59926672416805) (lf 1135014320964337722) (lf 15972810794) (lf 59926672416805)) (node (lf 40136939708425) (lf 95665028186152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930401964) (lf 1112518859728715788) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10403111059) (lf 3309929) (lf 96766553096206) (lf 10403111059)) (node (lf 12886352044) (lf 139647305891952) (lf 1071965570347876420) (lf 12886352044)) (node (lf 134154714497172) (lf 7822257251347178405932) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980582645) (lf 135802303053884) (lf 16980582645) (lf 16980582645))) (node (node (lf 120407060603027) (lf 1134990678310223896) (lf 1153002877057794068) (lf 120407060603027)) (node (lf 33539064422427) (lf 9371657643955939688476) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 9298059835337991585850) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606910140) (lf 6936606350433440595976) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1017911383462019235) (lf 125357412614184) (lf 1044925280483098660) (lf 1017911383462019235)) (node (lf 8523358271) (lf 9298113862040845713436) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498697) (lf 9372081013107238862932) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326211) (lf 8191246156226359771144) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3440913) (lf 5460875833932270125068) (lf 548883)) (node (lf 1026915284114751620) (lf 1116987274916986924) (lf 108862657576996) (lf 1026915284114751620)) (node (lf 11806492703664705601584) (lf 1144000075715706908) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 108807751488355205487591464) (lf 1144039658134306916) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 900803497552822404) (lf 3473729) (lf 8560181039900245147660) (lf 900803497552822404)) (node (lf 1062946280693858444) (lf 1117002671837872200) (lf 8191246178216592326704) (lf 1062946280693858444)) (node (lf 1679555) (lf 954873077803057192) (lf 1679555) (lf 1679555)) (node (lf 62129856946281) (lf 1153019920830693396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136348821) (lf 3391859) (lf 129751902421006) (lf 117110136348821)) (node (lf 134702322458773) (lf 1116976278524985368) (lf 999907975236354118) (lf 134702322458773)) (node (lf 66526426882121) (lf 9150539918246993887276) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926621024345) (lf 130853897093188) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 103914386137229) (lf 1008892087766876188) (lf 84666959085594) (lf 103914386137229)) (node (lf 33539064438813) (lf 774704905331245084) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772442787) (lf 954868681635692608) (lf 15772442787) (lf 15772442787)) (node (lf 9408965512754617893054) (lf 6936642379230459625480) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3293467) (lf 693631312992616460) (lf 1597587)) (node (lf 57727112224777) (lf 1135014320159031342) (lf 1044931877552914474) (lf 57727112224777)) (node (lf 17248559281) (lf 8412490003615593103390) (lf 17248559281) (lf 17248559281)) (node (lf 7449960491) (lf 846775145363636232) (lf 7449960491) (lf 7449960491))) (node (node (lf 774704907278172292) (lf 3490121) (lf 9445732841830971326476) (lf 774704907278172292)) (node (lf 131403384938639) (lf 1026943869671735392) (lf 8707908134668730171440) (lf 131403384938639)) (node (lf 15906480269) (lf 1026943867054456872) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 16577232932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546503) (lf 3391869) (lf 8191093040436098662420) (lf 10671546503)) (node (lf 1466535) (lf 7896161310237346398232) (lf 15838576728) (lf 1466535)) (node (lf 6376087635) (lf 9150620983040286703660) (lf 6376087635) (lf 6376087635)) (node (lf 8523833435) (lf 14899634270) (lf 8523833435) (lf 8523833435))) (node (node (lf 14966841503) (lf 783713205909569566) (lf 10335322138) (lf 14966841503)) (node (lf 106115557187757) (lf 7896017197248293535772) (lf 106115557187757) (lf 106115557187757)) (node (lf 134706081112293) (lf 9372081002112122585152) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525313) (lf 891787497708011528) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074084997) (lf 3522857) (lf 9395585036) (lf 11074084997)) (node (lf 26941055131685) (lf 1144021519816441908) (lf 108857557303338) (lf 26941055131685)) (node (lf 98530627489893313900199942) (lf 900814488306286632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016382146554406048989228) (lf 135799081615372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288457225) (lf 3318163) (lf 6936714440123032567822) (lf 3288457225)) (node (lf 3288703017) (lf 1144039659006836836) (lf 122058407919676) (lf 3288703017)) (node (lf 14698586323) (lf 7084333445201925619756) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 127555362160682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828746454143238280) (lf 878296495538143256) (lf 103364025614356) (lf 828746454143238280)) (node (lf 8120705081) (lf 1116976278525575192) (lf 140753327095916) (lf 8120705081)) (node (lf 69825364418591) (lf 837768494254080052) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020102025499227619436) (lf 1062977067421630568) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15101075609) (lf 1144021518340046878) (lf 130852219371546) (lf 15101075609)) (node (lf 139100905971869) (lf 9371810766343270563868) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407277777063) (lf 8412679184486756958292) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224555201) (lf 7305757404690416893960) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 846753701665669132) (lf 10134610055)) (node (lf 33538124849165) (lf 963877535526600768) (lf 1071978764487606314) (lf 33538124849165)) (node (lf 57730333745221) (lf 1026919677798285352) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574827) (lf 9529876494) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004465171) (lf 3244397) (lf 8560136005003482988558) (lf 29139004465171)) (node (lf 417827) (lf 1144050654123114616) (lf 129749620555844) (lf 417827)) (node (lf 1761367) (lf 7822284272944942678060) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1044938479656304700) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 878288799225069596) (lf 9445624759837960749076) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 900805692213231644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 9150539925943575281722) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023726687) (lf 76974940848136) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 13087146024) (lf 6936768495413189017636) (lf 55528357437477)) (node (lf 8523341871) (lf 9371909845535072895004) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243881) (lf 1035945569556414550) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178761) (lf 9127526408) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3522835) (lf 6051198665889813790732) (lf 1138821)) (node (lf 1368103) (lf 1144008872681259052) (lf 1071946878650351652) (lf 1368103)) (node (lf 12953575613) (lf 783713199668396062) (lf 12953575613) (lf 12953575613)) (node (lf 136904835915977) (lf 1135043453861691504) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109961364447364) (lf 3178821) (lf 999876089399148556) (lf 109961364447364)) (node (lf 1433647) (lf 1026937272601968724) (lf 11811881008) (lf 1433647)) (node (lf 1794243) (lf 109958679560232) (lf 1794243) (lf 1794243)) (node (lf 62129856913457) (lf 10335182874) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 3539315) (lf 8707908115977032499214) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 9150359763266782461976) (lf 122059079008326) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 8412679162496524402732) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643491687329514818043960) (lf 13288128563) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 52228882882575) (lf 85771236016156) (lf 1044919782924959770) (lf 52228882882575)) (node (lf 35738221977629) (lf 6862972507520915324956) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930162520133) (lf 9371909865326282195008) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841377) (lf 6493947543058389352456) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 872488965) (lf 3440927) (lf 6493992581253686394892) (lf 872488965)) (node (lf 89464347790445215167578120) (lf 878307492533633076) (lf 12616957994) (lf 89464347790445215167578120)) (node (lf 1630403) (lf 9297933719155262193694) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 98415418212360) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046286980775231620) (lf 3260747) (lf 8781713105571002810380) (lf 7527046286980775231620)) (node (lf 1071953480082833550) (lf 1117015865977405536) (lf 891816085010546748) (lf 1071953480082833550)) (node (lf 7449862223) (lf 125351842578472) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 98418102239274) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 3359103) (lf 792714901499232276) (lf 1253401)) (node (lf 2023615) (lf 954846691403137048) (lf 1153043558988234840) (lf 2023615)) (node (lf 14967070931) (lf 9298276000423524368428) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 15570722920) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218043535) (lf 864777999202385950) (lf 1153006175592677402) (lf 122606218043535)) (node (lf 139100906021045) (lf 7822257242551085383708) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008067021611234) (lf 9150539933640156676168) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 1044909887320309768) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 738671712145571973) (lf 3260715) (lf 1152998479011069964) (lf 738671712145571973)) (node (lf 33538124898341) (lf 954870335869190202) (lf 720938) (lf 33538124898341)) (node (lf 127008023044231) (lf 94565516541992) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639781) (lf 135799081828364) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 149536802717704) (lf 3375461) (lf 8707601871202370748430) (lf 149536802717704)) (node (lf 62126769446953) (lf 1117019160754192486) (lf 140750105870396) (lf 62126769446953)) (node (lf 14698569875) (lf 9150368781461153497132) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 135805658841130) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673615379) (lf 878307490654584856) (lf 8781496937186935144468) (lf 32437673615379)) (node (lf 12953526453) (lf 6346391615862070296604) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424395685918) (lf 7896107282434980642868) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14020102025498824900668) (lf 1153052358504087662) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 123158188507288) (lf 107214866432040) (lf 9445777885523826507802) (lf 123158188507288)) (node (lf 9298023808194401697948) (lf 900805694897848348) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266394310) (lf 1026937270790029396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124213952) (lf 8560136001704948105224) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 8781496932788888633356) (lf 13356032135)) (node (lf 103915728511141) (lf 1026927930309902400) (lf 1071986461069115434) (lf 103915728511141)) (node (lf 12101532535098123534344) (lf 1008908577555300392) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 110621361578709332567834702) (lf 1044933529370951694) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801187861) (lf 3162479) (lf 9530015758) (lf 46732801187861)) (node (lf 1466531) (lf 702645107438092312) (lf 15838576708) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 9150449846254446313516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 108863664209988) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537051025429) (lf 783712106397941788) (lf 122055723565076) (lf 33537051025429)) (node (lf 1126004373065261234) (lf 1035913683047612444) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1585337444088922200) (lf 9150611983537613340730) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 115457138711704186634616894) (lf 9445363544462503018504) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274378863047984037892) (lf 139651063988264) (lf 8707655926492527198244) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 9298167905236374257692) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642341) (lf 1026943867859796064) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 1152996279988191240) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 666609715228344332) (lf 1138823)) (node (lf 11745419427) (lf 878307492130979886) (lf 130852890460196) (lf 11745419427)) (node (lf 106115557171377) (lf 1008893184392364062) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020816129425608) (lf 2023475) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 352267) (lf 3293509) (lf 1152998479011446796) (lf 352267)) (node (lf 61026049810447) (lf 1135023667417153620) (lf 122057602613296) (lf 61026049810447)) (node (lf 1053962173263921290) (lf 1026937269984591912) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 70926084186161) (lf 1112516661644951578) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5838675991) (lf 3424633) (lf 84672327663636) (lf 5838675991)) (node (lf 319511) (lf 9297969744653746339864) (lf 140750776959046) (lf 319511)) (node (lf 66526963769369) (lf 1008900882047959084) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284712) (lf 1466456) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671579287) (lf 1116999920441557020) (lf 8560081968405024210970) (lf 10671579287)) (node (lf 68723839311901) (lf 783712104586002460) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731139018789) (lf 9371954901322555981888) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023808577) (lf 6493992579054663139336) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 90169349013516) (lf 1409392645)) (node (lf 32438747504683) (lf 1008913530995081268) (lf 108856349327402) (lf 32438747504683)) (node (lf 97926681115943860034904130) (lf 9150539910550412492830) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1941613) (lf 16577003528) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 3359063) (lf 666610816082149390) (lf 81605370723245044522893318)) (node (lf 26941189365801) (lf 1035953271707844708) (lf 1062952873400762428) (lf 26941189365801)) (node (lf 15034056904) (lf 1117019159478976552) (lf 15034056904) (lf 15034056904)) (node (lf 2023635) (lf 12013043754) (lf 2023635) (lf 2023635))) (node (node (lf 10330573028832560988180) (lf 3473791) (lf 1044916484390076436) (lf 10330573028832560988180)) (node (lf 9076653869361316282518) (lf 9150548914451132366872) (lf 127558247841886) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 864786793483468846) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 15972810803) (lf 17114816731) (lf 17114816731))) (node (node (lf 12953313437) (lf 1026927928028200990) (lf 9445624763136495632410) (lf 12953313437)) (node (lf 106115557138605) (lf 837755300114546716) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008067021611172) (lf 1026930673720262728) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304359002361) (lf 792708305771692040) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1543626759) (lf 3440943) (lf 792710506137124876) (lf 1543626759)) (node (lf 59927477723179) (lf 107214866874426) (lf 140746079010858) (lf 59927477723179)) (node (lf 1035945575395639430) (lf 864786790262095912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 1112511163147206668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82814444134824463330082835) (lf 3408231) (lf 1044913185855193102) (lf 82814444134824463330082835)) (node (lf 105564995961004) (lf 136348770959472) (lf 9445777904215524180028) (lf 105564995961004)) (node (lf 64327403610181) (lf 7822230229749414133804) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 12013928496) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897477251082) (lf 1026904287253135384) (lf 999880487445495828) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 8412426952121298173980) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 1135006070466281524) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 5682227753418909384712) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2886000675) (lf 116561319460904) (lf 891802890870800420) (lf 2886000675)) (node (lf 1564735) (lf 8412670146501176623132) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 1117009263874408532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195139) (lf 9127362568) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2751668233) (lf 3178813) (lf 9395798028) (lf 2751668233)) (node (lf 130304812916909) (lf 1116998270033264704) (lf 8707709976285125509168) (lf 130304812916909)) (node (lf 15638012041) (lf 1116994970222805032) (lf 15638012041) (lf 15638012041)) (node (lf 110621361574202983892762670) (lf 98416223518740) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 1152999578522910734) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 6862900447727854010392) (lf 1071978764487606340) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 7896107278036934131756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040503) (lf 1466436) (lf 1040503) (lf 1040503))) (node (node (lf 10537361557) (lf 878304192388087836) (lf 140747421515796) (lf 10537361557)) (node (lf 1548349) (lf 6420241642551826022428) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 1116994970223247418) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887615) (lf 6936615357632695353352) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125905692565667) (lf 864785695783780396) (lf 8707709969688055742500) (lf 125905692565667)) (node (lf 17114325179) (lf 9150611967044938924060) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 1135030259722092640) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293453) (lf 130851011411976) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p38426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc341be83d6956b167c9c84a7194e21c14391857f287129c63938ab514e24a9a55ac7270afe1f6a538c57d287a29c49ed8ab4a8970284a259060a8ab02940518329064a06ea4e2c9b713921eac4e2544ba82605d48a348bb91761232a0cd413014250621bac3fd06e95066830817924f9504e052919c94270fe421849678e0a1c8a393c495098a028c873944b12ce284c0e681cf038e125426192a7014a005c00f80cb0e4e515c3d38ae728322704a0e94552825515e0528017003e26cc4cd89c5283a2984a2ac153011a3e5a393c70506be1c9c23f8fc4a8a3439c88cc0cb1f89292e0658fc89427028483049af856e26ba4b3c49512ce131405080a320220294815857d038e418c0ca89c892cf51440528017004e50e40e681cf038e26844b389c90152284c1d783bf14ca292c088815301e24462a29c7050e4d514624a84c52806299405281cd038e26844e481532339513e2c084c4a89b071c262544b8b0250e24bbc96d017a25daa24c1cd0989511e15982250d0d2b8e571893691db24ac47653898e0a4e22a22c3612711510e330828e95df11842614ae78f261e9c57349b395de1e5456f436f85da054c1b749a985da0dba48fd4410f2250743e289b3138227141c386fd069e1b4c206888d1242247c3898605135151061f083e7136650744e6543f927224daa1eca7114fd50ee299819502b922664958898a8731254262543782ba50d641387f6a867200444388a090cb2484432543181ea0c0243ac93910e9285e20082b293ff285c4ff879f141d40560548153202950be2d486cea85b03c4411c82306014fde38293f6a8571b143b2542988061a2245fc6fd0dae13dc38b8ae3117d509e3798316a84b16cc108541d87fe5072180c2eb0601508e38387350f0d50864c087b5132d507e17983c306ae1bcc18a4ae39272246a53dcae30f561e9c53d4ae395c61ed4541540b86a61bf4a05484d92122132a0ec0a528370bd43a0837ca83326843d38996a82f0acc1938430a82b248448f541394ca1e9c52e54118dde1d92a07c21105250c661798318a81b03d403f8f8aa807029417a9402a81708ec38b9409909a2424491540790c62472538d40715721eac53854078f521edc5414a05940a1ea450948938de61d923f5c7eb112550162c385b6a8070fcc1ba54018e0a1ba49ff83270e41243638286ed06b61c82411c823027d1fb63f6890d0d5d208e4318822a7ff161c2ed53fd9116218e4988862a7f71d043c5486b8fda21ac19053f9911a212e490884a91bb24e446e53f78dce1c82483c909120d4fd6363833ea7e71cd436753f18b9e0cfa9f7c6f7062d4fb6444840aa7d71c1c201878b0f1a1b1c9f4c2a7067d209639a876104fe1d923f4c7e910494f9e17a87070e821b3a189c2f306250c5e1798316a7cb028401480170422083c1e68290a7bb02849ee93e3a7c248c41399048a7c3096412d9066a7bf2bac577879914fd489e13a922686db0bb41b653dd814247668fb903704c247629edc7b115d54f6625382610c5219429ebc939117d3e9e39a878885730ae47d38f7504b63d8a7d3c2b904e609647dc42b981423d847ce82611f4d0ade15b833305714f5640f80faa7a704a40a753d183c608a240fc89d0ed723fc40f431185e60c423b3c76b0d661d9a9e7c2f50e760dea9e6c70b0252133427e53cb85ea0dd2592cb27164a190459449e18de21da24eec9e113e214544ee4c9d8e0a32729e4c709044216342ec45bf8d661b1427345b98b721ad42df53c789c243029e2cd9f1c021ed470253c39b4a385c3cc8e18a7831bd42db53bf8f920fe43c553bd80a64db29ddc14f031306249dcc0a100a202c2473c42b08360cfa306c89f0c1a1f963f288e6a76f028414384af00a602ca9dac8ef1137246444d53b3866610c2461c35f0e4d217e44c892b11850a8e151832110be2484437445d886e1172658c59b167f1a6c70644ed967e0cd43c644e589ca1adc2764cad8d661b142714b4184f202ca59fc70709fa1b143c34b3196622ce459f85051681329e1b08726993b0d843924b3b8a1632b465885051945142e2858ca70a0e3272285c50b0a2a326a598cb2f1676141c5984b2f8a16145459753b1814603129d7c57d0add4eb611285870bb14eae374871ea75304c42b3840509fa1b143c553a78d3a4e729b6c0a126d9091604f8244a74b24a442853a3838213129d0c5e109014e7e21984a30b3600f4221539d8946166c327539b8866168c22153998866128c2d1804908854e5e37786ce90b31f9442c53958c66127a9c9c4ab09894e460248433088607e49c7c89f1087233c421538d8c661992429c92b10a54dc69b88852a71718bc14d8244a7131b9c391490f9262243a451c92911454e1e41e892b0fe14e16011801b01214e0e349864ea70318a4327537f8642218449c886aa62b119c98a537d895a130a9bdc85112521fda9bcc4ab09854da6202873526d14dde13d8664a6eb1fdc401c92910054dce0a2833e904f24a44135371925620129b7c8f3119e1ffa9b6c4ad01654dae3fd883f923220fa469c8d511a513de26484f6a6d31c1c2b187c10f154d9e1ff874106f14d96383868526c708942ef5361a6c2384c2fd8cbea6c3178c2f48cc2a6bf178c2f38dc6a6bb178c2c185a6a6b704a427e535986860e0420653578b061712388c6fd0e21) (ReplayFast.packedGroup 6 0x1112223c433088d10fe219843e888710cc22144f78e0613da38ac6fd0e291c4e37e87128e2f1bf438b44f98e0613e23bbc6ff0eed1dce37f87728eeb1bfc3ba4163813a058a0adc09d02b5058604e816082bf02740af444d886a1132228c43508a123562f2935e82bb02740ae42ff85d60bfa181c2eb060502fe04d80be889f10d422748b587c24d62056c0990159225617a945c8fbf22543ef487d912a21f2427c895109d20ce44a8832910f248445a48179242205a3f3c8870fcd216e443885a908b221c4224831910e20c2404c887101121ce4958872802724ac009483d925620f229ac8d50a69037e46a80de9183235446048af91aa22ba409c8d51025236648488da9023242440844a9926212a2467c931125d232649888d890ef24c443b485d9272217241ac9391069231e4678942910b233c44248c591fe23123f0c9190fc1229e48c88a690df24a443747dd92521f7245ec92911ed22e649488c88d5f245c35748b7922a1aba45ac9110d5d22ce48986ae8a6b231c29a44a9917a12a2246c8b7091922c645a848c90e722cc246487191721232437c8b109190c86439832090db21c4190481790de0c8240ac86d0641037e40a80de8fbf205c06f40138fbe004a3f3c7e700251f8e3f180128fc31f8400947dd8fba004aa5dc43308e6166c01e890f8946243aa5cc181016212440b554458e0a51124d7c4d5135d3e9e3838fa6a803184ca0053ff8e124ffa9dfc707277d4ea638393a8a7571c149d548c38e0a230a9d6c709275905b6052816c82d302940b4416f814a05ba0b8c0a502e14e7e239939e88bf10dc22f4459886e1162064c0a301911e1e383878686fb0bd41be437b85ea0dea3c7c7070f1d1e26383878882d702940b544d98872136205ac0a1016902de05080b6815f028405747258e0a1c92390c7050e411c7e382871e8f1b1c1c3c640eb85f203aa18ac2f30629176e38485daa6c71c249b145df8e12177a2ebc7090bad176638485d88bbb1c242ee445b886e116a2c8c43b0b21079e17b81e68187028c06140b3814202ca058c0a101614d6e385935a89f71c2c27d45038e16140a27ec70b09f91406385850095e71b04579544187ca5102a5bc67b0aaa23f4466c8ff119950de04c817501ba50dc05654b5867e05241848110a96722643f854b18ede3862a43c147290d52be152833e9203233c48054ad8ede19eaa51c147294552ae21494a4a953015410754a580d25292a53c41905560b92a52c06b067d528ea4f8112a943189c33d549f80420232487c4430feb4ed43274097910e1fd204ac095002a025a10ac3210d5e243c436420d842a006c10640c5814601c415780c4a93b0d5c1ae8110a937133c2a0549983620cfaa4bc859105d517e3eb945f0fb120a64958828a92b00b408b54938c4618842c385dea09709b482547f992561fe2a48ceeb1dda0cfaa47c24d2739412e12a904aa7bf02949ef536785ea4d9aa46c0d11f0d522e85081792391504e39f878a90a3504c4285489822e0642a43c067290b0134046437985ea0ff41bc4ca78e0a329aa41c4ad098952063a6911286ef0bd41bb547f8ade51f629b84ff8e1613fa470c92111c151ee00a9474a8f31c7419f54778046083aa3ac023041520e646a8838a8e71fc440dc92b103551c63f88086903b246440e546f807e011c83d48d1a82a2342a09c929112d4f6e05193db0ad6030c2669412a8db019c9d8546b80ce012c0485469835a2a0a063c0a3018d519e538833f0e3a1f6aa32c02f093d2a0e2bf8a82a8c7013c0a68096a8c31ad43618768a8bf1b9c3b4545d8e760ddaa2dc43b0d9d515e9d288eaa897051c047543d82920cfc36684fea83315ec26248f191e20eac441c8ff110520064438800a82701bc27f53fb8146019c06153df81c614ec0b553db8e161c1c2b8536f892230c638587070ad1309e613845318612bce19786cb0bb12bae3068442950f1f9444f482d91fe20b2541c77d0ad90b7e13b82de94e31074216833e939b0be417b803293934dbc32849c5834e06ac19f49c184364d5a4dbc4a7007e02b49b7864e91e7233c47949af825a13f249bc70707fe4fea3c5c7070f15247e179810906b20c521bac2f506e90c3600b802702e65064a25830d060e0524088430da8320dfc39380a314e20c343c889c5136e2724a20840f111224e449b8a83123e27044e686ff0e561dd43368675135d2a0e3938a7102e607524e2c30d14e2504c0b9872703aa028c2bf90e7032a4a7a391c19520c50c3653894130e4e4a9c18689c502a61c8ca0e8a5114ca1eac5304723a7be2bcc5418793150d0c36a25941902e6005c01387050e460c34375811894e3512ca0c81730e4e29c49ed830d287a0cdc575943d080a515a579c79f0f562bcaa1ed41928961c9c0b98a7127b60c3405280a303760cf4a1e8aeba54e1c8c53dca7b14fe2bac3d78adea87b5064a25872702e6028453893db061650f41ec828f014602940dd833905660c3424e84950cc2516c34485870b76184ca2c545ba89605cc53880a3014a06ec0a09457004e005c089833d195a1e3aa2cc5810fb52ad62528ab4a8af1c9c2c087d6a87b1c9c0b99419289629c49ed82f3014a0df40138017014606ec0a08cad02254f6e0528017004e028c1eb811107fa05040dd4a71a89650640b98727014a06bc53886b90d66)) (q (ReplayFast.packedGroup 6 0x32642fb8c92a0bf418c279905eac6b064c2b555a7813e569ab19c06308a158c625680b0ac5f012cac855e382de578c0b545558ede15524e4c4a7139202b2b16c4ab0cc958ae279962980c6113ab13c1c5098d589629d81a50ad5588e2568188ac4315f4263561f86ce22ec42d8246ac3b12ac149561b8fee02b2b0cc14908520762b0bc76f17f12cbe0a3804d08322cbab0ac1a10185584e0d093faac2318a4124560f80ba113ab06c03d08e2547aac8c4af2b21582e03393568cd71e343c383250d66259a331c663092619aab04c2250bb1581e39a93bf8abe4efab02c53b02d94fe601989cd043e0cfa39cd3f908211cde39b8739093d580e1f78774ac030054011821285630ac4affc1ab018d57f614d8246abf711f40368938abf31b6438b55f780e64ec2afac72b0ee957ce1e7891e8e2b145438a55f18de6247a09fc11d0a3a03d409f437982ca0de2af7d5ef193232542f28c92abdf57bc2ff85f31b7957be6e285e91b8157b63198666abd71cd43c544bf895612faaf4c4050f1d24260298908abcf18cc33055e5909a219aacad5952715577611a95dd0b4d578e1fe8894abc306b40eb55df89361992aeec8c91091576e0bf81a527155766382861aabaf09ec17355d5813209640ee80ad0fc21feaae9c1ad01855746364863cab9f0a5c06355cd83ba004aae5c13b01f523d621782e6908b211447a55c983ba07daae3c8ed0c9d541606e9504ab8b06b457355c3835a15b2ae0c04910a24e6a487c4330b361a74487539b89464e6aadfc6330d154f7e0da93deab531bdcad455bd81c20cfaa55d4ab10e156ee34e94baab73027431488bb1062216cacf55b7a71e07da9d3c255274d54de2599536836f06dc06155b58042045aacfd59f02b956ce4798870ab6301242d18446ab5f18a443755ad995a0ddaad5c8a7116156a61028312ab4f18a443955a58c52095412255a3853256863148244ab3f0034122559d86921c4aacdc8510885566625184408e831d041ff8788ab2f101c172559587fa05baac9c8cf0ea1564614080b2ab1f23144545521853e4dc2414c8292a415636453882aab1720040565589826214029c1c6272705561e220885f0a494e9e31493a6a95f030ca5793b0ab0b1364367558386b20c52aa5d54b0159560615782b1067d55fe03393e0a95f1004a57557d809e55ee0338090aaf3135427f5577893e05bc3a18376aaeb080401955738a660572ab8c62f04895176259945ca93306cca4c556f82e255b61ff874106ed55ae0a594a4aad3008c1085567886e4e52ab2c077067d558e31386730c9d0dae02580b086d321643f1421586d20dac10a55618b9a1872143c4af050e014c05b555f895e0a0405a555d8ed61ff2aadc81d105554c63769530aab30654490555789e65532aaac1110df2044aaa9c1ad27f55546062954f938a4feaaa6c4b30b861132aa5d4330885552631b86350d9d52c638794b0aa8f044408986f90625551637b8318aa87082c10785b50629550614b85c10d1154fe12c94c8aa7b1f94308553b89e6113aa64c62f03ba5322a9cc027022554de3178872aa6b17f45bd48cb90e6232aa99c5d90d9213f2a7dc4b329f554c61ad8966a95300b4107411ba9520c5208ac11b00320452a97c1a1019154b629e86ceaa572b9c15680c5138a54a621482e4aa4f237c46485a6aa4b0684a66552387f62252a74c17529d14dde3199376aa43232c2a9551f89c21102a8ec4652a2d546e0048450aa3306f404655178b3e110aa81c27b2a0554563ed87d92a271cd43c7542f8b5e50baa88c5870bb1543e2d388d9116554364e280c3018e01bc154833eaa17030c037833eaa13133427e55078866017423387e711421102120c24102c1541629988bb10620572a81c04f05c2529c17382a7165e4dce0a69372aa03113ca7f8440a9f7167c23294faa9ff228c44b54fd8b3e11cc22154fb8886170c44b88a308a153e62d88664a9ef154c46688a8a9eb1bc43b247ef91461fbaa79c05304f202baa78c5a303ba194ca2b8244a9df01b404754ed8efa15a2a75c12b025e00caa74c0dd02b94dc605f93710489539e37a85bca9cb077412254e38d9216f222cc5cd08b153860368032a9bf214c04d8629053221cc0088244a9bb046408986f7040a0d6418954db802a030aa6ad4d504895366a52808ca9af0a7c0ee85a3048a515c32754d590b622eaa69c777110e24f2a68c29305cd17260f285c8a99f10bc0eb54cd82fe4e2aa65c6c509fd532614f8244a98f0aa41bb54c583c600caa61c17f2969530621782e4928321f44a049c182fe2702a5fc5d527a152f63be87d6a96b0154a5a54ab920219e2a42c0dd02c151762e18450a87b1144a1dc679286f240445553e1809e02329c5c0e302d54d7e20c94aaa6b3051ca425357855a4ec25a0c53312412cbea55808c95d705040a4833e8b9316ac2e4859095cf0ab406349c181c6044a4dbc00702c526ce2e782289287093417349398b9a1172498c073018524be2198aea925704a4a1e4929813226da490c03f286d2466135904a917f141c45f491795ce26ca48ac09d2875244e38089c09223093c9f044ed8e0e13b2484c0a1168123fe28f8b2e8487027c1214249813e092247bc70126ad171e38085c68b8b1c042e2444188661102125c09f0495091e04f824691b7027c9c544458866) (q (ReplayFast.packedGroup 6 0x296c05e815307264312b7dc6d30f4e0e7c1a78413111a5054389860513c91d4e3968752a7fb2b245608a41074a503c53a83432dfa4ff4b7d540f814200a400b8423281d5bf63d78412adf72b2452083a50dbe05cc24e80a501420bfc18081e901da03dc1498a97084616fc1eb941d06fa5be61fd868aa7cb2994a32876714b629d41bf83cd07a20f8452089950686102c446888910ca50fc9f283010d561b444128acf0f461dd29f2c0ed01ee2a5c2df90fc861b028414782910052005c10893e507960c344ca507594121254a2784c5158215f416987232dee0b9c9535011814242a2391c2d3014207340e38995137a02a439184230ece2b2432383a720e91c8e05280a101464044391902aadef282456082d30052005c53a82e70f6a4f74562953104255bd624a944f01420a3c1498423158229d499987b50f5e1e8c5628ac9159e1b9c4124a65814a0eec9e74a518c2e1a1a519ca5114660e6453256f3a74a209c1238243091600340b0536ba6d607e2502c3bf078628124b8c9710c0a266ab78c7310eed5b9623c893880c31bb4b72405f80be018440b473986961ce411a56ef86b60c52b72c35b0e49283e1ad86ed062528165028a0e9107220c3fe542183ba07d2a01c42305cd4a66a10899a92db5b944b68017003e023255ac25915693e4614b82e493031b0c2db4977875a500a4b6c96d028e5b924b6c0a52382028c883896d038a50e24b6c3591f225bb4b7796f112da50e494c819512ee16042be81cf27d64cdc4c089a50f46265ab78c17522e14a66b7696ef12da50e40ca80cd0afa4a627c8c1452dde5bc40ba80cb1f215bc609381452dda5bbc4b69439032a032c2be8ff0addf028484a56ed839650e2b75c2612dd3129c05656e7913622c2b72c0a101463fbc84a96e38196441ab70c437087259bab6fc35f0f8e284aa5cc1a129725b7601080c2835f1e040d7856cadb7329c04a56d9994e0232b6bc04b2d4d5b560ee88daada701cc01956cd80a65b32b68c053050602cab67c0532c615b3614180b6abfb18bcafe56cb8326031ab64c0731262116c0c984ef0aa513062be84c0ad8f0d6418844cd899a045ab62c62f03ba096433c890304895b0e0368090ad83018ca2e56bf84de02b295fd249210a097495f56bd81c6533429e96bbaaaa138c0895477802a51dab5cc02327921172a1dc4b328761142b5bc6791207216c48156b588f601b422e56b38b0e175ab58c259249151ce043947301f11fbe3f78086ad5f012c9b656ad83460742ad6c1a32b595aae41796a990b20922073c0e7033e05aab53c18d015d5a96185820aad4701cc49c56a183c6082ab4fc5b50b5a1b3aa5bc0c32762064c14b94b6ad3b070449855df8922577ab4dc3490605543e1ac810d029d534e02a830b042200b417b81e32969171e2c185c6a8cb0f1c3b3472f814a14fc1b994648c5b18a4add454d8c4e18b4a8743f18e5e0fc42a694d2891b0274314825f06ce1234438882d10b205840069610ad3312bc14480b4ad2b11acb4a5697895a2422b4ac05d09e653dc22755cf904e4e940af82430326573ab49c4a500861102b1ac4ef2c69114602e8450ad2311ec261568f87ea0ad2b46c0c303ae01bc0388a70ad171334b44c13109f95a1e35a84eaad0b06844985683835a24c2b40c89b087d107e20f82e6acff048c27b5565895a0daa03ac0752ac959f6387846f1b6d59ee259844eacf300b400d8116a92b0154a4a8212acef08d4b3ad4090e2d59ce2ff940aace301cc22d566f825213faa32d46502dd55a600a9568acdb015408b966b805a0842b34d569011956d602695b50119599e25a9628aa9f1ae4358954eaccb00240fa563f89e6118c6d850fd8de21d82868c56319cb10143c64cdd99ba434486a859b21ad337666e859f0b46445a66ed0fd0b3a43ea5c2c4fd16610e861cd83a1071e35225c0cce519322e041c08b84993333941c2838b19b93256b1f8c990bd6325296ec27b2bd949c696e927104ea48e296ec26104ba4b72a1ad4350159595e27e845e99cb2e0c66d839719c948c612e8269244e48c281cd6652cae40e2b32d66520b3489c82c825f209159968ff906699bf599468886df19bd599637286dd19c1417e82f905cacc709cc13091daacc3598467c8ce1070233b2b30d66119ca0e3466e5661870e0e6466d565f84d6095413391daacbb4bbc98984671fe9489e1309226acb7048c45f564b821a592a32ac19303a9193632684850ca959661168cb6acaf09b48ff41fb845a0bf40fd539ba7365956a1980acaca7110c9c7d38f03f5594602d80631ed5593e0968032ac9b174c22f564b8df20c5a8f7c27504e647ba8ffd1ff24fe09bc8fb51ff84d209948ff5039a07241d41319044ac93410c2d190b0ac8f018c25a80beac6f0e941c58d66992758dc649503984da099c1359038ac8b126c2488660ab3b1b64ace56438be6300ab20c875125958fe30285ef1b8932fe2f686030c0e32fab1ec7090e0e1a1a7e0c06300b63f02b1dc07508b937a602a81109bab03840884dcd8b3616747524b31966223fc286cdcd0a1a14246ea4dcd9ba6145c6f448ff8a3a23fc2898dccac7318549ff55bd80aa045408982f32b7958deb1b96390c0e17e465c5639ac6e330c3008e0cac6f180c30485fd196d324e64996371b7e17fc6e356378bf618146e04c93992e) (ReplayFast.packedGroup 6 0x1e9c1a75231896a58aa316c2550c59489e1bf9230a3df09b48f74cbf84da489a64accbf192923fe09b88feacc709d4b3147158dae1c52a8ec0492a3953f601d94fca9f309eca7c40df85e2037a3efc2f10fbd507623f938492bf12bca0e45058a0a257a10ec5e304395a8602796a0ac6712d4b1956f187da5bc2b4dc6d92d355c1625680b4ab63128cad855f9869257e2489c5e912251fd625187f5088526f61e189bcadef1f2ca22564b86b2592aaf9c6f32be5172631c85c8935f1c2c4d740bb81765bdc13f940301755c0e17682ef2dff18bc124411b8236083205dd6f701765bfab80c437093d5a9623084c6acff1194a2e4ec980da11ec96f4e338ffe18bcb5440bb80f602ec7748f351d92010c252843301360bc4177806308ca1f74009883b112e229425596a508865174755859326ee3cfa05dc0bb2cfe032c71996fb88f24de2b3fc0bb2df63c5a740d5310c3502ee77480bb00861294219809b05e20bbc03187dd0fee5c0412680cb015a05ec7408e3905d2387c74b847f2cfd5c0615c96ff819638e2b7dc47d26f102ee05d81791dd102ee021843301360bc417780cb017620ac3f080631d935bec78b40bb808610cc04d82f105da0bbc48a815b02c202ec05e848b0fc221541258ec92dfb15f49c956fbadda38e2b7bc0cd1db95bd629e84e2addb11ec9bc56ad84b25352b52c04305de0bac2cf826f03f159fe02693fd028e05fca62935f2d5958a60268147138150a6a148686abe3013c10742b988fe025415c84c6abb7225c22155b780c61f72a9dc0552d49536e2458652a98f060c1b881a302d15316048806b28b74dcc04a544b82aa03eaa20c1a50a76060c0b5541d851202caa07c6330d11501ea7484e11056226cb4953fd809a512a9f2c193052e02fa9eec14727c14f3e27095b0a6e3100415a52df809e024296dc5b1041d43ce1b08966a0f3226447c50758b8624ba808c83f10a9400e08280329fb710e4a2d4fa98dd61c7a7cdc1a10a7e031ca638a5a8c771a2434684050c763e1e2b1878a959f14ecaed4ac9ab6e110a562c4672c512b06236945c955f189c347864e952f072c2634a758776548a4a0c3ed0e620db44a087748eef1ddca03959c94cb536cb184a5b81c605a2520c17f0282067cb5e4a25886e01dca624a09896254ea4f2c17b1fa51a0e341849e932b05d4852495f8a8e59fa47bc6f9021a560a10ec21d0ce623da412c6d50bfe1a961a98712893b12740519447056d191609881ba870b0fec159434f8da6181438941578dbe0c0202fc05f02ae2b141a7849d092a19843e59438869f055c56286a5070a017c24e8495014200a400b95310cca0844145415780be127424a86610d4a0e1405293cf14b6028c5608157104a4a9ca1c87cf0f8229d4567834f07c21cc42088889287e19143ba8a250cda0ada412c7910f6a1ecc3cd8a75104a2aba352c38500be127424a86a512be2b144ca8ac10cc2055c1e392a70f6a29d24cac49d092a26524afc05f093a12544af89958eba19824afc05f093a1254330953114821a941c28017003e009c1e883c7288a2b044ca811114ea257c04682db01e2279403f8f8c870b017c24e8495070a19923bbc6d905fd0e1602f849d092a198402f827b04fe27945328a5b070a29d448b8ac50eee26f4520838b132a0734a1c49bd86ae25de3798312922f1f341af93888eef2b043028ac1092a131426187cf0eee1e6c412cacf07f220462be95ea8eef028405192df21e641e423f80cb1fb50e165328a5b00be2b0413d827f13ca0af431f834b07c20e143bb8ac50f6a1814354840d0fd6242a3bbc6e7080e0b9424e84950146131426187cb27121c7c19383250c2e0aec391c8250d0d0e161c08a410de6283c5628381070a29044ca896d063257c4087895f0a3a2a5a352c05f093a1254332466f84c2432a335c6e70e3d191633a87a30e62580a186c0a501423d7c7b183671ecd0ae60e782e683d7100c3c640d78e561dda02fc05f14ea50e42be858101ae28243918ac081af017c53a9439038e26f40e7895f0b0215f406b8017003e028ca328ac91582055c18682dd0832503c51289e5011a1e34a9880bd00fe245c7c3405f892a131406b80a30d4a0a5c32280a50052005c00f857d0b0225dc4af834d057209344f2808d158201fc8088811158a54c43358a4104222b3c17586ff0f4610447c39003201a3ef47cd8fa9111a017c25d81950cde07ac9b8501187be0f9c3c68ace857328244af80a10052005c00f89e5041e023403f82b892ef160406b86a50c8a101c0e281cb288226544bb8a0901525bdc8084977880e02940508029002e27945608811158a54c4a2283610422259c14986b3128b0f5c447c3fb06f920461a587b50c0a104444694152b3a1c4c52086d315920f343b346a5ab2e035c3228029002e1a94186820e8d4b02849ee828f1411191605182bd05920adc51240d781ae2b040abc2d913c9035e83a8495289e19b44a280a3098a2b042be830d27ca2b244bb89952dda07340e0895f14ea26f4a20834d0f5e10444468889111e219443a943f1022241cafa86a5159e1914a0e8a5b070e1cb44d4836d02ae4b6c13b83cb2dea290436f82ff0602011409d80d901ae02ecaea52dba1e6065496d49778cda2b049f28ac9014a028c9fe9531158a5bec53a81c705ba0efc4bb89bd144a)))) (q (q (ReplayFast.packedGroup 6 0x10bc0b981d505ca100417381d9024e131c230943900f609dc15d910b06760cbc19381e3044606940a78f35098a01541b4848f092213bc0198569020a03943bd82110b5716cc2d586ce9fe34944b9a920e9fcf3fc42318fe6af873fbc2318fe4af835834986418586160612bb0c4a50086110cb4985932ec113364d784cd09f9534e0c594d2af7f05d4bd2961aaf07019cbbf804f2aa610dc79f97232f055ef61b396f2aaa3019cbbf9550af774ce42cf9214af73189c347939caf6f0a5cb9a570f894a010c2cd970eaf6b12c417457b38876079401957b185e6045a8eac5ff17f9460e11285dc8c57460c0ba91d48a9b18ac2a657af86ae0cfabd6c59f15915eae44c9398af530984915428380a60a0abd3c07308ba5e76afb8225226152e6bce94b8af4b12dc174551f808e547abd1c0e509c55e86342861aadcf189cb73579f8276561abcec0152c295e6e31487f4af33030c010811106ae0742bcbc30902295e5614b95c0ad4f4a8494685c325490a0e14196a6af270ba444b57918e161c1c2b7578f818a0ac417983572a155e36a2b926096af167c1278b56af17117449885d10356516abc4c5332f0f21cc47c55af813e56bab73d6e727313e9e3e18fa6952713cc5495785851e0f72bc1c0a3086e57dc49881ab138a4fe41129781935e117abbfc04f029a0232bbec3f50861397e72f8e5d13895dee2518443276a194abbcc8a32eef0174504577589b65662bb9c89b2b315dc60048086aedf00b46f4576d8c4e12cc437576b8c4e12cc439473387f21e3229ac73306ce14d445b5679acf2082abb4c74306f55d9e2ea845eaecb05dca425763879a0452bb0c4db2cd909ae204826aaebf011c487575d8c4e1942badc119005a084aa93c5832a4e1712bacc2d914f95d1e31386932e8d5d5e42c973491e323c444f55c1ab825cd2baac5a311e1515e34e9456836b06d4498573b82965ceaba9c3cb04215d4644f88f30c99541604e9504ae9f168c564492f859e24baba6c6c90b6d53c631494f0ae97168c3fa5749a8121c4aba3c0490b46099c3fa574585e60bdc1085587808e1384ac3512f8b8644baa8bc0492a2d5d0e17982f70d721b2c2db8210ae8301340a180e102255cfe31482e8ae7b0024504573b861237a2b9cc8a328b95cde3b694a0ae6b18a412d94e4a8af166c314825528ae00143fa57338c4e1fd2a2bd3a728ae5692b98c3fb056944be317912eae5f00b410548f184ce23cc31488f127015b760da96dd02e15cb64d78032a70309549c048f190b2210cae482c729c909ae135869f0e9a23c4328572784ce18a4b93572b8b9e1882b93d72726e15ca62e793d0ae4f515ca725725935221dc40a418581c606146f442e9813a0ba2b89c53b2e254dc62d182670c9d44c649893712bed44be14d8678a25344c4894912b225e555c89a57238146019c02789ccae43019c0398480ae3b0aa406383f705c555d61049574a9530064a545703a6c611e42ec41b780de06da2b8c7070e1606b42b8560f8616062cab8c42307b95436248849b0ccd50d610682f30612543419c943380e252ba7dbc0731262069ca574f3f8e121c2c039845e9e6b4b540bc91ce9e5b05ec2708f17815a3ba6a1984409c671294021817906ce38cc0564edd855206ac0644ec5a6b61b349b94eab88463a5e21792d69c5344f40bd92369c3f10a41734df19d06138478f4b89a4ae138489e4b5783ba2b2255ac1dd2ae10da6259960e85e33edc12e8fd685d314cc437424b80ba59fa0b1c2f905ea05ba05dc0bb05d203440b1824b050a0ba4068971d1d8a3aac55a82ef88c24de2174c24b049a0bc417482ef008610cc04c8edd1c3e09ec9bc8ec51d56118455a8f352e3a54ac23c8f3f1e2e5c0c02e8368817702ec737424b8176092c737482d8ede13cc6f847fd96ae2e242a78b9482c738e406887fd2aa64fec0c9882d05e20bb425280431dd23a5c79682690a6650d40b1482d81a25c843fed6131c71092e1258edd01a238a417882ed1c723a5caa993fb28da3cb40c982970a66058c417882d10b21ff4b9184a5008602b41298ec4ae470bb417780a904863b12714c24b1dba034417882ed05de010c21980990342584c06380c31c520a5c02c825306d2090ab90cee902f23a5ab8fc0e300aa0c2c08c571d9e6a5c2471c552d8a7e54b2b8dc06727f9092e05d824b1cdd5c660d680c6ae2f0074018820aae2b13fc2b84305860a0832b89c0e302e15c4637b8312abb31acc36185baaa172714a85412b82561362769c70b02620cfa6a6c7092bb1092e17094032e22028c17882ed05de1294021843301320a5c1549713126212ac9bc93930afa030c23085810f1a009402c87e10fba215444b84430b26198c33288950e6e189431a876504964d8c3798d4d1da55c4e9c981c705cd5c4615682e0a95b12dca56570f88ca110a70ac5c30d2a1dbc70a4d538f9e0b9a6a6c2ed05d6354c6a786711a995c3637785ba956b0bbc1758ab4ae1720fc0fc570988fe4de2b5ec30b04192b260248ac8ad2b05fcb5e41fb808a07eaaeac0412ba9541e01e9506a9e3096ca7854df84aa537a9edc93127b53266258969487430e8464c55598a66556209fc347027d54de04f9536a9f70124a7d492b8e1624aab83c47f01214f3e25193ce958b12d4562477786921ddab15c4ad289d06be2bf81ae869f) (ReplayFast.packedGroup 6 0x518c04a806b039e0b9415d8337292654c4a128966938336dc2cb979b0b2e36dcbb780cb0e9a01546db94a70086129471d8e3f1f665f24be882e5085227044418f98938327045208acf195a0cfc3c585cf0d195f467d98e3f1c76015414b82a706d23e640bf8a412f97038ca5a57c982920504a538e3b1c7e4fa419f82e50b9e073c34497c589261312bb7d76f2f37032c7e9576f81963e4c7968fee9b6f529c23f92df098e130ca31809500d601a42be8493028e073cb1e84e505ca4dcc9f586b91be2259c6dc8db50f3636dabaed76f2a753cb602184a51e59220e0bc83aa8a6b14d43378882ae9f15f4be548838a6a04ac44190ed0846434c86e9733a732227cb89c8591f233e44b9a48838086520486985a32f9114d62cb853504c209d486d45358a6a3e0c23f88832b2f051c04a48858e9a05ec4e443ab815a1ffc442836906ce0a5cacb83aa9107010c2529107278e56644508801015a165c74045358b2e010c25285351d0202b43fd889b1106441a9ecc6912eb93a06876817b2181220e02193c72b3114d6883859721da010c2528535112e22844518801015a05cc0bc80551cea39c486480a514822b3c071910b2eee440c23c8a25098652d424881a3299914d609585972226015431f8043094a110cacc859309b61d9c86e874d0c52220c888869127b21dfc6e488eb219211e44518acf0a6a440a441ce711a9a529cb8982e5080e10a474090c902f20d9c056888307553a066a68a4102fe038c19f81190b9e3a02b89ce71052e0a9c1b48aeb13824322b5ec6912e65562e170842305254dd60bd80ac9fe309dcb5e477f8e9a05e44e4459788465d3a095d7c50b2e04ac217958b128610bc2c0977508f6010c252877f26ea166c221889f112e228442c8803100202b40b981d503260b9414b96471fe14dd63bf977508f610bc1729375052e160402184a5015a486c0b9939903aa225c0c993191006591aa67c7050e0e1f629bac7fb11364e6490d477f885e0b9414b82e704ee5dd423d8581008612949ba94cf0b36110c44f8897114221644018801015a05cc0ec81d5028e064c71496470c52091c3bf92c2a99f0a5c2c08043094a4cb498c934925a2498c31383692396533c056817302f607640a39178a99f1ffc3fb87fb10b2200c451889b048e591c918951f06ca064c99f971322f14dd621782e5052e013cbba847b0b0215a402184a5289e50e415582a7092658f49ba859b0886228440080ad02e6076404489cd26e54dd62178f3726324dcc25a806303b2533c0b98193015a4dd405f558b885e250c09580432b16443486e859b2f35562e21782e50256562c886868f2221562e2cb977508f61604095842f0086129415582a7221a39c473a910326e65c3c0ec88a102e6562abe6c193017d3ebe9b981d88eff0e4cbbd45978256165c3bf97c501963ebc02184a51ff6166c221889f10b23e94be68fb28eff5f1409585971f461dfc13080cb1f651dfe2c0859b0086129422188a11002227c479842f019602b40b981d903aa049c3bf97d10c4e3ffabe8d39d0d1e3ffa3bfd7750b0210bc7d98e3b1c7e18a4bbd87490fb61f5c1b0877ea7d3529c9f44fa381963fea2cbcfa30cde10bc09597c51f46010c252863f19ba110c4508801012e44342c080ad02e6076409b8043094a434c7c1822f0b2d3e8e7d1826121b95f2e0d484c503ae1244094856a9f473e8cbe58f8322225f3e313868f29755f2e095910c9f475f140958043094a44342cd8443114220040568fa32f935decb07c62921b93e8e0b987491f4552fe13b960e9f4710bc7388e750b025dd40ec81d50fb61f5c1b081270eff1dfc19f8481054e01dca5f466f84e619ba095c12b09bf11fcbba412b89be04acbe48fa31f5f09cc1308f9c9f475f14bba8581085e010c2528fa31f4a4e6444b88a110062004056817303aa064cbe596469f473e8c9cc889f10b25f3423c8faeaf9b18a4a7297cb852e53027d1c4791f455f260958f8289bf5f1426f57c78b26111abe2c4612eeb16042634655912a55b43eb44df885e250cbba812b085e160426382e705ca11e423f827709be3fbc02184a5052e16047d98fd30caa0da47cc8acf034a14ec0eb856b035e4f4c19382ba89bf10bc17282970b02131c23f8479289e124c26f877d1fde010c25286559fca3fe491888a5115a1fe440480ad2c8e05cc32a577988fa5b0abbac12b0b02131c23f8f82ae9f09dc173561ba9fe5662737c89b2ee9294631186210b0e16f22e4caeb2b79165ebb8974e8a9b5de444b436986ce05e4b79961a8257160426384790196440c065910706d210bc2c084c7289e124c26f877f0ef21df4b1e84910196118402184a50a9a56649cc844309b64f1c86985931ce2172417297a1054e1c7438c8aeb067e1b3c0eb81310255153644b88a30a6b5ddc88544df94a21f621b4c0cb085e250c2c084c708f2440c88385810ad2131c23094390bc210bc02184a5013210cc1b495992732110c26e84df278e165c7388e7521a639bc8888e730a9a015417282e7052e09dc87690dd0a6a1fdc056817302f207540ec90c90802049c0a480e315d61dee11193f88ad3123c2624535a74a228cbb682472eee14d21b4c581098e11e48818581085e010c25288a1100202b444b88a3113e216426384612eee0b9414b836921a65cd486e43698b02)) (q (ReplayFast.packedGroup 6 0x254acb82e5028a05349e384e527d6444488586910ede378a5c4d0e30846076c23084c70afa04ac7d9926124ce0254acb82e50ede1a440a2814d09ca2e249f58de2a2030f64a1383d2a1df032c88050e383b6401e23896e29f6322743b581028c3f16f430f4e6f83b609cc1308e6f08de11cc23291e11f623b24927401b8046006a737c27504c209cc12681db0c7e39bc90d859724e1006e00d808e9cdf500c73782b91f5939be23892349c53032c8774bfd8d8a1d8229ac0cb1f39076e0958043094a076c6ad8bfd0a6a166c22188a1100202b47078043094a166c22188a1100202b434d87f50c5238a229acbfd1ab6076c29a917925a23cb49964e458d364e72721d7510885356e13082751b4248da337ce451c860cfa1d5c1370205076e33785350256010c2528d5b21c60eac2cd84430196227c4508859100202b40b9900703b64b5c737839324d218a4123829720023d147a393dd26be0b92737d77b0c5249a20edc42304ee0c2c73783d31f221d241b281db1f79401e02184a50756166c22188a1100202b40b9889f11e61a6c327864d0c521d243a692371cdf09dc185957087574d2c8039475094a010c73790072e3e05cc0bf80ad0ff6226cacc84db01963fec0a393dd2b6a01ac03482f30612583ca5394a51de20eac74f571f9cde01540658ffb028e4f74a51802100d601a46f4955505e6529ca5a96638d7e138ab07ced1294e0cfaa68c51d0e2d527ea3b93dc9cdf401c9a58e6f28eb1d349684e6f808612947378173015a1ffc47993d9269139be9a48055008612949ec8fa311de39bca5150078c7e108c13b818b061655c41e9873b28ea010c13b818b061655c43a48ff10b265dec06586271f22401a871cd5b0256010c25290e3293e166c221889f11e6444c34d864f0c9a18a43a690daa93f14d488650e39ab619bc29a812b00861294211827703160c2cab883d30e920d940ed90df0b36110c44f88f30c9a1a6c87141db80aa18a4bbd8593042600b40ed81190492136cbb988549ab719bc126826104ea356c6d08ebd1d76032c7d682e7028e52069af93e0a8eb0b8c155876106fa1bc4b8f4f9180aa051ca3a93e09b43108c4a14d5b84ea098486d8bfd8b2e19ba325c6270d1e192a337c535025618fc02184a50b7219bc5fe91db0886228440080ad2902368421184290622383c02184a50886228440080ad113e23cc34d864d1ab61d348a780f709ca375a6d0c63f014e3684a684e0fafa24b5a6d0cbfd23b6520402184a50886228440080ad02e6227c42c88f30c7e16e4a4f8f9124d232c634d864d1b421d243d887ab0f3237dc6588e0f0afa243449b83d6a93f010c2528443113e23cc910869b0c9e18a48f15481808612945fe91db0886228440080ad2902108c8bc817b25a152068ed921b00861294221889f10b2583a775c4232cc52ff6130827323c519be09585350cde18fc05397d501962ff4a6890011e8a3d1c5974bfd825614d43379481008612945fe97d523b6110c4508801015a227c47980cb2fba527c34d864f0c9a18943a6963d1fa63bac597549f885205cc7fd8147009a527abefc7070d195f7609585350cde5f5431f80a729a1520602184a517fa5f548ed84432fba227c4799480afbb010c2528443113e23ccb5e93490d3619343a692d4afab010c252842323b6110c44f88592faa48847c89268afab010c25291db0886227c4798bfd0196062c211863f0b725f5434d864f0c9a18a46d087ab1f6638340268fa929455f5602184a50886227c42c84232436583e7c89262a9034d2cbdc9350a3db18a493351db8b4643562cd921a97fb09cc130827523b60984139863f0b724354054921b23da062c34d8bfca1ab166c139921a8cdf14d431f812b0086129466e8443113e23cc42c9481084619bc86a54818086129431f853519ba110c44f88f302565f54a4091130d364432a40c64d21b34364a4092d6a1b31d3487650d5ac1e435434d90d91f22438a86ad0d51f22437ab07d60f0c9d5f5e0a3804d03b210a4a4fd49f2a8d5f561398275219d5e6e183833eaebb0c2cbae49c1805a006c08c45358a6a270412682b92f3609ccbe4579b849a0ae42cb82752f35509617982f507a5270629a812b13825094ab0847f0572131c04a81cb028a051c0a681cf05ca0a5cbea889f10b24884b9a9268afa305ec8bf542580865f44beb97c90b465af4a1257d7afa2129423f82b9098e02540e58145028e05340e782e5052e5f5444f88f312022164beb921f2fb75cd493357d98922130abebc6910c4e12eca508d870f321942beac63f0086129405384432b32164c6f88d4d0c3a188c112953127120cfc1fd97d387ae0a4abe8c63f1b6e5f4c2d193990196227c42c97d51fa6108cbe857d580861d34bbd86291f655f4e31f8db72f915f467c88fb2af93032c7d257c1894a44b4a8f92109b6f11fc2638095098605140a681cf09260b94b1e93e90d72259c52849c18a6a04ac4e08db7148255826dbcdb72ac3032c8004f2b88f25582747c4a52f8245ba6dbd4a70b2e4b5c23f92df012a130c0358147092658f49b98f2b1e5a3a3a4e0c5970a6a04ac31f8043094a27045208db70ece5094bcd86270d221d343bf8dc90ca2032c23c88eb1fde3e647f288a3159e5dbe9188ff8a84b032c7ff4db78b2e5dba520c47f283a013c76492df098e) (q (ReplayFast.packedGroup 6 0x3c6e34886271e363d2474f94ad0a665dac47c4305860a108ca1a94af117a0bcc17a874907a943be0d6857d2f2243ba8c0c29700865af42cd85930d22189c095812f094a10cc49881a123021dfe13b91910efe472a8c8c0432d7a166c96851819262068479f96830c4e50d445e874923021d347dd51819e7e108c1828fb705e60bd41ea4fbba5b2469cbdf9152917b1a4431393d9139223ac45e94ad230205d48e94fb5825e09847da86910d3649ca7dac26124ce3eec130812b008612942198627232e166c221889f112e24044518fb527625c640638059034251748c897a524a53ed614b94ad2332494c1258fb4a333574c02c945d24a1465e130812f24c53eee13a8261049a3e74095812f2d063cfc49895f700e6064c0d081ab034e0a948cb8fbb1daa49cc91e926f23324e7c7db8533112e0c14413951129d2117c8a189af031652d28cbc12b2bee0a5c49881a12d0609840978043094a02642198627232e166c221889f120252b49305197a4d6465c8efc4b72f1252b27cec12f1f3a1a4434d93489f3b3e74097863f0b72010c25290791b6e110c3fa889f114218a447988010c9a02b40b98cb18e9a49cc3c8923d084632c283cc04323b65af27cecf9d20f21a447754f9d84c209cc02184a523ce166c22188971dd6228c7ce824b23bd479e139812f243541e61308273025e04acb4195f71dd63e748f291e7052e189ca569079273d43560338edd2c163cfcafb809508ba0a9457993729f7757dc1568fba9fcf14cca6a4f9b86a659da775c27304c247aa75ecfe708e2119c9874ebb849a098413a971d1c3e0b8475e8ebb054a542a757c24d1dd60b9a2e5c4790b95356e2d1977a825f1e44095863f00861294053812f08c2438c26184c72fb2124c2be8eaf148224c4afb96710b96069c0e390d1052e54242cb82e7049a4e7423893312656189ca6b4a41af8611c4233930c8b97131c2be84c3091e438c05189312bee01ccb38845d2d3a069c0e282a5135e13f4a8485cb0d6e079c2de80330c46015c441d531022904be3c8812b200e29046ad812b008612942cb812f0d224cc496a92670e9a3cb4441917d239e1946a92817f1f3504be520812b0b2e18fc3c8876721c6356c02184a5025e4cc47ff92d524ce1d3479688830c5227243288dc922fa473c0b988eb08f24f7c451931d2eee4d0a097ca410256165c8718d5b0f22010cb5e85931a9a43bc98a876f21aa4cec9d882e5018e0054038812f083210a4ba2833ea6771dbc313863f0f221d9c14b82a9295a1e3447d8e1b114e1d347e992c72eee4b0a98ac12b1482010c6ad96bd0b26353487786270b2e18fc3c88767094a0264219932b259e49843a68f2d110619446e49177239223ac23c9525262e14b4bb650efaba606b42be9719036e0054011807128ee0aa4ba28211067e0b741ac81d685bf108c16f4a418f2204ac5209007855a2b9c75784931fdb13140e382e49d5f0ab4b8c82b12c7a401c3454a418256438c6ad80431d5e168c9cc96bd113e225c9988fff10b2228c7f693432eee4c7452095f69d5f04ac8718d5b0086487c7d286272d7a1a442c98eaea1c711fc9fd962701293abe908921f0f22129404c84331d5e486425b876f0aea4354907977709e62294bcf8873225a14b429995252319435623c967109da372a757cead1d5e574c0d6857d2d065c640db8071241e0a5c154833f287610a42e081d706c2186a804c4230852070caa35007aa561b1c3c54fedae32290614b97da8ba32264a8f41db83b611bc2398ff683b74024238933a8257174452081db02564d2c23793328ba329040ed84610256131c2be85d10986124c7518b889cdf39bc7fb84631fd939be238931497134ccc231931e8ba3076c23084c70afa5f645208e6f0256010c252843326664d447a38f45268a11c4231862720024c7c04a95972d6a073c0e5917f2ef2174417297bf00324dcc1fd816f23a129060ed8a4121c629040ed846123b618fc2dc84c70afa15cc737812b094a43547f48ff3200e01b4b6d93fd08b6139427790ef0d364cb4886933f22f212e49e784e1112e2e246ec88b90f361e9ca6d8550a1df11847068dd70a32324c99650e39fd2401c7648ff39fe611bc232930c9fe74cb423193189fd311cc238932c9fc7438c7f4846f08ca3f8a7f4d0e31fe6118c7f450e388e611c423393109bbb37743cd8dd8a1ab486c2379210a00f3fec2378fee9b6f168c2cd92229713010c25288ef113656c486a84469483076c230812b098e15f45c48a410986529c249963d1d4636dc23097c3009e531478f84631e3136de238846721dd29060ed8461098e04ac5c485970afa5f6473780431482401c9ce4b8983b61184263857d025618fc8718b89098636dc24997c31d47173422c963b0d0e50a427e86c50f153a867508ea3067d2e265c490e303b61184263857d2fb239bc095863f0086029c9ce829305714e767ff86270c7e1d9c7ff8ff91fa61a443b7874d110a1dfc4e48e1b1f263e640b990d127152e265c4862723d92e262118b89273a438c0ed8461098e15f4737812b094a509ca3a80952b2e0b940a2814d09ca0a5c9f594d72662487c8be9713113e4f3aa6bc6910ede52b46f188f9087a571aa3acfff1f4a1a44a6b5427a4324cac7fc97132b2e227c9e79176a73b438c0ed8461098e15f409591071f06) (ReplayFast.packedGroup 6 0x934714825d0a6a3f5402a82f11d423b447e742f18a6a38a41bf8fd701960bc27ebc5351c52097486f4fd58a6a38a4137921a8a6b093415c85349f9f01340a38f588a6b3f3c1268fd51f9e0934714825d04de14d47eb4ff1a9fe48c27ebd0cb1fab01542d8820f03c616c425593772bae0b8420c82ba9f9f38a41bf9271049a0ae4714825d0256438409580cb1f713bbeb1e8ef29c533684714804d049a051c15c8ef11dde3d62714cda11c52093470f82e105ce10642178fcf1fae12ac2d88ff09f9f0934173842f08320b8470f84a500863f5c25587592dfa3f547f885930886225c4518fce9fe34e3433182bb2712089430d4fd5a19e096486d4fcf9f9e032c7ea92311fa13f3e0658fce9faf04ac87880cb1fb13ef627181149eb302349af82e69c5338a47eb4555897614cc0ca85549eaf0134048956b01293bd6a9889670dd20842779c33f27d20b9476bc3f90d153b5623f84c29d770be4bd84e458c523912757c6b912cd3aae38487050c413a8617982f704153a3e23d96c29b6f08bcae44851892213123acc4790985172e2b984c6860b0bccbd7402d80aa0c2c7f8953b005a07949e0811883b7228c3fb41ab80e25ca2097c7cb2a6104ae09581db28da04ac0ed95f70356118409797751cdd076e0d58461025e04ac18281db21aa5dd45c441db860a06ac230812f2eea076a182c12b21c606ac2309775060a04ac14b81ab025e010c25285971cde3aec96b89310342172c1b491d08b973ef4238925e860b06ac2309775025606ac097863f014e172c73741ab825606aca368305025606ac0338edd2c16554c0978043094a0a5c15287592afe5dfc9fd954f0386071439289430b2e54547478ea08eb304ac1528297060a06ac0338edd2c163abc42887589963562c172465583060742182c12b21c606ae09581ab05bf0ab4a609006835704bc09582df060a031c0d593b100e253047ab8f592a52542a182c12b05be0c1414b82a5055219543ac8cb12eea10bc15482a5052e165c2408581008612940539683126254540d08ea106c2018479a81d9015a06443fd889b2ec132c618282df052e04ac15282a90caa1d640978043094a4d5480692790b364e7c314889f11425dec42c8801048e02b42cb839325ad1d66095812f008612946db8443113e228442c8801015a05cc3ac842f0b02533c0ea81d9035a54541b08c9d0d72542a3acd2252e6a49e232ac12b05520a9416f812f0c7e029c3ac85970caa4d423acc12b05be04bc31f80a71d561d6414988f48eb304ac097830505be3aac2c084c5092210bc053863f0b960aa415292672e663ad465887589d570aa41528f571eb2489493c950b08525cca750c1a1034e3a8475583691dea3bcc4e24eab9dae3b544e24e8f9e364d2a16fc12b1d1e5c64182812f0086129406381a1035653043c68eab05be0b949e592d7037e49a48e8836902f20d9c5df867517893aae747812b2762005401080c7060a0b940978043094a3aac0df90092fa24e6c9104e8f80860c1478d812f052e3a3c428934b2eea12040958043094a24c40d0859724c64b441b491ca90a3010c78d921b10a2498a78dc6270b361a3c3fa4eeb8a82127a747c12b05520a9431f80a71dd6165c7478655885e5dd42c08479098a533c32a84911e36545438e950b0d8e1e3ca2f4f1b85520a940d695e12dba15ac0ea892b03213a3e775812b0b2e0aa41528297060a04bc02184a525ae400478d926906d247440d080c300423a3ca92817f0a7e3eee1bb81689d1f189c02184a5013210ccbe880ad0ffe1fdc3fd88591136091c74783652eda14b40b84f1bad063cfc23c89312ce2131c0d389af09fa0714b4e86cd296a5f4457dcb6f00fe2bea775c12b05520a9414b8627060a04bc31f8043094a3c6c2d1939910a25dec4508749100202b40b99269085e1604a6787d70fb6075438e81ad1dd6271278dc0a70b960aa41529221085e16042628491196223d41498ead0eb3533ca8583290e3a519c3ec87590f1d3bae363878e99630aa41528043094a06b4af0856b03aa24ac0b996552f81172e23c97750b9521469cc877f90a22ad2182c275049a04bc75582e6825f04ac097830519620ab4b05877e996304ac658830508c204bc86a8ff2996304ac182812f0efe04ac1828461025e3f8c1529683126201ccb38845d034e54ca3bfd5f71fc50c160958043094a1dfc033960b27f6584ca368edd0326069c1528cb12efe4f7477583051e363a842cd869b0fea122c314892122853ed629994069dd71dfc0958cb12afe4fec0e18942996304ac3bf946d052e584cb059553025e18fc02184a5086616e477590791b6e110c44f88a111e6216440080ad02e63ed434d87f50c9a18a46584fb5a4465cd49394eeb813209cc1308eeb23ca461c313869123bd1dfe095812f0f221dfc15680c5056257dcb8c8f9d09261a2434585db0d861e2a7cec48109851dfe0218fb50efe3c6c2cd869b23da1fd278dc12f269122f60bf97ca8eff3ed47ce812b025e010c31386912d7a166c18280c703421dfc0958f9d1f6a0c149d880432d7a164ca3b430580865af42cd85930d2204ac09787910c7e129421982a9230243bc3c6830504ee46443b3874d1c361dbc99f4305852e0264a3b80c303420c1478d874d286a22f2182c2970c4e02640d081a701823c6ca1a83051f75))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3a6d0d3fb27260714abf937908f6438cb09955328da0a5c2c284a50086582c80390d7219602b43ff87f70ff62164451889b088244942708da124ad432e252804321c2432c79690df82ea469286bc4a50086435c8779156a1af12940219133015a1ffc3fd88591136547c86f90d6a24b44a455a91249eab019c76e957f009e3a849b94ee9894a010c99780ad1eb23ba27a9cf531eaa0cfa892d1252a2e44fa32ac1a10ca9450617e9390a26705ec0ba91a8a2431adca154da1894a010c219862f224205d4bdf80ad1b42484a890d1c30efe462a878c6cd15e6595a877d14306d24482870d14f02f2447a86fd25d06d2471a86bd1fb246a2ad496650cba382495c1b492c6a17b240433b4fd982e205ac0c183768eff1dfca8b4fcf912e228caa64fb9a672118c9914f918ac213f2714c2730c4e1a3c4944da1a6f62ad21d8c17102d60ec41dc82e68c3f1c1438486b10d7a187a64bc6bb27e91abe35a863c8b0b1184095937921c643549a38465263515362bd93928a6b062c18583d284930c2c12442f1992a371c6e185f3192d092602a8fce83b71bd427186c90b75057e056836906ce1ffc3fb80bd10b2209c0adc15b02be0034245824881df38a429a80ef05e2037c09584a50086076c357932e83b71534027812b094a010c9ee80210b0a02b43fd889b03b516160a3817307561614a5141db828e3b24027812b094a010c220976109b60bcc18496291b420eac0ed454d82561294021932f0a9a1abe7ac8441114220040568197832e45ea2a6c895028e04ac2528043243a545c2cf88971142228c40080ad02e60eac3578acf0a99368679e90df294e53621d5d2d302f24732077c5970a6a0eac06f85e10b720bc4095921d1b424cbc02184a52a2e228440080ad112e228c44f88430b3e04ac219809909ca3d646d9847b24ca0774ae493911f2203bcadb931a9f2345b4b1985ef1bad3d66270917a9b43010c25295171142200405681730b3e04ac0a386af24b6010c252859f2a2e228440080ad02e6051c357842303b215f444a8897114604ac2a646af809a07749c882fb011a0084088454da4aa48c493643aba1960bc406f85e1025612947c290d719ba08bc56481dd21c10bc606f8f91015236847dc82f10a9a3b24126804f1d42178409584e505ce0b8421788c30d5e42f47ec83ab21b60a9c9ff8be1039a0724598870b1eb13f6609584a500861abc1d585930886225c4518fd904ba4954b6092769fb34b84b6092c4875709340958043217a3f64270889d0ed60eaa2a6c12b0a993f6609584a52a2e547c7ec4fb99b4204ac17880cb1f710bc60958da105e12f865b88be10be62f9286fd34d2d824c6a86dc4e1265d433e03194faa197032c7ea50c3834a42fe2be81d4875751dc10693e105f60eaa85ed15504ba45027ecd133228209742cb91549f9f110c220859309b65d6a7c8c7df00aa14d412680df0bc2032c7ea949f1f223a8418785b70d7a3f3a7eac12b1ff9260635989809f733f6412e8fb88fbf04ac6d0854d8a9a0964137923a8a9b04ac90e40df8a9a3f5485e80df094a45e47d196fd265a547c44b88a32dda1f7a85ec54d221941e64538854a01b01b423d845a9fab153409593468a9b3f54b84854c9fe34fe4111833e8a9b037c7ea854d019612ac3ac84a52dfa3e4c7f28ff91fde3fc4a8f454d9f0640342558759094a440cb7e910b220e1534b06500d89561d642528043217a5bf486190bf2eee229444c93c7088101f60fa800700fa03e2804c32720113f5606f812b094a38a48bd847f098e15cc04a813709be05340a2857d038a073c997934109ca0b94270958727d630ec2a78db88d5f4b2c12e925a85e343c412e90e0832f05ec96940df808612941788fd501be065c357900d0b26110c44b88a32dfa22543ef500d894a010cb7e8895201a110444b88a30fbd403626d8147009a3aecb1488952dfa12ac25280430866026479c9263267e4c648e5932d0fbe12e40ca853309e6229445488a711621fe4a9b88cd0c4a02b49a485530cca05cca81857304fe5f5a44ac06d08f64ff23efd33f263248c499646af832e3e8c06f4631ae0212020cbced1032d16162c295552de91616b14817f299a56b40b744dd8cc619949c682e705c218d448b93630c35065e7ea80df05e240340cb41db83b602b20cbc043094a065c2218897114612ac3ac96fd1fca5dbc7f7419789561d64b7e80bb01da129402184330132164c8038fe5096a018c7f78ff9246213cc45288a9115a229c3fc8899119a02b422081730dc2137471e8fb31fa605e47cc80e3112a126c296939329f222c42b98fa50b0a18c42a981dd0d5e065c3ef87e6a01b032c06f5009864a0aea7ebc6e70ec939ce071817f02dd037e06f8ed1221938ce0b0800d049122de026974102320be419f412183ba38ca06fd10d220e3f5417884a500863e0c06f85930886225c4518fd681bf3e0cb7e84ab0eb202ec07684a5008610cc04c910300ba401c8768e7322163f5c86e84b1114a22b43fc8899015a110c220817302f21b8426e90c901c6225424d852d272653e4439857321a618c42c28c9903ba22dc3f3812101bd22560b5816f03462252803c27f280522561bb88950c6e19827ebc4ab2dfa442c3ac977722053f56714812b268e3b4623f95969c5304ac29a80cb1ff914d6095910e85e3) (ReplayFast.packedGroup 6 0x4b40754c678dd6259a62fcc6705b60b3462f4c6798ce0b24644485b9062216c719445d80e61172715ceb72c5e38aa8dac2f505f206840bf8168a3571ae436682f305f2138c08c51a985ea0bcc211827f07a5469e451963296af08b45ab5199895e06228cbc18d2d31464601e80471c450bde05182f705f210dcb69518f828e3aea66dc36719b5461e17a82f304fa461a8c4c18106d5461e21183d280fb002403e518185ea0be40d0818302d1455e3ae828aa2ab197c2de4d4f87320e1c6a75133907e07d27aac0a1226509e613c8f549c9b07740228e4ca267012c899514384f63d5289fc2ad281d44ce17b82f9086e5382894c53b2db9449635c86cd09c5446e5e6838d176543be08983590231435e9cf90a2a1ab01cc21b80a32ce25ae4b964e4f8b46393a85ec4fd0d8a574285bc58b0bb142b6af282fea1333c6cbdc80012e7223aa847d6b32792083a81ec25729c9409e85e88aa9f630ddc0b744dd8b621372786c1dd013e3c323fdcfb10881111e22387fa95830174560502181ba5752009c01328e12c7658f864116393f9e25984f32eee1dbc45488cd0aa13c3606e83670fc221547354edd84ae0d9c735424ba73e53fc1254da1a9fe4e7a0c3c27d030e5c123f7c46d00ba08bc3f7945c956b0d4c11a41278c4e12cc33c88f911f6214c453951b2b41034e06981271e01034e6d080d32afe0514033977f295d20a6387860a81a7049cb0580d310523c42307c7e50c1d20a606981271e7e3be4a368ec121c60a5c75387050d7a1ac43848f090b7620a472b962f207a3c32414c5c309660964b628ab50d1e1a5442a8f0d1e26229c2a68f0520aa3bf2315c533105253a2069c0d3024e582c315948722c918aeb05812701a6482c31590872c16049c92581dd2c5e4c2412d804b008a019ca3696af2e0e0a5c13e93052e6a4b042ce885505fa5c2a315d60b024e034c905946d27f60a5c0c9924b04b2554cb0992ff236a14cc5a094e9090a18aa069c1271dfe034a6d0c1271dfd2036259876f0aea13cc2ab40d3a90e034a254c0412d7d034e0338edd01a6012c813808c81a7019c76e9553024e51b49fd9613052e0a940c99373012a11ec06992e52402456483d91ab247e077412c853329d218bca4b824481a751b49fd955321c6064c14b9613024e01ec15e80b91b423f9c841903b209a41f48409055114a034c429880d2e6a12a27f3c4a109664bd42e18fe7240a5b1485b91389fcf1a54262858125f5368625984352c26554c87181271b42420c826907d210242b48174da1896610d4a3682972c26554c09380991b4244e4893915f223618bc0ee82591fcd368604c84b3086a019c76e946d054a4dcc9fd809508c2064c14b81271b42584caa9908f216e18bc8109203240e42648c4502184b240840568175235d42de9209245231e4154299958d29d1423e871908ea163204c44850ad813e18bc84cc5332b564152847c12725e941d604f862f03ba5ab2810c62f0ffe1fdc42c88a3204141562349556a08f18bcb5b8ab4a08717e430395c8a0430914004945c9ccf4084733903aa04309cc81050418b3a349281ec59d0d1e32dc70485f31c1927ee4fd81f1141538a62ce8e28a04f4dcc152946c825304a4280502184b64132735c1dd2dfd399e13091dc9ccb14cc0bb836703ba18bc12b96ab2909397e72f826f04ba477272fd1f904b248ca726c2fd03f1392613f841e9b43368480f804520753686020803f224d1f7e0bd82fd26d602b20cbc25b2b91049ea438e492d2e3924abf81271b421f7c0cb960b1cd639a4a3682a505524dca724c1271b421f7c0cb960b1d1a411a6d0c19708c255f46d090e320864354232903c9b431184a3547df9d1a019c76e95530fbe065c21990272afe5dfc0a2978328da4fecb0990e3052e0a9472f8e491b42393425b809d0a6618bc73284a30b361a3cbd294ab112e170c221946f204139967328e6726e5409eaa981270fbe065c2199045202e41042518627008e584c871902720865e942cd95daa0a323e447d8899114e110c000945c824f049c746c04b00ce5594a8c93fa9d173a34745833e9c9709f417041278fbe065c033960b024e42dc7358e691dba51b41528e4b26e64142814c62920a9392ebca9054824f1f7c0cb812709464292093d5531c96438c09390509c97554c3ef8197086651b4b0990e3052e40a472584b7013a14ccb7384b7086642c482995170c5e5e4a828c4610129049e230946d054a4fecb05812720a25ad4a999670a0a3065c819d033211e11bc845503388ca118c84c5029a15a57048284e4f84b61fd2725d0332b8240a23efc7df2c5e065c9fd9393038a55fc81f47dfa90e58bc0cb960b214e4de423d84612e12554cb1781970fbd39267258e49067d39367278e4d067d37d63b78df49f9f10ec24784990cce5c343324f55809e3a82774c59f20e936860338e611cc652ba4a1c0492b362ad2223c89b088d21063b588408fbf408c84a908d2142428c2cf804709c213cc7e784448c57525ca724585ad8e02520cbc197049a250ca3682a50256161479e8f548b0b065c4a187de832f521c4a190e32c2651b414b85850256582c932934d0c5648747748597032d18ae3158ab49a4b349462985f31a5118ae252804310aa216444d87ff2a2e18ac0564943a7f64e4c0e38943290e3682865d5170b3e)) (q (ReplayFast.packedGroup 6 0xf6461881d923561084a6c4f43828e0f649569279028e0f6402693dd004201ac03494a526be0aeca61830903ae045c1b181bb195a27849058fa89d07145c45bc4ab25ed145e0d4914b098e11fc18884ab0a2e22dc92f92a3019a443a45bc5170352452c18884ab2c264fec0c99553290e3ed228bc1a92296131c23f8461062212ac24984a1052e04ac28b95532c264fec0338e3303265624915930f113e240496c817326463d0c98a82f306460cbc8928e99116e05d47414f43ac7a3ce493b8f42a6470a5c99f978d253d4c56095930f112e228c44f8859086613cc5048009262a166caa69323233a5ed4314922ca6470a5cad2869d1bda16e4aa89266a62b0a5c95095a524c54b6602192d9112e228441388a310022824056800704da55cc8ce530faa3e5c3c970d48722f14b66021933f253e5c3c1369654a45704ac14b9319251a515c9284517835204ac188851722062a0e066928c91db18a49154517898e118423f914b035204ac14b88ed15065c3c44b88a3259a145c87352cda4623ade066929e91db04ac476859b15074a84066910c91db04ac02184a1052e110c44b880311464b14873910d0a2f515c86e41a9a296131c23f8461062212ac25684930922128414b907f21464294846859b259a404c96490a7150606a434e869b20c242a4153842f0efa53b4ba78687087f13fc36485da83530a5c851859b1506423480992c9214e396c72c843f03264b640d4964720c24fa4402842911da413c1738629291d10fe2b584ef2cce229444c843f19c6051c28b81d69507404c84690a11d6e22944568899101210fcb2384db19c60654b1490308a2f428c2b58a8309de42a446196670e1e22945a78dfd1132145c21f52d9852e4b2c85152cd895a12ac852907f098e11fc8518461052e034c83092cba8ae413a964d6c1286e49da962c4912c8e58d4b3352ad809e5d0a93bc68f0b86189c2598678a3db06548f64c31867a1afc38291d318622e128a5c4c708c212ac256914b212a034c07792eaa2974a5c25584ad094249dcaa99613290e4fec0c9909522e24cbc8a5932aa4f3013c046806b056549de94b90eb212949ce27092faa4e309b4aac526faea6083a936d31308ca4ce2935c0cd2501497e077812b08de3ee28ffc019004202428f7d1ef23fd3ed698d91cd268245ec2318fb4a34303348a3514ba38244061368b40a1d703348835069a1ee033483f4ec584ca09b490e4e1da2164a7c06690a09a0f38cc15a4cf7a0fe338e270902299bf1b3427f4cd3a3b65eea1ecc3f50802075a188c47b098e5ad423d806d08b616042be84ad09562254384822506220f6404a4c339eb24bda617ca97184e4f0a1ecc24d029a072c0e78ec526b6100c1fd86b70d8a259c3b083d9062a0e8496b8c251866309c6178bce984f2a5c6134c33849a303c617c0a919a5309661793c3152e3092617c79b0f461e546d5431188f601b496f847b06220252613c7af1c392a5e3da879f152d146628c9332984b1e6c3c98da6952f1eac70d48afa3965564886431186225ad4112870908f601b422d8895095612b40a68a97098e16042be81cf1d8a4d6c1fd86b70d8a0c5c3b097d288ef41a48d0914b21d655649564311862211ec23b80948c8b0cc436684fc88ef11ec54b4311ad6a0894384847b00da116c44a844900f622bc322819306220254b108ec486231394255832507ea100c1fd90bf062207540e883a10b0215f49ad92d70ece1adc66f89671272285c6718d131a72341c1a48476942f1e6c3d18cf6927333d469987991a6922be24888af08020fec0b648af8922058cb5a82250e1211eca2d44778c06146423b8717115e2492322d25f112a1394b5a85c108f601b422d84ab142e309415b89390d0a16e4bba84c72db615f485f86451852309c61c8c2f186a30cc3cd85f7087a4c1a85fc325082e0fec8804c25ad6a0894384847b00da116c15c8423284a309415584c726e615f432281d0942f497c44a84e52d6a170423d806d08b612ac50b82b92eea16e4b6d8c250556131c2be86451852309c6178c35186617dc21e92f4984b089415d85d9066a0fd420086c9217e13f250bd6b5112a11ec11282b70566285c342832507ea0fec6198c252eea30e418883a10f464b5a92fd6b5044a1c2423d806d08b6554c9fd8e33034e13f4366945aa2a313948a892c925b22eccb3e44478086111a92ed25d2c91111e22380aca4bb166c2cf9044a4ab12bc8c45253809a5a5291ec681044a42da91ad5d90cc148961c68776a447063c9dc521380e25cc4063520b8afe52f23aec75d2bd9257e025895ea4030d9cb79887f90fe0ea28fdc2210b1a176a8fcc0d301bd47b625c84f329ee599a8f5c0f12d35479e302959ca3cb0d7c37487d112cd477e1a380f506053ec67d8826904ca47e27d8d27b04de47c20a1c4e501c65cec05291d3224a32b402794a51f6204340a1833f03c6084401986f51fb53ec627280e3195a55540c284e3099e3ec28e9c6b12cc52ece27092ba9703303c605879d17e50e865c083a117662e9c1c18ba897670e541c48bb29c0b474c8ef8d9b0f4638128efc7a10f7236b28e9c7b50f661e6c6cf51c780aa0c2c1094cd3874241c2631ccd318a20b046314cd3858a0b3c6694eb7a12a428480992312119164631a85909c674ec420080c286db1cc41b644d589aa) (q (ReplayFast.packedGroup 6 0x79c36486c30b1e3baa8c7c6c90d6a138a8c3c6d700fe1474a05516f8bde178c642516d8bde32e265accb522da32dc2f28cbca2db17fc2f98e08996b18142f585f71969454e36185bca2a319c4356493f935e00cc22b81330a011dd633a86ad8eea1a9c483893e8b8b19cc353890511c250542e286ad0e251636110858d03cd452e9e5837701c614fc6c247fd8c5e1a5c3fe5105832e21149c050eb8d161a1c11285da8c5706543154b39966e2c1c3028b38a17f096ca64509981ba05dc07d506981ba011c0ba93d52d25381e23192309aaf15f4262444784e6111a6a8c18d05191d5e39687510eab59044d446ab84320b14041823a88271d543558756881f100ca89431b88260c6c2074d1b8f46381a68ac3a30722352261cc46b09e6355a615d3e323b10e561ca8d15185a153c6914395872a30ac2a28c38872b151c2a48d1a87070e0c1ce83951aa12a5e61293c3152e36a2307c60f11553ede1158fb58462486a2c8d2270b2130963b68c24888f12942234faf88ca42627a1c4352f69107e13b841e9c1f0894b8148ff9e7e3eda286c8ff0a19379e21a95369b2f093cb6a41e58b5a07926cac18d230d364e071959487db1b948ef436d87da0db26c8c04d231d0d3e1a9834e857304c415c412d825a55e26c5c4b7296d36160529576842b0bb410a4d29813e5352693c03928e5344e39e849e9a1b43440f580c69a0b11940774cff830258c23f9c7e50fe533f6235977699df12b476a47ef80761fba61dc7790d0d02fe23c84c680170a6425c819529be56e4402800b017d2f462be948297130314158950a965b10d4bb64591997e48ec129927e83cb07942e9859091db189cad99382915f099c0fb47fd8b860a6ca1d46538d0e50a4a094621995a53d2290c087270e36da28cc6c92d0d14461268f1a8623074c0ea835d029d0ae62b09508835312ac18882b90a3230ec0d480d3025603bc1d0c463263506a65968c3b0a320ae40d484bd0afa160418884ab095a0e8423bd3fb038a02521d0c491094211dc1d0450f8a1e14446ca87af1bcd14463ca87a31b25143e6f08d8f0f32378a23bc4e50922128404a91ff0396073c0e2816b08ee143cb7b95312f09143e28782250c4216e4649921b268e09cc8ed828f0a21143e159828f217d11de04a8129039605340a29385009e3bd4048806b08ee143c2018c970f1511de2908463115e093423b80cd222514868df916f252a441499492712641143e0e781cb026e15cc3fe84630a1e1484326c4e122d514860218521079a1934be382108a43073c0e586531712343405485208ca7344c0548be88c9b2284400889f11e61d2412683cd015a08442c98bd10c9a194c34f88ec97a345b44ca91bc97131e6c3d18d908ffb010c67f88af079a08442c98443112e22743fe88c51b7236d43cd852a915f010ca3b8c310b26110c44b87fd01522f423fec8a309c24f1c966916a874313943b38095270a47fc0a681cb039e0714094816b07421ff40278ef51a4e34123fec29523de22bc27090e10ffa45da457cd0d19fa344c67787a317110e860a6814508061e3449b878b0d66325cac1896705225a84b9583a10b7247bc96b9151192622bc8a94d0599fe383c6824d278ece2e24287cc25185e36b42878d969a0b03bc0218d05015a4b5c13a8269256934163fb88a322264b3498f4c3b8a320ae40d484bd0afa160418884ad165a30ea67fcc25185e362a61dc4e519c633cc6da807b012a323c0a2814d039e071409482d91b0a30ec6d880d906960f9482f881327d622446dc87a3082133ce231908c987b073c04a4c3199fa34142838cfe8a3312b484a82b909561464095932e965b06a425e95968a3306a425e8095038a4fec87592968a2313946948d0b1a02349c67987b50a310f6693680ee85734bac0d484bd0b020ae4288831109560f6428bd2f525f61a6c97b43d98b025b6c2be83d909ca3d0c6188c3d09e6457a1ecc1470a2e0f642878513165930c69398c3125e93d0e6da8e8388d24bd259ecb3d26064c2c35092868a432f8c6da8ddf0396148459b4b3d967a4a1434d928a987b5b6c28b916122ce30c638784691b8d2cf634f869d260d145e9fe80690a02051c1ec8b3d0a4236ea15cc4ab25ee4bac0d484bd0572565c8ae42b9835215f497984ad20fe12f424884a10a2e4a0404a80d30572072c0e290f723fe093428dc16b2ab246ba28bc491062206a425e84ad20fe14442be92f309e603b427285170b024bec34f8c311b76033428d90f7167a07149fd4c31ab124fec83445178b024bec2be851725021a7c6e880cd2b122cbe9fd90f68a2f4bcc04a80d30396071409490f723fe05ac61e8195235d144618892e287b3371c0a393fd169e01a428885011be506a6188851725c63a0c28b81a909420f64aa9961327f6034c0c9948725024bcc8d7910122b90f6628b90f71d06145c0d4914b098e11fc2308493052e0f6440193a511460334b2392312c664b140c98f050b824a0c78192fd25924bfca1482a7248a4dccb9a81d72902481a1ecce830a2e06a48a584c708fe1184255849109420a5c3fb92f51e023bfc96492f9186245740a383d925763d0c90284a902e603340ec8b2f250130c601f8c31257609d49ba4c31986209341369403250130c601f8eff1e0202b406681732502108c15382ab1f5d0f660a3804d0316) (ReplayFast.packedGroup 6 0xb740fe821727a24c3c9948033130e266c4c5850712d904265f788d50212315246ac359062a1bb435986b7283e046c5f781cf0832070c0e4842f2c0a1e2c9ad854f11aa4d1208dcbef06b205cc5ad811b192a0c540e186f718f5325608d817317de31560e18a5a82372d6c0b98c5502362d6c70589ed04661064622810b020a051c8ec877b1de23a7c0bc8e628ef70d64182877b05c131ee52d816929525b1a62ad4f3015e042cb634c0583c6083a4f4ce5b1dda05e474d411b82e62fbc1ac811b0dee5c442d8831513d2070c52d94f31cb63c0409583aa93d30d6408d86f7062a5c441008b5b1c160b841fa83050446073c2b4900282372d6c1ac82f31a9a27a430d86ed141e046ca9881e311cd27a64f48b5b82e62d6c5eac4ad17a92d6e1ac95a917de08cc0e78419038610bc6028e0b188a54c45ad8e5b21460c1430d856926d52d6e5f781cf0832070c6028c45028e0d6462a81791d363e6418282a516b53156a488fd3054a4d42622d3d9188a437c8704c45a7b241c2602c173180721440b64bd5a9e64ee4b634b8184322ad41a986d72ce92b7e0bc91ca95a72e1c5db839117cd27c65af80bd173927b60e784c693d32b5c1704985a5761d3497b491f981a30443cd8c1491ab2e0446a87ad0f2a2fe246acc110f662fda2f8c25d04ea492222bc45709b108ce2f08061046517b62f68bd716de26142f7936b17a917b62f6899916f24dac2fa8c028bdb181c2f6897326d62dda178cdc505e232542f88609197917562ea86330a0a1a2a2f3c5e711aa2ddc2f58b7891ab1814b2145e796f6302c2f78c048adf15bc2a792ce8a17142c2f8860916ed142e5b785f317a9136626c87470d9d141638383f9060908ce0e185e713e236fc46a82e1040a0d648b681fd00be247c1138505200608cc18a450593ce181456142339b7e0d64187814f1b7e1adc2f389f111aa0b841028c9322da247c10b81e9057a23dc03d81cf085e4c3c28583530c0a08cc6eb8ded188a37dc42393d70a09142e65b8caf0a161ecc999491f8e1236f203cc08908aa031c03c48d593e236fc5f7835905ba0fd456b916d0dee0c5448f810529e627a4111830513da18142f98d7b1a5a235460149ed93da17ac5bb8c5511aa31ea4f6cb7918fa235462b49e995a627a42f589ed13de55d24f4c9eb13d24bfa569c6050be62b5456992fe93e335dc56b916d0dee247c4f84ad787ea1c24112830493e336fca798d7707ea0b742f08bef11ee0d6417986f7062a041470689f104460c140e78ad71a5e31642f78d3095af1c2c56b8adf0bde301446a8d7c95bf302c46a8d7e95af2dec63f8b3b071e02a483749f195ae2b7c2f789f113e655d256fcadf15c255d256bcad715b255d2706c70927d24eb26e2c2f1192a384c2fa8cc29aef07246bb82e09b872f645bd85f5180935de2f38dbf0bc20d6417981fd040a09ec02f8ac717fe324c8b68e0d0e1235dc9b5900308aa176c2ee86391de535de2f38bef1aee507c708839325a61a6c74b48d581520e3c72945f991aa17e46e285f71b854d862c9938326c14f0e835825f2099179e70585931b7e2fbc20c81c303923704247849102da4f0c2f393c0a7b34f64811817720614f660bd90e0a78736fc1ac81fd040645b43848305044e4dac9ca8032a7830d641798315029e1ac49b9939d83c657c29cdcb6f0bfe2f622f3d4770bc2042c0a3820f03c60c14385870908be179c24095eea72b0c5435b80eaa71f05ec8ae4dbf9b7e382e24a8dc1839e13126dfc35906261ac49c78dbd88320c122f3cdbd0bce17e22fec5fd1b7b36f470486031c1536f62f885ed1c1917f66e08dbd0bd636fa2fcc5f90bfa384a9c7c3592d8e283cb88938726d645b29c5cc050bd22dea5e2cbb917821e745e2536b84424daa9c3c1cf0ad14e0e2ff85f713dd4d864f98ae10bf62b1a8b6ccb526c238348b68e0aa6f70d64179843700ea400a9b5c22720054ca64c689731312268c4cf86dd0a0e502a8a5c0cf1edd2fbe0e181c926520fcc5f7938b27952fbe24b849122950e56054839496b7032c864454f96b62fbc5f5854f17f12fbe2a4854717dd2d6e5ae8b5b0a8a2d9a9a8c0cb21d94cee03880c2854b01c415280c8a6530d641f983150d660dda991d633211946868d090c0a64301c40645315894e41fa987c45309fd4c2e0688fd2a60719cca9352ffaaea5c42801c10b20050db63988875287e0db414d9602a5b3582422f52cd8b3e021ca598444a4a7051c92952b58d2a1c3c70c52018cb61d9a89fc4a5088544ce31980c5055a44fcb1c80c70d164da433048818e3e4eac3738660875307741b3920107520b148998880a52b1cf43c3528b8c525aa2941c4f30aea148a223c5a3088d49fe05193949f433e849698fedab2212bc14080b5002a4e4c7e8c1c101853e867e68fad1fa2227c42c84ad2d2e3e84b9a82971fda031a7e8d6232d2e3e3c7d093cf1fa11e063c084010ad949e649880c300de1402939c6d92b3a564c48e4fb5a4e247cc7da8fa4a4e349c4950822b1ff549c6116822f1f8949b62d1859d25e948ee656949aa45748c4a7f9398a44f18bca90520ba0f233f28f7c29f2591477e0f88086a3b310dc24051bf8d921b0c2a04db7807636da6bcc3671af146f6afb82a52e4224c415691538ac2157422f90b72e01356e0248d5a9dd71acc8a9458f8062)))) (q (q (ReplayFast.packedGroup 6 0x35a22bc6410db60b349818bbd18121cb41f48774883b0ccc00f849d27a10e4603086172ee90a1e2f08061050e042403c81c90386073c47b85d515ae4c8463d8b6716be2dac5aa8b710a2a02f488342878bc20d6403c81c9039e23dc37b8315028e01844c785e100c217b42f391d926d501e614385e100c20a1c2f08ded039237dc2fe88d50a0a0d646e08495091e124c03c92ff0baa1a2c1ac85d927921ad4801831480f30d6447b8bef0a0a15bc19b85fd1bda37dc0e48287083a370424a848f0922124c22b83f711aa0e442ea807917a50e462fe81c9050e23541c844578bc20bcc23086010a161bdc97f93ff0b0e115a5afc5ff173a2d7c49dc0bd12752d9e5d08e1116f624ee16290e68bab17549c58bfe8bab17545ba85e516ed17562f985ff17f50e4637b8390883b0a1c2f08ded039237dc2fe88d50a0a0d643798977283e042c1c885e71926370424a84930d1617642ee84552f650e462f085e727fe161c2ec85d528090a1e2b7833705e629c414381cf06db4e4c3b3428791ee2fbc282856f07ee17f40e4835906da56a40e78391050e10723a7c515258d10765dd8b5f18022f7c5ff8bf10a92370c57142878722073c0e485fd0ade0fdc2828bef11ee10741438bc50e9e2d9c6be8bf4883b1b543708be4850f0e440e78287028e10723a7cc150e9e2f9a20ec391039223dc0e785fd0ade0fdc46a850502122fbc1ac83150da210749998caf17d22fe460a874f9b7e2fdc5718c10850f0a1c2b78109083a4a9c3a78ff701a2427a3a7c56f083a072447b85fd07ee235428281090e9e2fa45fc8c108e9f072447b85fd0ade0fdc46a8505021210745f4851517f22fda2a7c5430252153a1c8c3590ade0cdc17986ed14e2259a06bcb9916b22e5c5d28ba3173a2e6c370872d0a921e5c06b893b119e1d3c3208b9e86db37b414381c90bfa23540848bef06da0e445c69061233a2e3c5c18dbd86ce48b25c7c25d24592e365f788d50bfa0a1c0e4810906da0e4474082c117192b8e28a879d15c52e361b68bef0bfa0a1c0e4810911aa0e445c78e80872349f42c98e532096198c969436d850e07242fe88d50a0a04245f7839124fa0db45078b8d1b7a394e5c78b7e86db49f447b835906da2e365ce82c117190db6b88836d1b7b412c96985b120e6094c91c436d97262e1c5ca8b8316fe2e445b486dd0f260db448d86a4872307242fe856f0a0a2fbc47b8ad3039e10745dc9531072214547298dbd26653a5e0669296978318640304391978230441c88b90971f2da41638b8e9d032e5c5d1839116fd370e36b86dd18211c561a9871496bb1814352428796ba57cc1ac8977050e370c3b34b5d8bfa15bc1fb88d50a0a042447b8dc3039e07245ae953117d22fe4608851517ed2fe6a988e8117f22e6c5fa8793254e0b345f94e818a2a2d8c6098e110f2e1524889971926892fa65ee8b9917ce2fa43cb92a7059a2f8a5aec1c9039e2d74a988e81182230545d18bf71b7e1e7405e93372e324422740d5311ca62fe45cd8bf5017a1e4c53291089ca74ccc5b3c7a90f2e304a5aecb6716ca2d743cb93329c2719d416386ac9b7f2fdc5b2854918292ee65dc8dbf17ed370e179856f066e29c2285c50b1b8538465b180bd1741180670886012a6938465ff860916e9383602980b09bdb15bc1fb8bef1b8212440e4816c9b8b4b4c833825120a52b8e3888ae32de12f4e9cd8bd298f72fd45f885ff16e517f60e78c7a8bf317e42fe4d2d895e198226cc30f020a042c17990032f66125c24c96e109b131ee2b783f711aa04245f7841d18f605ccb6396cf1a59351693e914702ee4672696c17311ee31140b49605004254bc69690232142425483090a920fe413c80984e10aea0a646a24d2d9d02033493e817b228d325693e914702f6418263dc56f02e60fdc46a810917de296c0a3962317aa315493e919d02f2418262ac0d1019e031c8094bd59f323dbc0bc8fd293db472c8e0870f23a127a628a87a9266515b6248856c8ef7522c967456f86b20c14358831517de070c0e48a5b039e141447b877b2f221c14385856e91ab14145f788f706b20fd418281cf0386072438586b10e0a5e4418a8a5b0ef615be2a7856f1e463a747668367195d1deeb1189e886d3030c159423384ba0da208dc3f504460c12084c9ed039237046e28bd506b2022421795310832070c46a810b021237dc248848f092a046c1198bef11ee34b462a95a905c21dec63d870b0e0e4dbc657854f0ade37b474e4c558386315428283050ada1c2c64a4d2d85e65c4418986b1060a01d41138b5a97ab23544f681091bee3704249848f092a0d6497f900317aa0c4c0fe81e30a0a0b841fa8ad71a5a1a1c3858d4d0576117c705c0d309012f560e48bd511aa0c3c3588dc1092a123c0848df702161064b0e877a9bef0d6408293949bdb0d9c7664dc59b8212f44f6498f9336263c4b64dbf87222e2a6dec79d182935f63c98bf89af701dcbb34d77923e1e9c3c98c0e9a5f1ea46064d2d820a042c16e83f50ef532be5db8bc10a2a2ee264ac54f1929263e4c38515131d32566a68f4898f725b4082810b04461dec282870b2f22153c7914c55820a042c512936b16b7186c24048d586b2053c0848359062a1adc07586f70dda1ac44f681c9283e5b1c08d8233057a23dc179807b0116022420c93c126e6) (q (ReplayFast.packedGroup 6 0x22c615841708460efc60283051dc639441308eb8850f01d42118359029e0c2c61540898a160e4403a83bf07820eb41e18359039e070c044814f02160c2c52d80af09b214141438c2d185230dc4f48c348a0b33b46748ce713d233aa143c28702a62e1c5c88b8b13d22e4a143cf9901a240c2044c075082e070c0e782bd0a160efc1e083ad07860dfc04580892dae15e460283690a0a03242bb82c1059e0a1c60b83eb18b915e603a83bf2dae051c04484170386073c285839107860d6417983170d624dcc2bc8ad709b21714852903f208211fc85145c5819a11fc99d8cdd1a4a44322bcc0c909b215be63185470af21ea42b7457998b20b1466b457798c6151c2a7856f98b60b1466c454f8f521e5c69c4547a226033485444d99d8a1362143c2c1059e31b46308c1716d631ac6328c5d18d21b843c98649050d142e213807489b3429422bc267207d10767628c2a872301d41e183bf0cc50c5619d9432850f054c3ab422389c247020cdcd0f194602a4167906082fb42a40ba917e821303348644105891e126433440d78152417a03cc10b029d01d61ac810900f207240e18bef00ea035c4bb941f0216041414383330386072452d84310f86073c199833b02fa088c24e856927f105f60a3839081af01d41ac810900f207240e18bef11ee035c3768a0f2dbe0c5452d814702fa066c1c8d6cf18aa2f520cdc1e306660cec111849d09b105f608481c903862fbc14340d786b2042403c8333039e10c43c88bef01ae05f40cd8d751b060e44640419b80ea04240e481c317de066c63f828705b235fa0cdc6dd00ea0d640848079066610c43c881c90386073c5f7819b18ee14541438c7d059a0b4c2bc8c5d1896234c56b95a9124a32d4388419b821207240e181cf17de066c14382d91ae50a1e93e828702a205e46a2962320c1066e084835900f20ccc2188791072105f606b8359021201e419981cf00ea10c43c881c303361b741c9872d08ae49f4499892d126a505443a883302fa0c5437b836f083a1d3c60f882518811076084927d0386308416c8c4686df0fac1b7417d81da051c985817c83370bb406b807506b2042403c833308621e440e181cf042e10747018cb31576310c55c86fd0dae0d4c1f581530a16042c082936b1bf617cc352891b1246237441a886b109a048c6f58547062607a45128239156a04a406785430335151e35b86f709fe37e422485c68a170d4c1ac96c7062a07a437b8df90bfe2094491884d0472125603d814e883b035c1ac810900f20ccc2188791038610746248c23072314541c88714883b01d406b81c9039e070c5f78153092a332428a841d14b6470224acbef0212070c0e48287092a296c8e0851505b2385a24acbef038607240e7841dad8e300cb678c44850f467452d816902da325400c84910161035e03a8359021201e419984310f22085c5f788f7050e37946b88ca506a610741c78d112b52376c2ff8825124621344838de105b208d435481e90c7e035cb63441da4fa0b646f0428780ea0d640848079066610c43c881c903862fbc47b8287187e35bc1f5815307261cb44d491a510fa296c49a83150da2115a143c07506b2042403c833308621e440e1821717de23dc369841d050e17fc2f98605092a0e4c93e82311fa6051c18a86f71bad125647b835914ae29546b48d6b0dee4dac18a42878f221b4c352891d119e115c1438d6c88af0e4c3a9441d983a31d41f5815307261cb43aa8752850f1b4c3c883530d4a0b64491927d254221344838393074e137c11a86a919ce053c0f4863f01af588c14a407586b2042403c833308621e440e48bef11ee0a1c06b80750e9210745f28b710da61a94491890717c60b6493e86a915a61904ad48bde883b0d640848079066607240e780750e92035c14384310f22070c5f78dc3092a115c2a1841d16c6302c5bd854705b22fb4950977508f204a224ac74906b22fd45f98b7316ba0b64491927d120e2ee4ad48bf10c821aa222bc7491b861e4422b8c0b16f60b64950929f17a24cec26f945120c1115e28a871111a215da20ec5150e220e4649288d30af101d606b828706b2042403c83330392070c0e7843117de23dc03a8c0d0f862f8c6058bbf16c22fcc60786d70a922b8a03ac0d7050e0d640848079066607240e181cf08620cec5f788f700ea115c24a8977283e1f0c0f1810b020a1074512854f0a16400c08d8b99172e2e6c5d083911749142e4bf8989134e264c1c8899e892b085c47b89a317462f9c4d08c1116fa2fdc111821f1b86400c28a82d92d8e07a47cd445786b2042403c8333039210c45f788f715ae115c5d1407586b20ccc0e481c3039e10c447b8297264201d422b8b6517ce30445be8bf7017a145416290e488af08840e481c3039e0ccc19d941f0f86263c9b5937b12fe26244d38993133e153c1c8c6d715c501d61ac833303860a5c21887910392073c10b833b05e60e444bb87c327a21a3403a854f092a0b3422b44958cea19cc6044457a55615b4262439198222df46038353058a171206bc28706b2042403c833308621e440e481c3039e085c19d8bef11ee1bb450796df0f9a0c540f481e30722107426c811b00e25dd45e080d708ae2f0c60a8b7d181a1cc41f48e1288af1a3422b8b6112762de222bc2cd08ae30044f8867521d1035e5ac8b9707d6) (ReplayFast.packedGroup 6 0x45b4270930f1672373c2898dd88d83046c76f86452d2e0c8c30e810b0d961ae431f85bd2c46464425684a30d9a0cc45778443113e210c9dd84e90d823a2479284e102762cca360c6b906461c943608ea91cf604ec2708b388d830cc43668c9322da4c3c1178cb9193e065c65485071d85187632284ad02361d64360861d08e2119c78a46c19dbe191425687590d961ae431f96970b7a588c08d86cd06621b0471a8e231c4e168c27f8e3709d213846e784f317a23902360c645095a1d6408d96232322128c5e88df10882225c45183948c8b1c8c76f461d9c6a118c71b428784be07742d1862909464e646ad9391113e0e349454279894a433a08dc6450cda09e457986cb0d720a1c2dd811b1dbe034c191861d08c21c948b68e7724363b3c06f829f1cc25704b178f4e8c3b3b7c19686450cda0cbc06982bb05ca30f42634279850e11fc9bc8278850f3b7c322866d01a60cbc19686c1050d046e322866d1dbe034c197832d0d82046c143cec90e6211fca4982bb050d046e08d8e551dbe034c73686450cda0cbc19686c11d4a187478584ab1d7e0aec388847f0eb2524c143c4c705ca1f441434711aa7e2154453883f04b20a7c02084bb0cda3c1c57996b51dee170cb6090432d891876322866d0d961ae431f85bd04f2042c7838af30d1e5ad470485c31ded09e635c847f14a2131c2c0828682373b7c0698e6d0c8a19b436586b9065e0cb417982792c5e3d54b5796230b7a3a9478585df04fa39f475f82bb1dca0bf414f8d3b023611fc30e46458c8a1c9c388847b2c411c9e32286010e611c46322874f0c7e1c9c36586b9065e0c8c2de87111e0e1c942ed916c8e9f191439396fd1e151c9e393874f26f23cea3a7c6451dbe1ae4365847f0e6216ec3a78bd11cb11d3e35c832308fe1c94365832f08f6176c23080d322da037a393c6451dbe2f44391c12b1cb11c4635c832308fe131c311857b12cd1c2ea7f8e068c8b3b7c38586450e6211fc39346458e461c44322900d0ea611849be874e8e233b7c78187111cb91d4e76f86cd0d72138c6c88eff1be21d543a98eac8eab034c44b8f191ce2228c0318a091e3d1d4e0248441088a12842cf84c308fe3cda385c7231dbe191480680d3065e0cb419183311cd23c3c73c8f1d1e9a3ca438582792c5e118c4528eb52f563d4a391cedf0c8a403406986cb0d720cbc3a9846108fe176c39885bb0e463c3c73c8f1d1e9a1c2c75a8f51094a229444c951c8e473b7c06986b90eaa4e4c31984ab0cc219942c087228eab3b7c0778efe8ea73b7c7a08727898606a4393474f9dbe130c9bc81a919611cc676f914325591c9e2618493098e1b1c196868b0f161f241724715914a2264a8b47119d9609e4b1796af2c464df47588f4b049a09f474384610b4607742519141259d1c2e7878e071e511b6e2358fe68c13032c7384607866201cc9ab90f08c0311fcb1045c5984a30bc6d745798b3e314a2b7c1c70185159e23980ee8a8f5a5c759450380863c6a1cacf2f1e3e33f478c43918b3a4412182c4a71681046e6e6811a850f1ae41918966833755946a896ae82b3222c18d411b8b463c1a085d1db1b9a3c1a057c567080a04c43c586c50a0501e60ac961080eb01e403a83bf07820d6408d8283015e042c9f7411b823601d420b81c308460a1c03a84230236105c0e1819a850f0a1c1828ee101a238fa0cdd0611cb60e4208dc14709ca0bcc1ac8075075a0f040e18417028e01e49f78201041215e40e78423084e0efcb6b860703360f0c2a3811b254e4a5c8309147072a18042b7439582ea4674b02816d28260e5494f456f97ba2fac2838bf48a8f0bcc1ac8075075a0f040e18417028e01e49f78201041215e40e78423084e0efcb6b860703362cec304929683371c2cb7094a5006626bcb0284d4823701e41ac814727de082403a83bf2dae109c20b81c3084615e41e082f3059e182408d8e5b21525294048847f214641fc3878ce30335046e03a83c307820efc2bc81cf084e03340e196d7059e182403c8359028e4fbc104842327f615bc2a38e750236024423f910d0b8a1c3c9e3819b83362e42304d095019a4fec883460787861c9c4b684e513ba028c1678a050a8d180e3018b7b17b2181c60546038c122dbc3018b788c1318243028bd68d4b1a94914826120b51a9612a826d20991a3637b85ba8ceb19d45b482c116d519d616282cf16fd18063008c110f5a302a300c7b31a5d17f681990828bdb11fc2dc45e7891e199c2de44e78f2a304a26cc3f90f15043613684d880f301e4a878075077e01e4b25939d021a1be42f384e70609179e20b807489cf1afc273439187220c122e3d0a520fe168c81f445788ae30aa03cc1cf00f1171694080d1019a070c5978fde80f301e42634505a2f626548e642878a0a0a1c7e245798dda01d41ac857880f301d41ac80790dda15e621389668aef07bc90d450b84b6413a282c0d1019a4cec7c143919ede033c99d9012811347dc8ed91f080f301d41df83c106b2022403c814f0386042c2118417015e3b848308fc5060a0a1e065933b21cd01e6045807901120e4403a83bf05e60a1c770850523e6105c60293728a0b4a8c94b8147228e11fc940926d09c2342a03cc08900f11366130922c850f108c03a407980ea0efc1e08359050e5b5c03c80ae850f01d42118391050e))) (q (ReplayFast.packedGroup 6 0x10e401784e509c61bd437886f90952555497d8437021e39bc01281050ad207140e780c307ba2e8c953827f01dd041608792d704060412254c10f02e6062c97d8105a5ae00c400e8437094a010c73784411142200425480ad049a09d412e8213020a47a2087c439086e2f842b4857d09f64ccc5498bef09ca138c84990af17c6043c37884f30316073451e8aab25ae0e645374a93887210dc2b4857d09f62f8400e92fb17ca58c45f19093215e2fa45494befac4613925f6c01d004a5b625f5c6ef0b6d2fa699984e122fd2f865f08be5803a00942b481cb01192f865f080a7092e00bc2b48be302fa2f940e2816b17cf03b48914be5803a0094046495b8a0e14744ad4be3803a10e40178be297c3007421c802f17c22f8e0a396ba97c313944c4917f25f613849994203804a10dc101911325f64c7cbe880cd254e4d640959001269e119c5efd37917bb4e8406f420382f20094b0a91d083fb07f4101803297b3563c2924bd7a2362f0e1c0839917852f4e0bd84a8978b2f14aec4bc9895609ec3334bc58b62428a5e0c1152f4604425dfc0cb21752ef62c09392977703b48ae4bb99f66094c7e247cd96be4ffc34346cb8f9a1b2a5d2cba51772348c3cd8d2097731e843d98d38974b34c469a879d1a3d2e8e066948c9743034406590e6973f0ccc2ed9428973b4f24a888210973716ec13d85b6973312cca1e4b9781da41825c9c0f516d12e463d5879f19992e3eba4823c971b5a044584b8b8dea133e26784e2970f0d4c1a48c7297070fdc1fa80c696ff1b5ca684351823a0f94435423986a208e4af283ec90470d1c07886df074a208a5bec35f12cd181e17f860726b92dde3d782d708192dce0988f9086031adcba641598602218c0ac4b71920e1aa20b2c3b902c92dbe10d823a96db009c00b811096d7447c076903096d30d1c0ab4b6781ee03cc4a94b658db250b25b1c357077e10c203ac14100e92d863848225067d2d7e34382250d152d766c38dc9070e35925acc27d2d5d2d568fd85db087600ca59dc6330d0d2b8e97b926d240927b602e813b010d0996132824f2099265606692b2922301244ca4457849a5abc20ec457083a414c488904490bf217c2cf80cd255d217e06691f688af107422b400b8a66002a282c47101bd11de0d693da82eb166c2378e42821337f46ff87ab1b3103b6571817501da029c6228f99238204248ce80d3084611dc263847f08f646bc92f827f05cd11de0ba8109233a029c0768ae31f3216042be91d12392217c62284231d363a6404a900705ca165c0a2814d0a0a0a5c8c6919527d25cd431491cf10a61a4447c94ac821305d45718f99167616042be91c910be11dc084485fa3a24704230847f08f627b48d791bb094a088ca8f885f25052cee06690c928da06a42624b3988c6547a597c22d1dd12c6e387928295f31dbc25b85c3204e2b02579c5b722d924d649a91a2897f11e425f4ae382ea2b8c068919c95c705d48d780a701da31140ba812b200e473256bc0f70601197632b865d093d2b4e1ab8210957318a412d864e94ab123c00e80b2940b11944c749f18dee04622d9c499087610e42d9861518761b3a4f4c75f0ccd277637884e293531e5453e475f8eb61d7c7ed49958b3e57224c7c62904aa243a2b2c5652d111b5636a967292db18cc255888092771d6426e493582564b4a499c72d06dd14de29b849e8e6312ac2d787310ccd24b6237951e91ef1c3c6e348d589564e32469c29928ad23462e1829b208d049e2e1829b024d21f60279778906b240c46d48338e1e1d5ea9e889e8eab138409d803b2a3e1fec44e88a103da1dac04b80fb000e021a3a9c4a529f51d3e255939309860ab4afb91328e631d6c36744dd84f61372393c72705b20b545e4472796f20b6c5b6472396d201fc57c471185d60f949bf86448db71efcaf546cb86be1c82337c35f0fa2319a322c6df07320bfa30ec6eb21e50dd637696ee82cb05941ba43178dda0d6c18b41338266593a303c8d910cd151e94a94230ccd0e562ba86da82c73bfc085c11b1dbe042c0b185471c8e38841ca82812abe5a5c7158d950302389c717861d1c49151e76f810b02361ae4197832d06461b3419882f30c0e588c2568d95277613a432285471e4e3a2c96984e102760bf458d46458c0e520c76f955f0c130a040e682e68c0f058c72c439582c6046c71196231c41058e0b182ef0c89058e3048df1072a3b7c32284ab0d721b342748323094a010c05386cb0d8e037cb4985e111421c9426288010b02058c056824d0c0e4e34af685bb0b2e1d92303c5e1065e0cb415d8af305c607345f041639dbe1b2c36386b902e646a43b28c4502c6126ca86866104f616ea1cac6452dfa12ac304811b01464e4c261860708c237c43ac9693112e228c1ca464582163cea304c10b1e76191400a866f0c124e4c06186b90d9a0bcc0e28fbc8cdf12ac33784c28d83119c06f46098236182471d466f8c8a01549c980151fa219ba1cac3951c75181e08d8edf090246f4303466f88c212ac76f86cb0d8e1ae419180df0bc21c942dd916d15e618cc9c6866104fe513c3b24645895646ac8928ebb03961312228c46708a1187617a82f304ae0bf466d410b9dbe1914b11811b0d82388c191832f06620cb430e866f2d2e042c36586b90c7e16f425686cd0e4a4eec71b84e91926) (q (ReplayFast.packedGroup 6 0x3b6461a4c6593b227cc3da89ee98c71cec7eb4c5d981a29f262ac79f15d1312e50f82db1455310e50887b51419310624c848f0cc1204640889f7188204144f1c9ef0f36245c4f9481190223104042801d0e0e0fe4218875f078e3b6475f8ea11d4a093c4e8481198820414192835f13e627bc3cd87b313ee20444f14c41820a27d424c848f13de19843d387ad13e647944f14c3b820a27bc4ec87af13e930de3d48a7297f31eac3d88ab697df0c9c9d949e98abe13ea2f2c5e10932123c4408085020a31043508ed90bc230dc2f28c11181a1d7c61d936117f229da2f2c5e1010a041462086a10d2a4a246218c370bca10ec21b89e9064e176c5f74c43893210ec21b8b9e93d3021476c8105092e0074017843107ba1d7c4f4905b183a2d8c1d783c51812073c0b781111775310608285e1186e1794042843b003a009421b8ad50bb627bc1978327066608946218a2b26c22fe453e84310ebe30740e7808d12c60b1403f8fbe8bcb17946258bf0986f126461b4bf197e23102625c5e118860d7c53e85ef13b117962f08499091e22042f24c298bc630a22f2cbf90bca178c5704bf9880e02140828c4b0bc210e45708c11158e1a84606865f1db23b6c5fc4c4b880e178408284390e1a1ed4387879f18222b0c574865f0e0e1cd47e78efb2d3d30f63838c358e6a3f6a322c3430c8930b607a912697d302cc7d8906b20b6098c81d4bc58dd216ea549ce5f185a41aa042c2bd010a30f40b184370876175c24c848f152619945e292f517d22b0c614c5e913dd2f1624c848f057a021461e81631526199421d84370bae2b545f492f4952712642478105010a30f461486671f9e30d454984392d3e30ec5e24c35886e10ec2eb8ef91e1230d47884bc5810a041461e8c291f9e2f14601c031003a24341054bc58932123c0828085187a30a4333873b086e10ec2eb8a93181e2f146068c3f18062bc453487b30bd62af495e838f039a269a61fcad90f362b72601c79b0ce227cc2f79304978b04140428c3d185212642478667086e10ec2eb8a93003a2b8456a8ae90f3e1e7453e8ab313de02cc0e685f3178a300c4cc4c29886e10ec2eb8b9b0cbe1ba46088c491852311c6258be915c230fc56a4c4ba60a491c14f90fa988f28ac51687a7145d30f60428c47187a4bd2624c499091e199c16e8c10988f126424788809887126424793f70e421ba43304c3d987a2fc461e8c4195c230fe2f989ee987b12645498085020a123c21d8437187a2b542ed936116be30fc5614c3d9526021424c8105091e10ec21b8bef0bb64d845af8c3d158e30fe61d8bc9182257646ab84d8987b04143d3860513ce27d461dc73528212a4e042810509322a4c61bcf09186e58f47884c37886e3be43848c358b861a5456a4a93857a2a4a042c2bd020a126424794f9010a30d4549c163152530d624c848f04fe199c38287071d4e303c61a8c0d15d22b843cf8a7c986b09fc247801d079202dc76082591cad30b681d8257209930ae24c848f087219946078735285d30466088ae515c21eac53e4c29804a0b749d84c1d983a2adc55d87a71565308617e915c983f268c4cc87a7133d307660e8ae50f662bb260ec7ad0f522b8260bcc091331305639a8bfb981a2ba43cf8ae0810b0af4082801d2b222fec0b1808497f70074ac88499091e53e438287071cae3a9c773826f181e2fec32f8d4c981f2864506879b14210216042907e981b30543d187b515e130063cd8a30810b0414042956d17f6300c6008c1697f71264247866117f62ba45728793181e2b825fdc499091e19845fd87a70f2a303c5784bfb8932123c3308af50f36303c57647338e661e8c3d78af48e672ba43cc8ae4810b126424794f9004a0074b838bfb020a125c21c8c0d14be30743308ae50b5e50bc3a3873314fa0e1c3d58fcd15c218648798a8d13de02144b1473389320b749bc93930c2a1a242be8732983b30346018c179332009400e9707272607047ef80c3019643da60aca890f362a02609c08512d130466088a850f4e2a02608c7b50f5e2bb2606c499091e53e45fd810518023032607c61926f1303624c848f0cc216bc24b801d087200bc9c9937909c61864604817302de53745dd4c0998121e9c3d7899f039a2a02604c9a315da07343da8a84980304149c996fd18063004a118c07a94e57aa601d2bb092e00bc0b981792bc646ba600c439086e13ec97592e325e613cc556898d0f4607345374bfb820a126424784390cca199ca1787351cbe283450c87a30f421e6c5008a0723ca28425fccfcf0e6a5a7a4f4c499091e27a20adc36702b52fce1e88499091e00c400e861524de510a5f4c5e108762fcc4f585fb0c0a2afc5f48ad897ef123c2614bf5811a47625f9c43b0bd617bc2f189f317d2279a5f8c5eb0bde27ca5f7cad90c0a27aa5f4c6e917352f96379821097c70a340594a53946e0e345294be19586279c3028ac6971f123c00e80b3078a02c2549c499091e09fc4f443a986a62e3a0fac36703ba0ea416a82c903ea5bcc41d4203950a29341c08a66821f54c408b41058ad2043c8008be125f6041400e802f040607040e2811317d22a4a101c0250186080c8544be1820a043c00e96232c62072c97d8be920022a4e4ac807f13bd1be631384a9a3b61fd21eec18d2c61080e0659112820b2fbc85484db003a) (ReplayFast.packedGroup 6 0x41404292050f5e2fd45618a4703e227ba4f4c43725c5192621c843713d1063e08287af010a30541098bf5141a2b0c0c7864913fa291a60ac1050e9219bc6158c10842704143a4866f1821024e275866f010a0414018801d012631dc3b383cf07a2310c10986ef182a1d82621c0850ece0f440828c7b12a2310a63dc0850ece0f4452a4c7781262df63378a2798220412352c43b03da07bc5268acd0dee16f2049c4eb0d4a2df40498a270796283a513c093149a02145fa8acd144e27d263ac8dd18db1a444894c658dd6138a5fac43b17e9024e04281050876007421c802518ca08143748a4d13ea16dc30c873315ca4f9c16b8a67070243cc60980931f9a09dc7df4c6580620074a988210985b1ee45724b7d96fa30ae018801d2a62082a5fac6e90b79063e5078317031e25425bec6a5142a021450e46a589d6021408287670d4a1e8c1e783d10062007437389930426283450ec48f003a02cc4a849fda41207cc50646a589d602143b383cf07a200c400e86e71326084c3b087351432293c3528ad10c862fd24c9c43b2e2e16f2352c6e7010a1d8439a8ae889d719bc042810513061a944cf84eb0f621e944d189a712971b9c39a876089d71a944cf84eb2a6225ea275c9930d4a267c00e8439005e0bec4fe89490222252c4d186e709d6262407a915c929719bc4c1894b020927f6352899f0cde260c08296f71346252e3d789988d4b19bc4c181050f6a2662274c11109d119be3378569039a1a9404281050ece26144d1466f8d4a15a40e381cd005e125c0b5866f07f2123c00e80b1039e252c2188357022208f24a5c569039a00bc24b81c702d61a943379367091e007405882cb039e27f400e8025011a30ac50e89ab129601fc7b481791f9928760a98a1d12aa2df44eb4c2ba05e431c0658f9893fb15a40e6802f092e071c0b586a50cde4d9c247801d0162073c042802505ba02342f889fd129e26b44e8815300fe3e62337c6a5010a1d9c2b481cd005e125c0e3816b091e007405881cf0d4a0214082898515ca268c57a8c450f36044c3378aec97c32b84574879315c925d63ce8ae08d4b02140828497005e108c61686a5077e0f141d783c702de30ac5c78975039e25d411e8c1f12f62524940866f0d3e262407a916292eb08f44d187ad13251a96247944917c2007421c802f0d4a04644ee8c2a8d4b29542118085092e00bc63283b302de1a9411e897498cb2f8452a8c2d0846021408283db0d4a28543d68795140e2864620c57d126d2f8652a8423010a0f0c5f086a58d4a4a1c924825321092f86082953117c130b60428497005e310452a8a0d18d631941d6816f12a20c2c6164c6b891e5122632d387003a00bc0888c6498d305bc11e4c6594aa125c247802f185a51340b54c41892e00bc1df83c5075e0f1c0b78c2b171e30b611e89989857041400e802f022204640e7861d18392f96018801d0dde2f9236ac07f0a261b524a8ce6712a1305e1fa8ed697f7298c3d38a6697eb07cc9044a0b8c82282a5f4c48f003a02c25f0ca1514221e9c5064b7d817a01fc7c04ad38ac624da4a8d0852d6248223afc48f003a009421b81cf011a3e722f8d2bf278609842f892328b5f2b0c3248ae48adf4d845f0423d977641fa042c085047a123c00e8025098a4de40e78bf4863b0c742b78abd0f262aea2b7c79d0f522bd218ecaed15e21e5c55b42cb804a15ba15fc3f506d1021611e8499091e021433085af16fa126424780850cc216bc2d8823d18820b2c18e8105183a1d7c18981cf057d1d7e24c848f0cce0f141df8105183a007421c802f039e071c08884eb05b22b845728a4712c626644e18a9b0a3a0474411431d847a0d741ab8421057f041460e8497091e007401781cd038e05ac08880b1188a305a042c085020a123c00e8951063a2fec15f832b06461d7c5f48c2a857f08f44de8c410596021416c8a0d148e0afc0f68a2b1d4a3a9c5694bfb92a20b2c18e8c4105b208f41af8705137a31041658085141a291c15f81ed14563a94569c75f2ef9254611e8917010a08f41e38bef0596197c082843b0062007421b861b12a2177cadf83f52efa2d8c5698a1b144e2b445618a438f362b1a513c1f12409288637884ea9437291c524879b149d2546165865f047a0f1c620808508760074017843707f21cd49b28b6308622fec1ae94f5022e25441638ac3148e258c5218a9a92a300740178117144e286c4a88a21148707c461645e584a2477218ec031003a4b6a11ecc410bca5d641654237847a0c7411b49fb93f607b40f78a42988302149404c35950a041421c8437182229f4a0087ad0f2a29e45398a89089627a45374a6b94d6186460845e58bca02140828407186a31949428c4105de319c60887af0c322a42633cc110c322a32620cc351881304e6098a9087ff0ffca0d4bf997f22bb43db8aba98cb0b541654c35986a3bfc780875e986b0b2c0428c35010a04142049280986b0b5493d4bfb806200742d88210859730d416586e70e0a319400e8439005e4e24a989445064625343af89d518c6138c4eb89df022e0e0407a914c9023277454d42cb98ca20440828bfb186a0b2c24784031aae57aa632c81113b130ee578879915d930d64088c3a8597204408289d9059627d43d789ee85970414042881113b2319438289d30dce27bc3d182cb13ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7460e8be1038e073c38389c312c627bca6c82d782a60b3c03f8f968273024c1098499091e2a0457883f902720d5c16b8b630862284452a83c1133e02a457086670c8e0b4c833423f858208fc82442d784262a0408282c304262a04211809315e204144cf8be9183a071c1658ad3138e4d9c53181530726431481680bd126a312462342c3839a307209cca4904262a040498af1020a04e460e423987f2506a09cc1c7039a073c4e3899f12ca0e941a380f102ae218443a89331882298a049c1050eda024c5f0879b0f2a2bb2049c085020a00c400e809305861bac11c953105ae293437288c323ca1784566843d02722a4216bc10505861bac11c86dd0f2a024c0428031003a230c8f285e109d62a3409cc617042204e211cca9f0f2a2a6a09cc76d09321a1c042810502722b345728a4d13ea2b6c1a281f10ce2244c90b88df09c2218c18141398eda126434386ff0f2a1cac5238ac313de2b54175834503e2160c10d81392dc22a9c26487ed10c2235c17f874d0b4d04e6523834505d6136c37f801d005e045c4b180f507da08e489a912b10c21dc409c886a85870b0c3ca879715650b0e57287a11575024e10980930209084e08282130eda1cca109c3b705862bd4082843b087210dc19086e9280227d49f38adb04262b941a582d70436299c38085ef0c9243cc17683e1155625a408f886b108e08ec609861907fd0c861618085020a2b3457286eb153e1b8421e8a9107fe178430b89f52a622b6c1a582d7043629342c181f1046a577463a88468587041410982c3076e1bac19081050f5e10ec21b873315362b0c32493650dba2a9c56a8703099230a42c189ef2a62291c17581f10c8a218443387ed11b21d2c2d34321820a1ebc203843b087210dc374940121e61ccc54d89ef12c62b5432493e70dba0d2c380821b154e297c264811f0a120bb41f0838710d60c8443088c1286213e4523844b18ce2432161c3b7020a0b0c1a886eb0e6604143d78085093210dc868863b07c65004344463b87fe185c31d43e389d62a321a8c21302090b0e0828213076e04143d7843b08721ccc51589c30c920f8c553870302461c4456186e913de43cc9f3834b04320b0c4b18a5f05da0e1c1a893ec8e2304143d789ef2a620d2c10c8a4703e21c42375c43918c919be1dc956c8c3b10147c344eb958610f454d43ff97da47621dbc105080e304205bcb67147603c44ac4085820a0ffc0428733010a0ffc33781051512024e4d48a84810b02dc37383b7012605cc0428499091e00743b387610e5e27a21dbc3b7016e024c0b9801d005e13aa1ffc3b7016e024c0b9801d005e0ffc275c1190c3a04421ffc66f0ec60ffc51b8a85016e024c0b98085020a10ec21c898507ae4f9c37584eb14d91d8e05b808512950ffe05b809302e6007401783b707fe187408c8763012605cc00e83b7005e02dc1ff861d023229342758a9e87ff0ffc0498173076e007401781110ec7024c1cf8b3d25750ffe0498173076e007401781110cde25a452680f1072e45341eb893728822872109c2130f5e1ec455943cb862e5b341ba43b7aa6202de33781051822254404980b70ec6298c1ff802f02e6125c0b7810507964da44e381531d2230f437983b68ec725441ff8b7d0f561d8c17986f3187925463378105182219bc54083ff010a04145358c3d0dde1bcc53b8a210bfe27623d5c3ff012605cc082801d005e254451081190e1e1bc477d8c3c87ff00bc0498173092e02dc0b7866f020a0ffc5408a890f262a143d589fd16fe08f24fec1050cde0ffc3d58a8115121e4c542895114011eae601809287ff04143378c0d18aa04143378c0d15c10ede21c89dd13f902de04981730cde0214082801d005e02dc60683ff0f561cec1db90fd02321d8c57043ff820a19bc62e80b78cde041421d843927ce24dc1ff80b717f22a0461b8a84816f024c0b98085091e007401783b70de204643b383bb016e510411e43ff812605cc1ff8ad3892e00bc0b78ad302d51eae61d87ab0f3e2bd2601c17317d12806017809302e6125c04283b718d12546042809302e619bc082848f003a1d9c1e6830b180602dc4a8879f1401300e17986f3187a123c00e83cd061602dc4a88a18944328845bfc09302e60074017811915af1bc421c84e29443024c337808508721d8c51b83490db21d9c1bf8b7f123a218c56b8a2114d92dfe1a495f909ca29b45bf850712ae5b845374a6b9e1629f434f81628ec7041421c879f1442024c042876714d61d8c59ec09302e6125c0178a1d02de510449b4a6b812605cc247801d13d202148b18767012605cc24b848f003a00bc0b78371077644e405b901f28820984af58a18943b05cc247801d13d11d8e55080f7149d0ede379873b076e1d8a4fec173003a00bc08c8173092e123c00e802f02de27a6058823c89d703dc8ae43cb956e1ee43db8ae0842730b455d418f85fa4ae2049c4eb0cde0214018801d0126063c5428767079e0f44105866f031e2a14042876707a22874500418f820a02140c79205130a19bc1098bf514ee27640f881ef14020f2c51b418f820a1d243378c11020a02144f489850e9254c43378a7d010a063c59e82771805063e0828031003a063c5358210831f00c400e8c350421024e2758085020a024c3d78985031e0f2c10989fd04ee4a0416a89ee93fb) (ReplayFast.packedGroup 6 0x2b9456d821d26ba244c51786910ce20b740828af5150a1c649f388b514cd0dbe2f08235046e086c0418adb0c2e2a42107c11d15da00c4176801d04221bb41ad89f503d2083cba2827706de259c3c885e10e0a10ec21c86cf0e520af4572838f150a0b9427583e915e913ae3c8843b086e4d94ab68adb14ce086c215c3e10e710fa621d843707ce1ab48a8866d26c62b6a1c7c791057a0b743e38a2f15ea0fbc3ba436f823a2bb401882ed003a018410842ed823a2bb424c848f08761ba41768b9b0cce16da176c48f023a2bb40cec619098504764fa82bd06a6067408e879105da28bc10c8ae505ca0b843028425085656a452691e712462134483823b0d5601ec54891d90c2a2b6c33986a685db047438682ed05ba1f6c2c0811c85db23d408e42a38f9215a208ec19d13ea0d4c38682bd087610e421b8105010a084c049810b150a2bd4383811d05ba4d9460e8ae51892285456d860504360a8c55a8847109e21d449382ed2e2e1bdc0e686cf27ce268c3948a67071e0dbc0e389ca85db126421d8eeb0bce4efc36886f515561c5c2838a9e854707a4352411d945e024c57a811d0e82299c1f482ed04262a141fc87890d661e344fa8219020a06741a986fd0e1a0af421d8c1d15ca0b84868855f0c0a2e6c4e58aab017a048c43682a3109a19cc3558adb0c2a2a420cec9f506a61bf438684eb145e086427c8105042604740498a8515ea0fe43c687410a86299c17683e9183a43442af89cb155602f40918817106e067227cd4c109d727d456685ff0e1a0af421d843709d61e444128923120e13e410b821b15b6177c9b2866d15ca1f5435182dd0c86285227ccacd13ea1c342ff84eb0f222094491884d06a60af421d8437156a08ec0f7807b0106285454882dd0faa4d945ad44eb959a27d421d8031003a10dc1098093150a2bd416e93650c362854107857685af011416b423f84ea08fa264c6e913250e5e1cb8bc288db10e429b444b88da1ff220bc0d31f410e761ce8d1483f7101c0fd43eb8f46309a1f1c4a329e10ede021913e875b0d849e94125824a37da157c4a3262906ae15781aa86ab1b9c365435189a61592057c3f91f4d01f63a480ae8003000403e434784ae3c32190c1492f310c7601f97be8607011c3fd42d784de1f7a15fc049219508fe01f888484733aaca4941fb984a30ba090c25d024107ce25193708333128cb93413d886a5daa09cc26303f504d68a19502823b02bc1098a8501262bd415e848f098615a43248aab13ea126451786890432047430b861515da2b3436a811f839e25a208ec0af04262a143af8568821f07c456840f793f6279c4ea81f313a103ce57489f715ba2b445278641068a07c430340f18432086c51440af8426041407880af14e61eb453e40af8126084c0788a89015e192453780f303961bac00e802f021e1bac53681cb12ae1424a988a3701ea45c2079c0f1042602bc3758a6d01262a243248a6f010a123c00e8025005e260c079953121e6329c0e28a3702321ba42f080c3016203dc53b90c1204610f406680df228d03ce4c18a6d003a00bc4ab811301e614248b840f1815e024c00e802f06be15a437581cd039e0b2c08980f10846047c757811c823f123c00e80b10dd6024ca988aa1134e293c07b8138823b108c20b837f039a00bc37581cf092e071c0b582cb06be1c140128649026a0cfc10b941b023a54c408f411d8dd654c44da8955146a295c4bf8a59023a1424411411f805e0074089849702d6047c4d8895312f628ec0a980f3223d047e017801d0226123c058811f016e04e68d09022823f0bb44c4896f129226341f58347023a2e4c381937e81e30734017801d039e044c24780b1092e071c0b582cb004a31141ba89a712f626244a4936701ea25fc046838d1f1e2efc80e40af820a04e451380af183a04143d381cf12c502be08280af144e021415e810b02721e9c0788c1d027a047c08e89c2827b00bc0128137083210a410b8be10e0e0cfc3248134823f04e41aa80af144e108c08287a70dfa03c460e8be1138607345699367183e297c0a982ed0e5a0e4c1f5972481e3071c60e40af820a304408280af183a04140e68c1e815f041409c87a90126125c0178173023e08fc078831d147e0e94057816b047103c61f98173092e00bc0e3816b0332073c0b9801d005e08fc08881c70596123c05882bf143225ac52780a901e2403c09e89ce857f123c6ab8936827b28644b583a701520d5408e813c847f0fcc1ab83ad086104f64b5848f003a05cc058802f0222293c0788b69203621a406787e9027906661d793ca823f041409c87a714be00bc0b9849702de08fc1c982ed02721bf40498105004a047c18e81c7039e273c4b583eb02a624cc1aa811d10f621dc40a8839042e066405e82bf1461047e08281390f4e0fe45b182d7183902be1a48437038602bc4ae8aa3023e144c5b242d7838e073c0b9801d005e0444012808d148e270c4b189ef01e2054c03f8f88847f0e4c176810502721ea437e8093004a08fc5038a19038e073c1fc89ad129e0fac0a9893306aa047443c887b102e20e410b819906d202f44fc423f805e05cc24b816f091e0074058810502721e9c0498025015208fc16b83f90606307451583db038e2fbc1b442d7803a009418e81c7039e273c4b589f7011a0b5a181c35705e6)) (q (ReplayFast.packedGroup 6 0xb6414589d0827f275416c8a46823f109c03e40f793e60b6457040f3aada0594061836916be0ada078c0f103d203dc1a585e1011203cc4fa89ef13aa27cc2c187a706921c4c4918925120e1fa408f821306fe0e941c6897313ae07244a6843b0d5218fc2de8eeb0dea0de44ef813f1355084e4fa807d023a109c93e411f8696178404480f313e627bc4fa87a713aa0d242c18713124e1fac11d831b13b103ce04480f315da01f4a2c808901e60d2c07b834d151e185456c8aed00fa1e44524834515c2178408e8499003a009421b811f0fa62bc4343872b0ce24a4c10983b51f9624f404687732dc24a742798aa8842701fc108c1cf12c9047e04480f315da0a8c03e40f381120d2c07b834d01e615a42c0810481e717843c88c11183a01f40498a4d1522192436c861515562b6c10d81cf12d201fc289940a81e303dc1a585e1011203c44fa8ae5149a2bb41a68a910c2a2b6c10d8ab51092213c43189272b3a304460e81cf181247ac4b440f181ee0d2c2f0808900fa160c3c880f113aa292408f83a881e301f43c880f10696178404480f313de27ccace8b71124503ce03e87910112160c07880f70696178421b834d01e65674491884d120e2ad410b821b04222a3427582388423178430a86a915a903ce1a2807d0f2217845708a8f0c2a2b6410d82351092213c431890b05fe1a8c1bf838d0ce2298cab68af081e303c410e80f2823f17844ea8a47149a2924041834f1472248c30a884d148a086c55a40f38112041403e8213183a27d403f811e81e302241a585e101e203cc17689f5149a2bb45c382370db242b2078c34d01ee164c08e834b003a0094078927d2e0e04742478031003a3e7c7df820b2da2128c12683e881e703cc1088583074a27541d48a48842327d45268aed0db20ea2079c17306fe1e443a68c1d01262b4c57282c3149903c604480f1020a03cc60f40f18c7e0d2c2f08089003a00943c8821107ce03c4046840d046e213c4938399149a567457643998b060ea4524899f07320724540440d847607244b940f18c7e03c21f4cf650407010caa540f180620074105837f011204742478291016203c410143e793b62a445478583075103c608e8e2d1f5603dc76f834b004a16cc30a8fcb01e20adc0df80c281e30d2c2f08089023a00949d88f7d053e274c5158a2f145a03c41f4421181ee047400e80251f3e17b404840f7823a12642478031003a198410880f7051a0f9c08e80f701120d2c30d8623031a2fca1f3c11d01ee123c00e80b107cd03de018801d04221264247866101ed0f9e018801d04221264247944286970d2c1dcc2ed071f27d416c8ae487170b6416689d286df25cc16c899886970474950836f069602241768aec86df0bb4572434b8c0a0bb44fa42c387164d9c5fd423b871e27d2107cbf113d62b543028ad884071f543378425040503ce08282c30425022604480f30dd200740128091011a186464e40f3891e0224261861923b10226044837f023a12642478031003a198410880f3041e0a5407bc4f901ee47da107c11d006200741088499091e1984044837f17c506760ce81f1148e1904526419d93ea19044f740f381120dfc08e85ff2dbe10aa044c11d0932123c04486672e2e132427c8569098603dc8fb85ff0fa201f41b783fe8113047424c848f033a130c107866101e627d45728a4d159a0dbc16c81f1011103ce24c848f033a130c10786610ad215cc382811d087610e421b807d0f8a1f442ff8edf24fa10341dc86cf0da21c648ec807b0056175c079823b13ce27ac6148641255d08ee1a58a79146e45bc11d434b8e5601f43c8834b07ce2ddc444888b287e233cafa87510ce2190455f402b893200740158025005e10dc5af8b550d0d0ee608e8499092e123c00e83b90e8d083e30c820e881b01f43c889ef148e2ba453e83450dbe1cac1f3840d111a222c43288cf05fe1d440f8863f17ea2b0a2ffc5ff13de0b5453e45ff85b20b6c4ec423b8bfe1b7c1a2807d157e2ac410d87c50fa208ec0798a7710960f9c4468b768bff07c432091f686df27d45728a4d159a0b641a286e303e242b41b7419d8062007410886e9091e00940ce84c323b23274046419d80620074108848f0339179e50683a3148d0ee61dc80b1051d10962128a52885710ac04945af98960b241668a7c8b4f087410941578732055a2c1c6df0da629222bbc07b09011596247801d039202c229bcd072761084e109807d1509024e03e809315e90d362478aee82b31b741a6839901ea056227cc4f9142a282c50644f98b5e191c3218acc89d719b4351442b8fa215a21f4c35307d110961cc838714690fa611d9409069d0ed6a0a884b069e08ec10d8ad8871f27541cc89d8823b0474176c07d043b16042b4420f88762f1208ec9f505da2b34107821d023a486c2fd8ae4823b08741768acd023a2bb44fa81f100c2293210ec20f05da2b344fa8499091e0074012821d142a02cc33481ef17ee118457282e70c86482482280ef0186071c2b4421d841e0bb4566811d15da1c144fa8499092e10ec21c821d03e2293417986ed141e54c436783b50e8e1f142b4421d8bc2083c1768acd023a2bb44fa82bd17ee185c56d821b043a29345079531084a0ed43c88a850856299a10ec2bd068a0dbc423884910962374464888d0dc60af421d84390c2e) (q (ReplayFast.packedGroup 6 0x1f4350810b023d009600e85e1043a123c1ff84c2803b00c42b4802b00fa00740128a3714ee00bc37596f714da255c2ff80b713b100be0158031004a28dc1758089043a04142b4807d181a2a0439a93690dfa0d2407889b914da19245378123117e141c2a195f90f16246c1ef840310d6287c10c89d8804b022410e81050f6a01f42b48031003a00bc9b4808505b6042c61e86e7138e2b1c5248025018600ac21d843717ca27cc0f8921b0c364d9451682e5017a4332017c2db043a04143d18569005601f46068ad1149e1bacb7b8aa112d602dc4fb401d811200c410e8085020a15a4015807d093210ec00e8439004a00bc21b86ef015e042c61e8c0d0e0a1bacb7b94010d9e045c343808d0e76035c3d18a4f154225ac4fb8a6901ea059403f838103d207b47c68f8f1dd609fc50c40d7803a00bc08b8a89146e29b44ab8a7913b203d4338807f1f2902be01585fe811300ac53e807d0ad2087408280af15c21e7c574936913860f9439a8031148e0d0c0788a9b0c922a9c0448123117e57e42a18927126e1e2c3f58a5f08060e042d7840a815f00c45238569005601f437596f71536258c0578ac30bfe27bc05bc1f102c902be03e85692dee258c10e86eb15361b9c3828031148e0214015843b087217fc4f7810b02ca1b3c0f480af0cbe3baa018c21d020a15a4015807d05e61bcc61e803114fa2ba43cf812f15c100c603e86f305e630f410e81050ad200ac0978c0c805702dc0188c6b005e125c1f9816f091e0074058802b00fa15a40e7801d005e2b5c4c48113188900c605b83f707e600c4247801d18d602c4015807d08720f1c06b40b780fa03dc1e383b30786123c00e8c6b016200ac05b856881af2774017849702de26244dd8a571406054c054902b059e277a05bc02f092e05bc00e81cf038e035c08889891376295c50180b7202903de018848f003a31ac058802b00fa125c01785690f9e10c40e3835701ee05ac06b8c45131103de00e802f2939035e378801d087200bc0e784e8806301f406b8031020a043c07b811d0f421e6c55b411d92ea2aca087c031057a0214085807d021e1bc461e8105157a2ba43d9891715e1043e01882bd010a042c082802b00fa2a5454d87a10f662a8454e86e7187900c6247801d18d602c4015807d005e00c40788aa113122b4c08e811908463112018c10500621e6c211848f003a31ac058802b00fa125c01780f1153a2624b7b8c63022605bc62240f195ae01f2018c02b00fa10e4408402b8ad2073426d807d023a123c00e80b10056136c018801d005e046424b81c702d631144cc403180fa00ac07883c7015e073c018801d0416136c0178119091e02c4012808d021e25eca068948821f00c400e820b016e3e2c80b807f0152253a057ca4703da2832015c07d122e00ac2f080f105b201f42b487cf010a042c08780af027e2924108816580fe0fb4af28236827f01f42b484db023b507c00e802f039a073c08940af80fa03c42b482d90f9e0214085802b0bc2043c08284db06a61b5c3cd80af02ca1bcca0f89bd06ae30f409f8b811f36047410b821b07ea30fc0e687090b9105963e78a4f07f257ac9b496070a860672057c07d0ad21f3c082879b01e20b64042810b00561784087820f0dde17843e7816507f202bcaf596072f42150c10981cf12b5084e36b95f917023e6c48d8a23063e4f5c27b420f8f9e04143cd80850216043c61e8165827e57e448e886307da073c4b5413f8a3a04fa087c7cf020a10ec0f489bd02ca043c37785bd187a197c50d81ed181d05960f4843b149207c40f68ac714221bbc8aa402b81e20b6403e85690f9e0214085810506aa047c01581e9137a0594377810f149207c4563410f83d226f43e7810506a61e6c08783f92bd64da4b038543033a07c44df965b154906764d8965b1479043e0878a1a82cb07a421d8c3d0b76286c0f88a4315a100ae03e80f105b215a43e7808502160d5408f810502ca00aa08fc43b0872083c2b78709023e1bbc9f9402b80fa1f3c042834d06aa042c082848f24362f9461e8af10056047c61f867125622424859807d0f9e021416580de82cb0b6430286d70f36486c5f28c3d023e30fc10d91871f3604fe4b585072dc22ab208fc43b086e00ac2eb411d980228aa07bc91700f903ce12e927c81e301f407989f707f203c43c895eb091e355a079c0f113c601f2078c07d020a035e3e785688127167c2d192ae80fb01f42d3408995c2141c553407d8772022408e848f086e03c45c783c1077e15a404987c90c9201f44d18a151556355c06b4093843a024a078c08906ae047410e8a130125022608e8499004a03c42ff838f027e02241bf83a5071a0dbc07b82d9058a179c52f80f3145503de078838f027e02241d2836f071a0e8c1bf85ff023a126401289ef13a2275c1c580f387e603ca044c0f1027e0e3c03e87910696178404480f72b3a247446788630bfe047421d877703d2047c5c7816505b215944a68b9313be084c969819d29ce279a109c07d0f2218fc209416581e217fc08e834b0bc20e3c04480f7023e2e3c03e8791027e1ddc0f4959d123a218c21d801d087200944f7822b03e22b0c2b2808d12c638bc7188b9315361bd42de86cf0c7e1ca4939411f80fa1e4409f877703d2047c0b289ef059e0a2c506416580fa1e443bb81e905a6) (ReplayFast.packedGroup 6 0x11a4964418383060752396c46f0b36080a395c5c309e637ba23ec06708fa3cfcbc54729a71e4aea38cd2bb02f246ba38bd4ff2d8103fe00680fe807f00fc9ba47139e7e3be2124c17304911c46237898e8e07168c47895b0804b189c0124701896256ac67e46fd8e162ce2099c1331b751bee231922a8de757ec85146dd8d3a1b72376c07322625e74bc08a248dd7486c8bc82fd25a11b96116859d115d0cde6c983368dc7562493c46df98e231f41c08c888daf26bc36b81188dbb1674b2c46d990b622b236bd3cd02211b56344840127e10e6e24983f685a30b441cd927c8da734cc3c98d308da300ec000456f8ade346c6ce415b84ba056a365d2950f0e1cfc10c467b853619ea356c09f0d3212dc317829b2f0e52b21a6c8cd0aad000617e82570a660d341b38177290a20bc000882a8cf718bc33d8d968d5718bc14f953f0cf7240c33d46a7a992413a352cd310f3e33d21f6ce0507da1a943db87a51c311a961f68e051b521e746d246a3892e4f2c05282188b075da42c14683814e2f5232ec9e51f25192634b912e86a7027c1a940f58bc203d2082c5e1020900ae1ad802a824f0954093424f849e1972303d3ab0c0d15be3d7856e8acb12942b243bf8b620efa2d4c46b0c910c561978314846b08d4aa8458f8b521cc20fac25103e900a6014858e8ce70124b294175894605d2093c693024d19be23887548cbb1a5c468400b84aa002a324c03913d90c5619c83148c8f1c346bb43758976489a175c1cb012906ee17581ba820f0ea4083837489f30d9c27c46458d6a1b0c3b24643835a5c52320c3a90df65eccac2463b875237a2315c4d70d9d188e19c84fd1af50ace60b82b28c0f243410645ff897218aa2d3c7ad0b4d17b601e804700863d720bec17d17ce40d22f3ce011bfe1e646cc45c99336261c28e89468b8b041c00c972e87130e2496b45b389aa00ca2d7cbcf179a1e4c5e545698ad258dc6a583931ab1169e3d987b91b55160eab696f92795042608485831c061ed46ce45838f5e1eb43d38d9a8adf1e543d68d9e8ad32f6c5da838d17550e1e5eb8ba717620e1c5d44405880a03da2b2c0431e2d1326068929e85a7038c26442c985920b4c16882c11a7d0b262b28cd5059233d22b2c2db059a333a27cca5d0bee2982159cb5f05661a2a27bcd4f1abe0e046c044eba1462b7c9684401880a100434544e9a5ae42a40bc91d0899354b40b5449f92e2265a1f6ce05278a37f43cf8d98873b0fb41ce860523a90e7660585fb17fd0e26be890a887070e0cb30839d1aaa0e246b143eb984a171454b83eb0f4e36b21c1c4070706598224cc263049e48ca24bc74506ed123eab696f906ed0006421881d0001122e20295ea886f11bc21b426f84de10da20dc2ab08360b9221dc0550616062c0a08dd485c70aac20c82e282bf05e412e815e83db05dc0f64439abb20f043c587cc886f167c101c4a50405040602282fd0272210408042bf845a098c17e82be86d3027c1b441ed849e07b2215c26f1e59050e02781472c5205fcb4a81a302850da602281dd06ce095c1a680dd06d110960769020842f4e1404a94a71d5605140a6937327d2085a099c1330a01105e0d08122882b0634aaf4413abb246fc2a086b70b75103639a87c10ec90ffe05280e300650fe63e095ea87ef1a24a1482b2825f04bc3b243f3845e47da1f6cb7916ea17dc5bd43e98de208743b243e7804205a21efccf721290f0619993ff28510efe142938c81e70efc0798faa877f09a41298fac805b09dc01643b98616062c6f443b5823a177a1b9d549043106160a3818482db060c1b9816c87670a7c82743a9803259aa1ccd10701a63fba1c7c0dd02ee04021c5d0d301a63e921bfc2ad02ae54aa1bdc19329990de62e1821286df4a8c9db91f286d31f8c24596a886ab105c7bf4353808a57321a7d10d01a63fea1a6c17701ba02740ee83670fc220aca42434b86ce573a1a4c26704c64b4a1a3d7972b790d1616e86888687434c87690dd050e43da19bc0e711790c7e97c921f25aa0a1c933431b930a4bea18bc2972e6d0bfe02283468427018c10942f185560b841728415052507f610e8540803b00740fe42ed803a1972175c01d29d50b2e00e8ff08267007409942c3803a49fa151c01d127d08ee00e9574846b0074b914229803a1a0a113c01d1399087600e8736843700746c24219803a127a019c01d0065085ea5289b284270a7c3178b988423095ca64420faa2e5eb444b85ef234d01e6024807883e714cc8f641f18e8a0dea0f6c04505fa07d20cec049165d055e38497de82a7095c726413f87f21f0caf5412f8d6e1502091c17f14b5047e1e689768207588c84a4079894618a40ee9399113e225c42c886f00f21f7207ed297250213848a340038206000c07e411d803a08841138032821f184c9ff410585e24eb464940f7803a504c689878a81eb324c9ff82f081e300fc07680ac81af01ac11440b79f6e4aa4118822f23e902be1a18156811302249a392a30d2e4d32044c08925421a3c95240898d261a749a44085a1b63d648ba407d86560cdc2184031941e062c18b402fa552445406690aa80570c9c11c4025ab624ed40f9401d805600bc53e807d003a00940178ae100620874042810500561e7c5748c3d0bfe042a018c5e10d72047a017c025003a178410e8085020a)))) (q (q (ReplayFast.packedGroup 6 0x33c14e86971ede5ad423d900d0b824f24272907f19ee011c23781531516350481f81a9009e1304151424f845a167c3088a87088904e6032866d049e0b048a390e7252e4a8494080fd008e11bc0368fc50276016c09c836f24e24b3209cd39f1e3622841268097277a3ed4043406d895a0284025806d08f6462409c42c185425a5cb1583a305824d1c97a9179265a3fec9a5921b0c4e128c34891db008e11c43fa824d0cde05ccb8242c186d20b021d1d55f0c124e4a1b4d69709ca16e41b4917b22e244b47c9917f0d1e166c9cf846f045e20ca1b4d697008e0da47f7932f242211cc2518f1b0ce60934963818d2e090da6023969709c211bc1b4813b074648749a7859f0e1e2ccc6538dd887471384347859b1bad0da6b4b8fa51ffa3c6c12682712e0a06347e942c1ad2e457490290f725d63f7c97d8045045e11d409d805b0d2a1c3c04387f30fe24bdc429955f232e06043cc42a1895a5a42127c06520c2428c811909509ca41fc67b846f049e3dbc09d82a1214a4e4c2c090a90d2a1c3c59b8ca71bbd0a86023846f0946166c78d9599049a227c479864b0542500c83842a187460e9c20a424f88f63b249bc87aa833b128c3394103902e3ebc160927680cb019408196232026428c846819d2dfa42840fa8bbd215107d6234806328ba22a446688ab1202170c25d86950ede19f4406419d80ca588c84690a3020611a433687e32149049e38787f280cb019409382a1095e4edc0ce910322d6483c8cb80cf008a4b0c7f282fd2aca46240b991bb03ea49420ced3b7049e3fcc0ce90c1221a441c9e390d3008e1a5c2e18152833b465c21a93b7095e033c0318369053a018c34b85c3033a5b045cc9211225a229424285d0849f12cc9db83ef221a434c12790dc87df465c21a93b7095e033c03183ef06d33fec90d918906d10fbe34b85c325d611a410992428543019480990a3204642548468063053a1a5c2e184692c662e64452848511322ce483f41538b3e08b43068444824f019415081271fe60fbc98c9103263645ac0678627008e054c7f243ef87de0af433680892182443c88680471f5e128c2cd873887df12b415e866d0112033c14e83ef268e45e49968ffb09465594b5791892a3e05cc0c6824d2396225c96897bd24c50fbe14e85c325922052093d2e325ea0fbc887910708d2049c86e43ef857a19b4044829d0b864bac234872f10290a8680990a3214a42542d9908c82a719dc487406580ca0fbc1509319251a4234881916b2d2e465c90792c302a64942150cff30c7e148c2a490e7228e4a8407e836f2d82011c1504549ac5e12049bc45238966404c8519023212a1f74b7e96c10b86011c85088a5115622a445684f3113224044628809125a1114242904f0766084c33f96470bee152429143ef80ca4b8c83f9281276e58bc7ef920522ba4bd43ba92ea80cb1fbc7f984e507de019498c928d261a4c6c8b596970c9a166c34780470b7236cc37c84810cef0934b5740658fde0fbc2728ff300ca4d1c9509179265a12b4b4b84e10b72476c6d9848100f62d648c487ea80cb1fbc1f78ff300ca45ec04292a3221e011cb4b96c1243a0a86452859f054101967d7824b049a03649de96af10163e9442e806487df3fcc80990a32046429484a908d19ee011cb0d96c0854322642224065902e49dc259868f0b86189c33b83ef0b36128c9cc94fb113e018c03288f315720a8240bc59b0946414238bc7172a3d1fce117859d010e1fcc30840bd8c4e1a4440680bd2959205610992648fdf4bdc97a90f725c64bac21ec4690fdd0e3e0f38032842341e410842d7aa2e428a0a9c59f02a503e640f838e801b0bf4021800301f210f400682d68e8349f43a092a68fa714cc3e94811a73240fa3d5d25d0b721f743d545bd8d621af42de8d4c8fc7404c85387e321191ff61b194d88ff75ef444b47efa3de490a3f6c84515711fae21a834f2436018c1b4415382a608423f4c26d2f51054e80881528fc747bc8274369a5a2498c8e5836922f11f8622994ec8fbf04ec83443218186005419047c98f923e623eecce321290dc61b881228fa7026c31388cb0aa90ae60c58149060e586415c81148fa3168c0a947cf9faa3dba3e4ce651f651f1615495fe8ce708bc13882fd0ce51f0e04f85332c3d1056270813b06050bfe93091c926824c5c90c9199082a01748bb82ff259d1f06932836723991ebe732917a8f5713946d9479f84b6097c8fe403f84ea00fa18cc3190dee186a3ced1af06d245723ccd1af25763b749214793807600e4896477784b609c491b46d38da61e543cd8d3686a70d4c452477582761fba3b9c13b0ee333f42798bd88ea303740bb82fd1a4d190ea2086428cfb02f433e47438e861d42351c3770e861a8a321c1ad018600840db853b22523f64ab686c50c851d8e21a83688ebf27048e3475584ee5d721b8c37115d51d463a2821882030374080474b913224b23a0c74d254509a6134825324651ce62e1892e833b0a740ce80630b8612145cc44cd899a117a39bd555099e044a339c5a30ce51cd66bd89af144919ee3b7867a872308b41c8419d88ca0672399c75b0ccd16ce14e872e88b7329ca9893ab2cd10fd61fa94168273116cb5c85b2820311a434e859d027208b4080883b107a228c47296670a0e1842381c0490e051cc634e81748e5f) (q (ReplayFast.packedGroup 6 0x23ac9d290bf2485174628290048b5306a41724527adfa149c2a485510b661a442d445b3a68e084497b45a98c4e04ac936827322ba24a40b980ed0e52108c8614551a43a04ac902454ba5c604ac98d4549a5f604ac9a74527adfa10bcbba846101de48148ae92f525ee38a40b990c301d9103e3ec840f0fb5149640288a5258914463658de2825b04b4ab7436980c653ec13842ff8976026c21a95ab00050ade0668fc8853b24347d4811482331a443b78118801b05ec25280df17a65574006427188c6037a01fc4a7007d084623780ee83f3013c764941d08fe5c1c04a84c700d615ec11c8ef50e3643ca0cac10b1ca904e61f5838325ad049e09c84690bf904664b086cb16a502f67ba8f6b1ed21bec7b840759eea4e647b4403b8076049a032c4632e8d000e23496c08003019403a80010006441c87396230cda139487b93c721ba0adc14d8d4705b23182001c00300a65b3c14193b7277a33fc0b9824d19de02f425d962302320a745e880cf1fbe3ff47e98f991f663fe4219862709461f0a08cd2811f8a451c951927d245a46741d3829f0ff5000e6778003017b4a5c0678fee800733bcb11811919de000c2568bd1017a465c0ca40bd800633bc5e880bd2c461394256866d04220654b7d82b703f20a7413884e1148235020fcd28d25023f1423381f8832b1d640ca4271819e3f7a108cbd1017a118423c81f9019e3f947d98063141241e46cb41f9a51a3f0493e922d042228220cac0bd0a46033c94692810df64a8a08cd147019e3e4a05ed29f019e3fe2001d1f3019e33bc7d2400180ca01d4b1182bd0a162f446778001220643048838f83221611ac2798cfd007204ec06a88a5115222b44078899118a025ca0a85a921ee4f1c222852503f2149a000ccef17a25a5c285962300063fbc8b8930d24224cac3c9843525d6290405e932f232e557c963818124ae00048e040bdad2e4844975809b0c4e128c2d19399113e225c479880311462cb47a196672c6647042a581812c8e5c141269562800733bc5e896970a16588c05e863f2b22465caaf803502e6060408c805b03de000c8bb914f227a447c0ee82570329000e09d82710866138423882ff000633f42884003914a22b440d8899012e000c8ef844484e34bcc95d92431cca46ba0f7d205225a13841b440bd99de2f44b4b850b2c46148c02d8793017a45ec98d921d26824bdc09d846b1c0e021445288ad10a6226404b8445010e07bca649264817b2f44b4b850b2c46121405e916b22ee1bec8ae40bdac46142cb4b8bd1090a189c25d809b027602f421984e1094611c49e785a3171a227c44b8859114609c4703853323760604b82824d29924942138c2712e0a0934a64926084e305cc0c08271239102f697192f319fa229445588a910a6240446680bd25f623d412694c924851216902920f225a121490c45239ff23e947f28fdf0df63ff2288d2c32376399492843698f2644b490c91fd231a04ec1b441199f263fe47d287c91fa501d60329013212a01d408c88951ede11e425d866d017e5dd4b7d87592fb258842b990a9214a128483f90a10d2210cc238876f0fa6372c81890d129990eceb7d90a4823311e484a866d2eea5becb1090a9214a428483f8cf709ca1a443b78de31b6a13b4238900d1edd01d680980650a2201d484690951da25bf47b790a119fa22a44668bbd21520e54406852d0a66064ca66903080eb01d4830914b2b2e11fc8a54075a11a42547688f6f08d6429431384350136396472d907f055e00f41d9859700aa148c8508cfd0e0222942968533113240c4acc80a502fe038c6c9833709b6039c08c8113064e01d416582e48a4741c4313857d1aae2b3c818904f053e097c1b3824710aa2164453880725890ece852907f08d640fc37d93992142225c2be8d571006228c1d94511a11a42548098065204614447b7846b0072033c8308523214a12acb7e84dd214240fc67e88a5115a214c44c80970b52152483f8cf7088915260f786a68a474254846902308d641fc1d388971006228c67e90a10afa355c1d9c3b325891446846909500ca19b426f847f2152180483f8cf709ca428423184f30ede36c42768db8804b1a4c012450b88f24df2138c04709c203749ea844483f315d441240ff84e20bf407f81f8890b1c2c1d3441586ea3db483e846721150dd61ba846b08e241ea1bacf6b08c63da20cac19506e90fbe2998394874f128cb06436f827613841b4c0dd02ee4264aad891480db4224036905a85af3dcc238908285830b0423784731ed90b0683e84751ed104e6819907a80db1024835406580ca01b433688952c463dbc80990a3212a033c02d84bb20c204e416b90a509564e4cb7e827b0b0242842a382c121510b5eb11907f007a428c84a84750b360abc9cf8f1b113e0934479864b0e9252fc838874d11ea42a209cd62320fe428c84a8475207e00ec117859f06d242949c996fd0ae6160485090a90ede1a54387861111ca238c47488991172025c09c82d686d340fc851907f007611d4347850b0df10b0630382a38d2a52c209cc445010e120c284855080db01943368139054601b427282c1019e43dc8869107278e08c4886869719410b062728fdf1f263fec7f7804709c211bc16093b7277a14447fe42c19ff61a5c15e8fb519410a8e03281390cda404c8519023212a) (ReplayFast.packedGroup 6 0x1bf2308c46308de4c922afc70f1b050e3657e8b01071a2bfa17fc4f305fd14ee2ce852984b636da22cd07121464294854876708b61a6c387874d1c2d10fe827820f8c52166c024825b03ba083c3fa443d88c611bc379908c880f11e42e684c308b2124c343855f017d00ee23a869b00750bc63be857b283215b4263849109262d7ca76847b0d0e04c421f406980d20bc20a5c4e11f2501a623f92df012a3b5403580690296124c77742f188fe187c1788f5685ff113c45488c50a510a8e5208fde844709fc399421fa35e088c88f4213a40a138489641f98a7a14fcb4f95de83eb033407e402fa5ca4b3c8af9207248a1d8c8d84003817200040658003042600ba001c2130172000405381f5000607e410f82bb01960a8a15dc4ab12750a8e255827b0cda2ef47fd86070a8e0a8c800421f83f202e4000821301963fe2109c0b90002084c25280a703ea000c3368ec92e12087c13a82bb02860334950928d245a4674317853305fd0aee33680030172000405381f50426129413a97091d92033421e42758172061210fc0b9000207e475b80030172000405381f50cda061613d940305ce0b842148419030a4f7403582ba8427184405c81f90006000405381f5043e49ac3368ec90956013c13d91430a7623d484782e70b2e0b842a38429083206149ee935f1df23c2470a8f12830b09ec02782132a85000e05c864304ea02e400181850002033405c8a4b042214147fe4185830a000c05c800106d303349514185817207d413a866d1d9214ec92f80008007000c32980b90002032c017c0b906d20002001c0b903ea013c33684070172000432981f5009e09d42518627086607e474780cd005e1614001866f0b36140c1db8cbf112e061445197a51c0e466a337c0b90002033495040038172000406684a30cde000c948466f8946381c37e88a50cde45222c2c46f08c64a42017c0cd017200bc2c2928f114a19be44c970e8ca709d405c812b0001193e0c6827d2e09192e05c80008c931cec3b086f10dde1d7a13ac611017209d4321c0a70001190623f8094880f137c23f887d080d14ee764804f09be11fc203d707283a518c0358ef5047109d613a80b924d6000213ad2f7017207d42cb92bb01720004253821f04ea101c05c81f51d92490c14f80b90002152c39792f4843f07e49794213843e0aea0d2d6230afa069429d818101ce0c420fcc0b90002033405c8001019602e4000857d0c8207e410983690bc25a9406f464183f2184605c81fb000107e605c8bd103f1183eba2864082af055c36a407984b601e21b7c03d06dd054e0248152849f012412741b5836a190a306c4350e0110ee21d94d2807300e4ae5445b809e116a0adc17902b50a76653829c8bef119440b45d18936194a2c7c4b30c91155e255875c877f12ac1df4315864e0c522aac4ab25b9154625595ec8a4f12ac9bb451b8956559a161c4ab058501e604e807886f3163cb1643378c4e40a216bc17f066d084e0fd911902565bf410885d083f3000406681f5042619b40fc400388de1a3c28180030fd1084e00081f50cda0b5c1bc88950a3648b4b53928d1fe6084cb7e808886f33b24252851b0879000e0018379114a1d2c89b451badfa497a21ed14725424a347f9871685af3b2494082d72dfa16ca16bc63f25ea10f42a542c185820b5a096c491034a5894096856c86f708743b0437988d20de20b6c53f02d909ce2e1860e83eb149c0fa851b0aa2000494f91192502129426f92a706f64a34b7d92a30d2209ca1bdc4df254e1dbc2ba847f0976381c37e84f31152451c46685550aae5f641bd919c8aa3149c2a880008b0b4aa4001928e8aa34a0495091f30b3e11bc1db889f10b254fc916451b8a4e146c0fa860122320002139c04323e64a8c31382730b465af4327846311de4a3444d889501fa56c228dc51b0a4f0334000451b83ea149c000851b2dfa032c7e38fc91f7e11bc13985028a4f00048f99281254212942cf846f2a2e225c4518003251a11ec44a84c101fa139425585b91b65146e0658f9e8a2313cc34c8df486d303347e241f583ea0002175c4c7012a5c240e7931b05ca06a4b4841f586d207d42f082eb0256141413880df08c21444b7d8a41241e3b44803809522d64b0c09b800c8a23131c98d87cf2d2202540d481cf05c90bae97992050a225bec97184f303f65bec9028ed108fe401c04a915d0e52161426392bb05d604a417e8bae8a234bdc157827303f6101e768847f012a47fc8ae84c72fb20bac0e2851a86d307d4b7e86012c42118407781fb81963f7a0fac5110aa2149c0fa85f7094a0da40fd8505263222547fd41fb8bee12941b484ab0cda167c23780cb076e227c463860d177a192c34a870f0ede15d43dd87bd0e92101c17281eb2012514c0fd460da62e22547fc45f7977a18420facbbd24425f2490d9219112a07d490745518a225bf4293c5510b660abc095926d04e64bd455788eb0196228c7ef8003112a152a288c52709ca17dc2558bbd0c1a184425283690a22141498c96911ff51446255864b0b3e11bc0658695076e227c42c953f0a225a447d945118cda4c5c326876f15321442325d31f01965a44800461189764bd497992fb0d2a1dbc35592428c1b1824b4897c88c1344b490c9205241e17f625286fc8bef15442d982af025649b413992f5155e))) (q (ReplayFast.packedGroup 6 0x36401f82bd02c60514096c07900ea07ea01fc03f01b301e403a926a807f01d497b80d900f201d401f8e8325c500fe0fd92e325e64bd491888a9118a00fc09692fb0aea11a426d962903e646ba096d44f085e16a201fd2e325e648c445288530ff2457401f92bb0846490c2cb82e52f6e182206cc07900ea036409480cb25ee1184bba8fdf25ea3b2497d96db0b722b8c3878b3e81b301e403a812901b1049e2c0872f09261d6206cc0d903f5039e6f0866b1bbd036644a847b201a26bc27797750986131cbec96db092606a42b9868b126e4ea40b880d9024e039c97b4127a5fa45842ff91b281b3036498040e78d3623da06cd1670bfe46da03cd07f00eb01d40658075019e039c03c857d01b201d42388d570926128401e85c7211a110c25a88971132228c292954108a1039e852906100f215f406c807500f6165c2638d57025a120424980e70ece160c82790712062097c1b390a90e9a36046ba8ced0f661ee46c18d630c2e0d12073cd57085e15ea03cc0d900ea429403c903f211a1bec850407982c601e483094a70b2e128c01e84710136396c84690a1209e33f437e8629114a408c306889900aa14b429995992062136c0bf82d701ce038ca66821b21de0a9c249815680f301e482e905f20ca368456240d9a14a04a425180d900ea00f4238925d0886227c421903f214608bc0cb904e81b342940948075019e01d40af90611aae124c33b90a3024e4e7c44f88f301b1057e8308079a14601e4093d04f04be165c8384079a73e227c479807901b3413c72290a880f34e7c44b88030b3600f4238805b0b02513c2488079214212e4217841b273e225c401859b094600f4238805b0866413c31482e92ef640c43a487d70fb61de403082e507520a5cbe68fd880f3428421784b900f21f6c3a4977b0c52413a03cc6e9193a0b949f281d680eb0364093807500f20ada05ec6b729c501e606c80750256049c066911880eb036409384331eea3d840af8f6b06ea594405e84b500ea15f444b88a3089e13bcb128f5f00f23d8a0afc12901b2049c7ba8f611ee616e40af86dd1ec9057e06c87cf024f049c0af81f5041e03340b181452545083e05c925f06d107d60af8127112a57ec23d84e51eb216e40fa846f268d07d605c80ef10be36ca0afc12702be083c23181f4841f049c0af820f1daa124c0d486890b82033409582c10b4647ca160c12b076e225c45196332519083e0958303025603340fa91f32542033409584a5041e48b20fac12b1505057e09388952bf611ec2dc91db02be11bc160415f89ca07d46d94127a14a057c09383a10c0219ca203c3b91aad0e860af8cf3024e0e8423f8ed503520af422b828f1a060b3466843a182be0e821dcc1a90d11049e0af83b90c02049c1dc815f1022225c4518d57092606a434485c126450ee60af81630772051409383a0877340dc82e86fb20c50e8640888971146128c81f908d087e0bea0afc8952bf611ec21e87aa81b303640af83a1056f02e41dc82b71fd50ee605c8463019a03bc7e442b7856e084409490048743057c06c80cd02563f120afc15f01b10bee99f8e072631057e0af8ec90742033405c80ef2545057e0af846308de04ac17d8a82860703342c242fbabf60b0606682c085e313848bc42c182564a820afc2c1042e050c0958043094a033493e922d02be4672160c12b094a07d4b4988971142228c4008ec9019a0b042be928d096a018c22784ef2c4a0434078914685830334095928d1c0e4a7a0fac12b03e9036606c90a4846f137c178410f9c0e563c94140d981b210f41ba81290581036606c810f046e19f47b24237912a051c83086410ce5085e0a383b900424f82087c0d9021e1f3a094c479080e1d64bba84931d45043e15e81631da24f740a394a70f3200849af86ab0b52513a06cc0d91ede139467b810f08fe57ec6da8601191e025409482d920be36c2087c04f0946043c830867308f6403438084ef026e172cac3410fa032406c337902481b30af406c880f10961f3c15e8163021e051623f8216821f165c15e81630f32043c09b93e126be16a4a278458821f165c3c981730f323b2467b84e50946408ca53804f057a058c0f4814506064f8459b8b0705f64d7c03582370bde1ff4ab4810f16691e4e3cc8597057a058c3c9813727c24d7c0ec858108b11e6638486b10d7a1c145798e628f271e4c02390228f273b242cb8cf709ca566444b88a3057a07a40a28b37160e08dc2f79322828b0af40b1814d028a4fa4a6084588eab084428245cd83161d521cdc26703ba065c80895a280ef1734b72875900ee0e6a0fcc0a503f20bb2234c46916351df637b95a917360ca436484fd2c99127624e95be8eeb261c4c5850713351d8e14585508ebf12ac31988d507a219823aec6330e7210e414285508ddf1bbc2c385ba8e9718549bc473b870e4b5a0fec1fd04311ce63e683c12bd51cce26c82dd2b7d1cbe23c8ea28e2f12ac3198bc908721982385c4d90565093e237824e8e070334952470188f653ba37cd34d04da429a379c4e125f11b5625187028d570134ba194a506121a9c1b1457b89221df42bd94ed0ada517c09894ca8d4f329c7d481168cef15ec33b84c68cfb03347b746778efa15eca0c868709221f82339d07f024e428c469904e8cdf11bc4694653a2d6381c8bb461f8946) (q (ReplayFast.packedGroup 6 0x50615e81630c6658f40a0814927d20b92096c2bd02c61604319963d2b7e2d7c34382ab15d6174c0878cad0dea076c36785550b2e4482087c3470d1a0452080c5810c6658f444a8135007d00d600584ab1aae00d2055d379095618cc30b8619167650a436d8660807700ec953409babd6122c19a8325029e074201dcba3019e3dda01ac00b095600ec01a80759daa01da029ca4101364b8a01ac03b00a6002c2558633006a19846038053001618cc01d872f095600d433088d504fe448427d84c308c25c242f084e52b7e0b7402d90a120fe33dc84690a909e6043c6c687b51ba1016e05c80cb01be3f7a01ac00b272615cc25584c308c218cc39786150c322cec344942901ee57ac3c580a50aa2088c0c88c45006a0b7494c403b80a600ec005896d025a02ac0808fb500b601d438786a1198502ae09680530076002c25586332d2210e446a828b001618cc01d805309565a4421c88d50cc20f1c1e8812d12da139405c8e1d029602ac066903f20fe33dc851859f045a327a055d0612502451c94680ab0df9052e1ce8727254104b6005805312da00ec2558633098600fcb7680570202529c09695eb0d0e1bbc2c6845511aa09fc0a5839d0322029410c81670065052e1c4870f0296032c32e414b89ca40fc67b8f6f045e328a096c03f2dda12ac31985510cc25764399878b07d601d201fc6330e2e10e446a827f007d014e5de800a8077002c2558633177a00ec02994f900ed026e23582a280a702e40058bbd0076014c4b6809b00ee18ccb1e84ab057a09ec293816305c650440fc95eb043a064462289a5132e266c3cd807482033e8c851409b80162ef401d859700ef016c067867c80eb5584854405ba2324182029c1e90c6612ac2a886610aaa0a142d885b50b5a081c10281ff2756016c9bc80530901016e05281910b0631144d0899712fa266c4bc849f0f4e4892029c219002614fc3a2873f0322311415983eb0e7500ee00584ab0c665c24b48803b0e722354142803f8c8a43ac5cf95ea8077002c9c9857326f21184319963d026a12acb48970908b6154433082850f9a0f0407b801f014a5dfc0c88c45006a10c494c4013ac7a086439a83f708aa00cc113862a801700fc5e880130076002c01f92a30336033c7fe4013807600fc256944f2c46002c04d937d08c213142729265269e4bdc8bd921d268215cc0ee84331eb2011c02991cd01ba07cc98d850b05424d1c7fe822f00b604ec0094053895a13140508cff0302061c0ce80190ece1a8c07b850f038e05a201dc03f095a513cb11800b01425a5c029828319fe07c427292d3017249949a792a30f824bdc14c84091eb234f41fa8d60806b4d148e881f3263d002e005803f095a513c01d803500ea33bc2618479029501d63b3962309ca0af42dc807700ea3ed4571831b197501de25696232aca46240b982a100ee48148ae92bb25ea4b8c08091ae80ef588c25191db00ee04b47f99399112e228c5e882fb057e194a096d2d7229e4b4434f870f1766093a03bc4e52442084c8fe874d1bb500d601d82bd001600fcb1180b9031a0f74ab28035025a01dc0a5cbd1019e148a096c4e5057a16e47da807515c648141cd924280eb0af47da91db193e033c0a5403b807e002c03a80a1095a00ec0f8944f2c464df46ab8461098a15cc0968cef08f2148c242815f02ae0a1c930913d06de46520abd1af25e607cc971412d832e1d9cb1185b902ae0a8409641978f3e1ddc8f141578ece057c0ab9261232a07cc92841578b72055c3a6819715c635e48d7419789ca476c14382131bb5057e0cb91fc825b04b40af9261227a490c8ca836f1f65057e0ab874d02be016c0f7926d050e2b2c3ce415f9f4a0a1c7ef4075895a513cb1180b9031a0f74ab280b5006a093413e92a700ea01dc5e8914725024a3430f929e80eb3f14940922d254211c434d8629095247c47df928500b601d409d91448077002c01f84ad289e588c0508cff0302462400c80b5034a093401d828d0ece4df423084c502be11e42918485032e067435180f7043605a42e881c70c2e0fac0ab9268833b12b48c48181066a0c9420c81a3277607420cbd2cf25761bec961415f8ece16e409694a70d4603dc10d81690936071c345829702be44f492191e324c606747d9415f89ca055c3a6850f07d6084c030926d2b8230846ae4157a5f60a1c910412da5ae48dc95d8fd325a218a434d94ba807712b48c481a519fe0054a279623030e4a9c8f991471f8a4a0494f86fb00b604ec946803b2dca4a82005c03f041e033c01f8bd1007e083c09680a1095a0a0c0298cff03e2513c3b396cf02e64ef4126962302be002c0cb8cef1f663f7c0ab8ff8832f07d40cb845b1f6619bc7ef412d80a633fc7cc8cef0259083eb11805309ca0284256828319fe07c4a2787672d2e49f43a080fd1ae207ee6de919c83e35da40f8821883eb4bd499f815724c5065e0cb87310cde011c89e4197a4864bec1b3855e8017057c18d874d09464d14005926882bf4aec967923702af128c005412da35e465433791ca81b30a64bde40798d6e2ff203ac59d045e096c290403f825a01e403a926b007e180403c80b90b6600fc2be84c708f618046ab8493080e17040d48461046e01e403a854b2c6622ac3f292f50a921a6c387860b15c60b942cb82e108b6519418d8e16807f) (ReplayFast.packedGroup 6 0x2ae065907c802702ac00980cb0026046c03b8003019e128c01e80032d2e4df48ed84610886227c421932d242214a492b411b8026000c08d80cf819e4a5a08dc07b000604a484a8a412d2e193c9089257050e4b1a009c00b00260362087c12b22e9004e087801300b6000c05c811b1a0a04ac989411b857a046c09581452671043e055801300ee043c6778003252e3fcc99688d324ad04be1dc944e821f000c84a969719de2d649be8461258e45c40018cd3265e011c2518443113e210c90887d124ad04062e780d681ff164c79591da8027004c06cc00325d5004e009805b025602ae001932e80ef000c84a40759f664e9c7fd405b80063a5a009c00b00060a8484a400b9fde000e03a80cb002601d4005800300b5004e001800b00260e8c85340758016000c7ff8075112a004cb7e8ed100ee01d4b11800b00064c7490f934325f2429c9a48ff31c0e129438a4077801601d40018fff01b201dc05540d98026002c13a40abac46043a03ac00b000601d406c8fff22fa487c95280ab0006002c952801324aa257c8e7926703da4b5206cc0750026002c00193b7254a02ae06690a680eb004c00580032dfa4be47ff934322fa58bcb7690a70bfa4c7202dc0cf2549004e005800325f2002c001934d00b6004c03a800b00064a940678ffe80eb002c00182a100ea118c98e407580964db4126963102e6588c67f83dd0016000c8be84a32a3e225c0058003254a4b5493380d9239d016e0058003269a004cb11805b0026002c0018fff00ea002c001917c80eb00f432796970016000c27083a70276227c44e88430ed6487c2d180ff25a9016e009800b0006016c1508cef0c21016e0098b590016000cb4b831e8027043c02d80030016004a02dc05b0006002c97c405b821e002c00180b900b602ac03a899480b7000c005810f017201d44ca847b0892016a03ac101021d004e03a8012821f002c00190a6820304ac03b409b8de645f203ac00b000602e403a809a815704ac1088271264d026e0058003019a032c7e540778016000c381407582561d54805405b8256084417593528027032c7f0400b801612ac31980b90026028410c9393006a198402d805e806b465cb158bd12c4602842558633043a4484a08848f03fa235467f818124aa0a0400c803502d2026c200815680bf12ac31980a104322f44b1585d1232e4e4c9bc93b72c4658f42a88661050255142c386150b76576421c84130d6e1ae4385848f0c4633fc0c0801902d210040e2819f06c60cfa009c01300164e4c25586330afa1604055888080b712ac319857d0b02220430985d08027002c2558d570016004c9c94035827e0aca009c00b002612ac76a8077001600d49bc84610ae6004c00f96e5014a12ac76a85e100b6423481881f3214100d60058035272500ee0bf818b025d00d600580350076160425586330432052c00985d10b9e4de430a88d500ea12ac10e86332c7a0af413f94a702c644844498aeb03fa05fc08a403b80164e4c009800b095618cc33082190b021d2c2e84013801612ac6ab800b272600d400584ab0c661604087817f0316004c330912103fa00ec00f935900ed00ee009800b0c6612ac01a810f02fe19842c0818b224207f402f88d5049a4de423081730172040429385830076032c7ef80df086e3e9201dc03b20d6413484184f9205d00ee851859f207d004e08781cd039600d40c5817f0016160409180132bb250443b14013801600d4087817f0316072c0e681230b0212ac31980130e725a4403b4013801600d4087817f031612ac2c185ad0b6a072c0e6812326f2160431980b90aa208140ff80131716086400f8a7b26b24a9c96b8a331746033c186401386c60154b1e80b92b6a3aec08b8481004e038439a8013067e1e141f5803a82474de42c081010902575caec81db0826504428d8551004e007c00b877d022d043e0058581006a12ac3198123182e073c096810f11aa19845b183c70c420452087c633182e58f40a095d903b613645af86870b0e043a096c4ab0c6604b446a866105ba04fcadf412da6f2040424081cf0b02050409695d909b1052e37884ce8247002c2558633017200d40918661023e16040a581d10802122c0abd4472b7d052e0058035028e047c03b4141895601542da8bc1061608142a89411195a54e410e4123823e1604319963d26f20504240812303a210040a595d903b618745af86870ba6043a0a5c63308021604b1e80550b6a46ac5e08205040215440fc95eb093a06ea091d3790282120408f85810c6607140a595d903b6055c49b878b024650a420985d30a3616ec013801713e1055e31995bf16be1a1c2e986ef0b76154437b838507ae0a2a0a5c1c526f20504240811f0b0218ccb1e84ab00aa07942da91ab05a6055c49b814b081a154410281ff0dae35ec5758785002629ec95384e90e4d055e02a91ab038a0794319963d0b6a0b4c9bc8581095656fc5af868708a60e140a581570cbe504410e815f195a1dd20afc4e909d627fc38782d114fd055e2a883eb040a4b5c274838682970a1429a41418b0212ac3198895028e10e43ae87cd07821ce40e881430c3a03dc53d84e9195a172208fc581095618cc0a081d102962354330852704fe047c5b683e90229047e449811f28aa08720a5c4ab098604042408581025a187424585552bb1))))) (q (q (q (ReplayFast.packedGroup 6 0x118409595c11ede5a5c1c5404580e638cc498831508f259c409884fd1da6239c35b86c50e3a0b9c3ea8a5104ee1da2012c0031f063ecc31795f7052e528433f868f0b823fec23c845c8003000c00080251ffa01147c180531fca01ccb4196151ff23e6425b809d0a6603647fd8fdf0866128c2cd88ec81b3000c25b80011f0657dc14b80251ffa1a4c313847908ba170433c88fd119a172cb644053800600040128ffd008a189c7c184350966014c00480592762574cb0a82971ff23e642998fdf094634a47d94053800612cc22480011fde00947fe86931f063f7c1518053114a23e4504967b1ff213bc0d69719062e4eba029c003000200947fe84a3008a3e0c3fc885311322ce47c996231ede026402196e9027a14b4a928f9902aa57f47d94025800212ac5de90010d3200947f284b31f6618bc14d8d571ff219eca568fa511f223ec9db8853114e3dbc12988db00123fbc0298a0880cb355c7fc4025800600047c18bbd200201ccb4196151ff23e6429980030ede00047c180730d323ecc3178d8b0aea3fba000c001004a19b4a36806501b203a498d81a901c103a606c802500020194255866d177a554cb098e8d01c242348dd92e3263e4c5c252853308661ab492840e1ac2651b405196b5007e48f4b8040d98cda000405180d90956554c5de86cb27f61124ac4946d004a01948c19393038e038499f932d0a224d2a070c6970b86368c16a8cbc81b300040128065268e4bdcaa996131d1a4cbc9a091cd214a415429984a5114a379c9324065a7f611fcb848f3b25ee5c6c8bd9553034e11f499784e521b64d04280963f263500060018025221e0194001910d0d2e441c87b846f0002440cb5a88951d9217049e3815321a5000600190f700020364b3f800921ba094c41a858e81b3000c45589010b1e4372032c003220e12ac336847f2df6137c26090f72206444c88584630d3213cc3b78dcb09da36ea012c00301b211fc07090e3202643dc001910704da39d4738847f004a434c02792df10fa190476894c50042440c09b90c1278e118c796906921da531c86440258006441c0128065278e225488140e388fe06a426140e1814e012cabd800081b303640538e8d0001036600180d920264434136910721ee11bc28140d98cda1a4c9fd946d055e554c0d484c32d225624230918301b2584caa986270866038c07090a3239609b418e92e081c3040c070908c81c7428499f80e184da140a06cd2f525d64b8c39592f28197102405dcbbd20010116126826d04ce3dbc9de8fa480270bf402280f92b61002e48c90588007000c009800b0c9502e61bd821d0d5d01de29c873d0431018e313810480b7044c08a80e12f3500b62fb92768017032c00580030027004c998400b81b2002c00191711da2016c0058003005a5bb444a810e805b03a414f80430016000c016806322d24c4403b81432419018e016815101d2016c005800300c6038c8b9406380c618bc14f84a5008612ec05c8d0508ca170cb3f80bb1732229445588ad0d2a22646f389011012110cb49867f2c8e1b842ca84cb0dfe0fc2016c02d0016000c0af80e32239057e074829f094a010c0018233258e016c095900702bd00b6074829f094a010c336805b0016000c8dc9169262208cc03b92c7241a062c13a802c82bf000c05c83d881d3016c09580e9000602e40af889507b22254074866d00b6000c05c8185249e496413c91e082bf03a4336805b0016000c05c9173021e5bb40c2916904f244aa074c00b00063b4489d40e380c619b402d800301723b4409580e904ea038c8c58753238503a60778d051f71038e92981a32c5205fc071814700b6013439b8cad1ce6401c1bb402785f2009c074952d06e5032e00180cb1fdd01de25d953f202201da082c691295901de12c84a50efe410c48885f52d89002e065800a801b189c3478af880170364005805b0256000c0af932f012a04dcbba8077000602e413a84c72e12073c65382e705ca09fc08292c7001a486a0afc077000602e423080ef23f209d40af9007258d057e0bd826f2421055e5f7968e828b1c942ea412d88e21f7a093c1a1054a19440bf842306e2074206fc5330db233f2066c5330c1902aeb8c95d3055200840da403f80e65a0cafb8931237e0d4496c4013800601dc01f8013112a588c0558fdc80ef01dc2be939302ad01de01f80030026225403b80cd025a01dc009803f0006055c09380b92726047c1778173031607340e580df258e048c1378527242104b603b8013007e000c0ab8127112a05fc08f80cd819a051208fd393025a047a093c127097d055e009800302ae588c84d803f112a032c7fa414581963f0a01fc00325d601dc06580cd000602e40ab814526f2118401f8bdd1f8500fe03b80cd02ae05142558d57289e000c76a803f252d055e03b80cd000604ac94b414580ee000c0a2929a80ef004cb118076828b000c9898f2725de029c00980b91a0a03bc99c80692cb9050625586330eba2354330875f2ec504fe98c84731fc9033e256922280bf435c852401380265bf406780cb00bd00d625586330069046e3778550819f004c2558d570006017c7f780130956000cb488ed5289e00fc74b405f802612ac31980030172425401ac0a1006a58ac10c805f26f2174430b896c807f18cc01f87170e72149a009c01301b1) (ReplayFast.packedGroup 6 0x5e44b4697192ba6005401080a305960d8405581d283ab32046398381191506be7db83f28157574c01080a3002a06dcb4180ab036a554c27f86c9076a2ef4bba8481017a186a055c1ad0afe5e440e99683267606dc66f968d14e20754a3e81af15d60a04b15859701560642140d719035a4cec0da82b483a715fc0d688510ad506d60da84911aad06d6ae9806f00e201cc02c801500425714aa981ad01460b0ca348571050215f4b109719056215acae184610f061a141149483036a0df4250828519be2e240e9836106ba04dc4958299090217b43ee861b0882164c44f88a111e6025c830829b010e0a7e16a82d91b1d0a6e7ba8f631eee1a7c9c0429988c224ac1d6966f27a60c440c8848100f20d741ac817307aa186c12685930405074e0e981d72f1e1084a4442858afa520cae295531fbe41fc0689280850315f423b427d8dce1d8213cc0a30dd909d624d961503420084063817107f63f62133c5bf2935097e210818b15d609642c081d884b310840c58aeb060e195408a8045195a4ec487e894484470ce4037853682df00d40b74199852e06620add6cb02b506e63c481b90445093e2ab875d11a90926b2282c2848f00d406881a4848b41cc7b392d320ee41b4125906a82c30374023909910321dac413889d02c2120c220421b880603da103c4af0142081c31b821d043634b211bcc8d17221c7c665421b806a081c10d93b72bb24de430c94830c6e12bc05082190e7e08745de92d707d607340e38a64843718dc36386c50d7612bc144875b0cd24edc1bc95d88193223c1be83fd0191081e5e88035040e465c319822d2332086a116d5e90f1e088e20180c6843700d42729483044607040e68bbd01864b5c00a936d0cb6086a111c03509ca520c25780b1016a005432d80c3177a071c96b821b8a1e084e8a78bb3258d081e9db82070d6e1b248cb8213043616ec696962b2241086e01a80c5095e130c050821908da5becb1591210ba258e43304213895e00d40508219040e11b48cb821b0986520c2698213041e120411180152c6258ac89092d70f0e0734330861907d5088e35b8e33018614dc3c78327177a071c89092d712ce0faa107c073041d086ea4184af050258b43338d532821084e7468034842300047ff420faf3a117a103c4af014208641038bd10a81081ea5c8034840b190c0a940358c86054c5e8803481bf0d9c06f42018142028c0d2418583765a5c0c2415d84ae5082007c00f09120572001c00321b107fe001835483eb000c66e41f380064f1a0f7c0031f0907b6001910e83cb000c86440d5800603520edc00321cd06ee0018f7c834b000c80941a3800643020cfc00321d9067600190dc832f000c881418780063e0a0c2c0031ef105be0018f5a82cf000c883415f800644320aac0032225054e001911082a3000c87f41438006442a09ec0031ef5044e00190d2821f000c88b4105800643da081c0031ce903e60018e7081d312dc34c867a81c31adc1d4830f01d5036606c8b131a32147468440d981b22c442898d0e81b314242838b168177012438840658d3a0e42029c3fb018d01160108015022100b600190f8800b000c87a400180020014022802d254612ac261847b0006439c01692a32e1219b4b53946d23064a3494b93fb177a554c9538ce5253e1b8c416402d8006439c940946d052e014c23f847b254200b494640538006439c940957b2e36012c027914701fa41848f984472c262e5a022c003000a034c1cc90f7008a11bc231910d22065bec150910f0256404a022c003000a034c1cc90f70cda004480991f901de1294b7691030b8601141c5951d0b3e227c44b87e511464154885854d22261a54414404581a60612008c00301a65a5cb178b590686443a002c0011f8a00149c98ffd00223dbc0958fde804b40042ba80648023520c002c0111ffa189c00280011f8a3f7c01286910b024002012ca4102563dbcb1196971f663e4c7d280471c9d00460018f8300023f140088f6f2abe564400a8fd0802315f40018ff901323e0c0008fc526f2118425580051fca12cc21a83990dc6004426e8fa51fbe01042528025004201645048fb3114a18bc12c87f910a621cc73580ad0a5a14cc1b2817302de3e62012c0031f0600047e28fdf094a17840028fe509e64de4230863f096610d418a8e3b1c7e38e471e93b101860a5c7d9819320ea18bc12c89430a5e14cc29894e50b4a16647cc885510ae221c4599499114e2334482884d0682113440686a916de32aa008c003000a3f940008fc5073213cc7c183150cda0d3c2ee85c31bde1a5405d4005800600047e28f83062a028c3368073126200147fe939309565bec0128f6f0022454c7fc402580063e0c9c9969d2abd00460018f8300023f147d980731c660c5471d8e3f0022097412c8fd30716107ca85401180063e0c0008fc5000a3ff49bc8fdf0086129425b84332df60d3c2308fb30c5e57dc14b80730efe0e2c13d96151f325e9418e87c30fee225c7c98fd3049202b2002c0031f0600047e28fb30c5e027cafb829700e601147fc84b7004a23e448087f910a65cd41c596971ede129c1308245048e001400896eb10e20554b0a8f98808b000cb418f82804b000c31f8f8300023f147d9862f2bee0a5c71d8e3f0a8612dc03190011fbe00943b68045069e1a3c33c85c108ba)) (q (ReplayFast.packedGroup 6 0x1c0128143006a004415081ed03b6065cb9e86e4800f11bc023813b0202044c2cf822f088a227c44e88a110861dac04b80870012001c0fb8039049a05cc05497050349040623780470202069401a9697021f07b40ed898f033904062f0810301f204b40f28ba1021e09ec2a881f911a903de0c382050309038e01a81830349036e2ba877281af16743f6853a80d70fac53d80f6800b01ac9ac8004814b076c5ab819c800b0014052815f08fe4e1407180d6814b036c002846f2d262274462802d81565ad403d8187032e050c2348155002f513c249812e800b00140359358800b005c0dd8101044a01ac1938339012a118423d80ab0a0202349f0804b034a057c0528b310b02036c0029693113a23140cb814308d20552002c02d000a0544279870f1ba5036e0f98104814b514c39285810d6a1ba42eb94c1289e4e4c24981f50d161f1c22b828f059203f46854017814a131c055813703760404112833908f6140400b815f02e655940d284610156036c08e842703fe050c2ba8154823b068c0bd819e81b711ec0558143032e041427982e503e6350c64d82c503b5005e00b808b023a036c2308137024a05f4b1581a4824b0c9c0809453002e022c08e80db01560ce423d850108c204dc0dd822500d60cec0be81a5006a12b41b583dd19fe07243b3812501d61adc36284d7280a183c172819a82fb041402181f32d2622743b580fb0345029609b81010ae616040e281cb2aca0694052815f02fa11840ffc10503e65a4c44e88c50a561c3c0aa417da3fe5f640b540a5839655942c08101194e005c0dd80a502be180c11e81f32cfa05f2052c581194e073c055822506660ce423d808b097a055408e80f701d60fac36480792b7e175a00bc101014a080400b94390b02073c0e58ca702aa4a6407681a2802f005c1998327065e0ceca6c41bb80d64d6427241018442089408081b780f6061e0008152830b069403d8183804a059c0c2819708d6060c06881db17be04120c2c183004a03440ed81670156050c25581532df64de40af8105177a118425281550ede1a5438781850226167c117875729f9061613d86070a8e4ad20c1c02501a207b40ed812b020900b6055802c82b7062c2118277061614d4a5f88f50c9104feb1181a481e70344012c025030d01d613591b5034205fc1908b88804b06ec012815b01e604fc71d8e3f04223ff47e28fdf03061ffc4798075030a129c7d981b72eaa3e940d5c1ab00aa0a641588b8905222bac18496788307056c0c281b71f66084471f8e3b1ffa04fcb75817305320a145c4413f9fbe056c7fe818501e606ec7c98fc51c7638fc1088fb30c5204fc800869f047e3f4c5c484211fde13846c782d5194104fe09f82111c7e38ec7c9818503fe03cc055802517125dd42c08329085a1c747f7846108f214042708f2d0a1a41a42b28fd303062daa09fcfb3030a010c25281ff037604fc05687ff11e63fec9d38fc4827f18a47c98185008607fc0dd80ed1f8a3fec0d0975f140a24c409f41838342060a14ccb890562031412f40f381e60842135c4172c2a068490940f3830e0ac4062818509b6056c1358fdf23a6449465684e51712097c7f78377082e03cc23084632d463f92135c187056203140c281ff09b602ac0ad8fdf23a644942728b8904be0ca413595092ce23f8c2b28173050b1a0c0d0832084d73f7c23097210aca585434141ff83762ee2079c1bb01e61a0c2b241ef8d661aba0e9c4792f4d06ee0ad8ffd1fbe04ac0c241998e860df20c2c0251edd056e0c3815b1f8a1d3c108415b857a056c1084181ae42130a0b7c21d272d056e05580cb1f8a00947b781870956513c4b6939326f2120423086332c7a028c16182b1018a5c84498969d01ee58540c981c7038a3fbc2968fdf094a40047fd8fb31f320fac5ab940702963e941a38f9281975bec065413d81460862065c187004a3dbc7f780b181563fe47ef84a5008612ac2628573098611845de80ab04223f9471f8e3b018a0b0c5c485d1096213cc29685c12c72113446a88a5115209343fc8899119a02b459c855302e63e4c0c9832080a71a8c0d980528143010c25280ad04661ffc3fb829710b2209c0ad4025842202840589357004a3f12058c025002a3f1425680a101624e8c57340a1804a00d40f781bb095a0614261813d08c23f7c14395c103fe0a5c7254025819600949db8fa4804b3ff4256944f014205bc70696d103023fbc0f887671f3240040128fb31fa60d9c3a684091aea07346b1416f9f4a032e0b784ad01963ff40c38fd3289e0f747ef90011f66005434f8199276105beb1184ad01963ff40c38f932972513c7cc8fb31fbe40041b381770c52128c13540cb814e05bc10384af1f6602aca5c818903ba098c0658ff91f323e4c29981d2848f10240e9c2fd02ee0d9c1a5887e836b12ac9c98315014601cc49885610aba117c85b8630821f04ac2b3810e815715f49c981d3015606740f6862904c20414021812b03b606d40af890f08de059a0dac0ab03da074c082812b036a076a0e9c0ab17a206920dbc043006e3f7a0dac0d1015618040c341ad848e076a055c1b70afa5a0c05581b5035a355c248856d03a615aa140c03d08ce54020e9d4cb037102ae0558163057a0cb414040ab835a15fcb4181b72e3202ac3c0840328fd02ae2bf81ad036e) (q (ReplayFast.packedGroup 6 0x20c6c44103a126092c85c40e38206038c58585fb1685040e5a48b0d0bd22d12071c5e30bde2c2206bc387073e0e941c98d488037000c06b801b015604140718315057a058cb0a81a10b0210bc06380f7081e533ca3c40d781ae000a080c4b119fa13cc1a688a88037000c00d80d7855a068406340a9800601cc85e845e8037000c055801b01c61e3406b81010152040ca5c934f021f047c97d41038006041406981030922000cb0a81a12a4a00840b5814f0392072c1b083ec8207000c06b80e3098a073cb0a81a103960084063816b02d2125c001831505ce165c53a85bd07d60d84a8540a98152040c08780ab01c61e34080811900060cac06b8429024e195427287671866143a08cc0030156048c0548103021e0cac06b80e30f1a040408c8429024e195427287670a1e33dc379812b22c9046600186910c4e048c19580d701a600940d08e1f0852049c0e8824d0caa13940b987670a1e33dc01b812b130a2722089c76f02321a4403f8cc68207040c054c0d70151040e055801b268a043c06b934f023a11e409181030225048ea5c80028207000c069802519fa22942588435055e040a08fc12b2151040e00180e32c2a0684214802103ae12f4081852d2b4e49340959056823b000c069802501ae006c0559345269e178418a82bd26fa131cbec85732a4a58540d096851c3e1394010805924f20ec401582390e1a0a4c0f4811308d612c42798c3905fe36c40b28c9082274ba40959092821f000c0718101020a0c5419f8f470006041418a80d70156038c3c68101067e1c1435f86b1192e58540d0876109c602a401083eb170a108c0e68fba820b000c03781b10185040615e81628037000c08080f301860c5449885dd01c602ac3c6801b0301040e00281710e863f6200dc003018603dc063802101c6124425e817102d63f6400d81cd0d661c7c2fc83eb2695040600180f30186008406b80e3020212444c08fd88203000c079893101a63e7207cc0f9169e2c342f98b4881f303e458585eb161d03e62f78605169503de0019721098d03ce0d0800281af000c0d0800301c6035c49880ef9c164de2071c003055206cc06340d78006585415e80e302c6035a071d00700061aec0d08bbd0e0a1ac401080ab272612ac029876502d207340358f4681af000c0378021272612ac18a833f1c92014c5de81a1085205c40b4849b0a7a14fc0e5942f0cc2224c3b286e706c502ee850904f211a40fc83890a70c5e482c81e40b1a13a04ac97840a980064cbca5c909502564baa051d1ad23164714ae09192814300141e583d7043a09f204dc4f7072e2c72034c069164e0b54586406985b60b645824035810a4bda016c09b2661002e2c8800b1b89006e1de9522802f13840964011800609740504007800a000c05591c90562001c85084ad2c46513c0cc917724c24d1400893b7040e1d3c1619219253e14b40ee8257048d0046001962322ee037402384ad289e4d149308f331e5e2e241a0809d1e624d0425186290022009400b933f06fe1d6499584e51d7a4a7c371931709c2095434f8dd11ada541c3fa84f509e207840ef85a10429005e251869b0c5a035c94f96972431004600180d3046a066a003c0031e66001c94f80112682005c99f80d1004a08d499592610176486200bc003002e438c0124017800e1322008c003000e4a7c1588bbd058618cc9bc9413237e4cac00897092df603440584011a1d611ec0794007800604ac3a79340800b028c001c0030956001476a80050bc200440128003006a069400b86c1020900160018035034a00140db8182800b0044224810500064de424093930c6658f40b38035034a12ac055944f000a001ca14868707ee0fe43c581352469001e0828167002211240019379090200d40d280050956513c0038147015618ccb1c85db0cc2463c0a086448023065c00880032df6057a008c0110036054a00fd6910049006e0cb8167020a11bc2f08003006a069400380ab00364e4c08f8173031605fc0e681cb033e048c13785270225006e0168017804a06b40014011800e004444a8196802319b4071800382ce001c0828003004a04fc0f68ba1000e588c09581a48007000c0af81ed01f20414003807b030e33bcafd8069032e076c231807b030e57ec0cb847f000e013405584df028e4ff40a181550036007c279869f0265000e003810508de07b42cd80ab2c46050c0d280ef00860edc0ed889f112e1a7413680a91086228c3fa80d1090e00940c38895032e13cc504844d0012170437280170226004400140a980861a741368174814b11ec0124087aee207da016c895000d004610b80078156059c08284e503e603dc003815f0022069401680252bf611fc0cb827108c6076c6da82cd1daa06a46a0402d820a00440d2800702ce14145d04011800e057c0a181a3020a059c01a84ad19de07b401283a7112e228c67e8759032d001e07b81050346011c0b381f308de001c0128087005a069401a8011021d00b6003802508de040c01681db026a03ba016c46f2d26227446288971146001c0128047028602940cb84b109e611342e0802c814b11ec0ce898f26f207b2043c167020a07cc0d180f7000e009423785e10226021c0d284a50856067c05280ef2dda09fc127408782ce041423781f30346011c2cf8445112e228c44f884301ee) (ReplayFast.packedGroup 6 0x1540ad87190be202b43fb88a301ae542c194830901ca03545ce85812eea03dc266848081cb000c15e8163062a007405580190256034c0128037094e006c38c80ad0fee228c06b950b08520d8c3ff89010e361c741728bc1052e039405f92f319fa03d205fc0032d3a02fa07ad2e900c64b9a072c01b235a4904bde92c681af000c06980251dfa3c1467e871281ab015421485cd06c64eac14e81070d4d02ee97b8f3d00060af408580bb062a0354154950a81ab000c15e810b01760c544e280c68177000c192832706564cbc15e810b0032006c0698025239a005c8bd825f25a60eac0089264801f209c00782e88173000c0698025003200dc13096eb0ffe1fdc42c88272b3d02be00180dd0032006c076853301a6009402e8435006e02647a188bb0fee20c43f3824101e101e600c801b084900660a1807900360064b1183a30c9e02ac9699697239a4d049a6921d0f5e4992051d2d322f605dc8e6407980f200648524079815601e204dc647123e139c60540798006034c01280790136396c15e8195057612ac3ac8315003a542c2148e1f04fe0b9414b80ba8137000c9bc80d30902000c9bc9393062a006c15e8073126257dc719802f032a117c4d78ed316e610a435b8bbd0e3e575c002800300362ef436486b7062a0af40ca8e331da610a425580d3005216ec019805705724484035814080f301e404d80ab212d026e1d18079003202ac99a4079800642547f68019267a4254b1180192d2e006c90a925b238a45d4732864f25a500be25581328033006400ec7c50005006600280030c7e050c055801b00321314261801d065210a40cc80a900f20b94b1196970c9e04cc051802f0136072c53240a386b60c6204dc0050006006426285810c7e130c00e8329015201e432780af25ae006cb1193330ece02ac0a18429057a0b94099969703320d0468680d3004a00bc1b180d50c32203c40988651122026c0518b2500fe04ec6438c89191a19c48c240af800a000c31f8019098a1604261801d065202a403c864f0ece588c272801b0156050c21482e502660664686850f00d654c41b086190426000c0698025057a1d340ea80d500fe203c5a88b47169a238463640a387ca104204dc38d00fe04ec6118c19015e306a017c0030c7e13142c0876709ca10a4172829709860ca4054875908c2050c0558d0d01a600940e281c106c61864051802f25ae035c0ea807f013500be31f8767005e143a051c01b01464b1c1c3817722e100be00184c308c2006c06980250172017407292cf005e4984143921881cb130c2308113063d02e632692e702264b92054c003028602ac00d80d32e4212049d8803f026602a409e407980060064261801d08520cac26285810c7e050c0558d0d057a058c18a801b1c3e42a407280b90d6e1b2403c863d00d604f4a9883610c32133c07a850e81cb0014001832b098a16040558cad043a143c03583df2a620d8430c80e481730014001832b098a16040558541027a07bc05c863d09c601ac2c4850f2a620d8407ac3df01cb59b4015c25f05250076001863f02860af40b180ab062a006ca8586bb0d7a1afc2a0863d0279006600182bd02c60c5425680192a160cf409f4019828602ac2148019003a1604a8a871d01ed007600180d3004a02ac256802b003201cc8388415085218fc0a1801b0ece1e3417382932796007485483eb2a6255a430c874d020a359c1c08d58803b000c31f8767095a01cc069841502860094b90824516ba428c34d8102803300ac25680e500364f2c002801908520d0431f801b057a387c149801d00aa31140c884e507be2eb45db8bc707c20e0420590b101a90396001801b00564f2c061832b065212b424984910c7e050c15e816301560c540698025029e16040e281c11a1a12f43b3874701ea387c1498119188a52d408e80e50b5503d600184ad0c7e050c055831501a6435420a82450ad2428c1ad80f4829f00ac214832b065212b40a78003095a050c19b84a10156006c06980252062423484a90a1013b0274066414f800a000c31f8143057a058c0558315003602fc0a7845f2792176401986c90d6a1b0ca30918f01d608b43eb8aeb0e3e2cc41f6909e829f000c05f84c70c7e050c055845309fa1adc36286c9045a16dca2f871f07da05068b690b48057000c002842906560ca4256863f02860af40b180ab062a006c0698025083e097c02b81510186054c11680c9029e00cc0f386c90d6a14640a08003095a18fc2c081c1097a2dcc1ef87610055053e001815100360c54194841f0c7e0cac15e816304be034c256805702a603240a180ab045a030c214802509aa03ac26881410b02070425e83df00f200aeb3883d70a1e00ac0a74153800a1b1436180eb071d050600184ad02a24ec414b841f098e11840a041518006107c21484ad01a601cc1728297082a05020a7c1032169050e16f8002828341fc82795c1207d04fe00182bd032a0c5472d833e826b01fc58f8b2107022ca204dc09b165104ce0018e0f0b1604be8df813c825b000c31380730ede1a442ba8d8a824f24c40014125abee000a084c1090b4e04943d887a91b4904962d38da70f6e385a08fc56f0bcd003600180d3004a043c006812b214e092c846400da5c64bcc00692f88207040c844411d861218ea08ccafb0102020c57b41059916)))) (q (q (ReplayFast.packedGroup 6 0x34953417b9712000a07ec00d01f905d622e800282e30bdc001416ba302000a0b4ce330005059e32a800282cb0c84001415fab02000a0adcf3f0005055600691310005054ea85800282a3001411d414fae42000a0a4c0050451050e5328002828351b4001413fad3a000a09ccd8b000504de0028226825f001410e412b8562000a062c0c5000504864e2800280e301c4001406f80de000a08ec00d2545046600692ae822f00349544113801a4a7a087c00d2459042e00692b0820f003494b4105801a467a081c00d1dc1040600692a481f7003483040f9801a451a07bc00d250103d600682b481df00348ce40c18182000a076c00d0861039600692a081bf003414840d7801a0a2a06ac00d0519034e0068294819b003414740c7801a48ba061c00d2519019e0338002817f00348fb40bb801a47ca019c005006502e606380028163030c00140afa762000a056c1a7000502a6006904880e701cc0014083960a020c5914099a172424c22590568063000c006803080f309cc5604063801a3edc0d792ae80af003481c4031980a51dc29b402f80060034111402b800a000c202821b018d00a6001800d11aa455c124401d800618e4097401b91aa18cc1e386608033314462d87a918b1003e00680d1252d0036001800d001e0064077400f8006006400e800f001a12ac9bc93930e9e006c0698025057a57dc49881b525ea058c9758133038a513c014813b04f6181c07c401d800600349bc93930e9e034c15e810b090224c40da81c72bae00a200cc003001e003400c801b01a60094b7d82bb003a10cc252802b2422495c98691c100ba01e2015c00300320074252800d01565bec007937908c24e4c2b9801b01a6009409d80172b0e46ec27991c8803b000c00684ab289e02acb7d874f0036034c01291af25d64be497d92f307de4b8a007c0ab001a401c015800f005e007400d8019014e311489e915d229e004488f401d8006006c00684ab26f21d3c21482e50266387c126832b057a058c014944f003a0c5400c8aeb006207440c980630e32490c97c862f00ad018e001800d272615cc3a78019014e006c069802500c613a43bd8f350ede0264080921124ae4b1c09091c08133006400d920f258646ec090925080c700349bc84610032080c2b2859309b6220c30d40318006006c00684ab26f21d3c21482e50266387c126944f003a11849c9801902e607040618021002a018c018861b0b26197c101806b25f5018e006937908c212ac00c8363022e186426d86210cc2159431280578006006c069802525d6490c01bd1af25e64aec06f92e2805f0014001802b001a12ac3a7944f0d96006c00e8199001e0af40b183152726542c38486b10d761afc38291d30eca0c4c2a082191d0a00dc08a81cd005d00de002801b001a12ac00e8199289e4e4c0e7802f8272196430d402b80060af40b1800f005203bc00640298006001418a800d0956006c014944f003a4de43a78019014e034c039875911fe57dc498803f065210a4017821908be18d431b89af09fa00cc35b80570b761c7c15c876500d645b49aa92d7243649d4983812123ad003e00182bd02c6003413d800f1c3e23fa007c003001a0aec077400d8176006400d812b235e000c05d8143001a00ac15e8163062a007405580190256035ca858361029210a4253809901a60094299800f22b6459431380cd22b224c409681c52a2a459a007c0030176050c006802b0a660af40b18315003a02ac00c812b01ae542c1b0801b01da00dcafb8931001e0a5c0c9924b0c5202e201bc0030176050c00c812b0056006c07680d3004a00dc05496eb015a1fdc03192e681530064253924b0c4e02a2056c0030176003415e8163062a00740558143003204ac06b950b06c200ac00784b70c4e129c05792e28153000c00c809901a6009492080cd247d003e00184b70c4e037400c801b01da14cc09b812b094e034c01280372bee24c414b8193037a071405c9505001e49044c8899d1032145407d400d81760034015c0ab003204ac979400d800600ac15e8163062a007405d80ab0286006409580d72a16129c0698025006e006c0068e1f049a2eec05687f700c64b8c00180d3004a11e405f811880c7000c4518019094e006c0698025086a33f425891ad2e7e4902006c00300560af40b18315003a02ec0558143003204ac06b950b08520ca4053801b01a6035403181d9001a23d420f80f707a2015c3eb81530459003605d80190256050c006801b25f64bac97c91af0a6604b2006c0bb003204ac0a180ab014e0032031c00301760064095802b00362eec0a180d3004a00dc053858101525a740e080c7052e490cb75810f0006006405380d3004a1ffc3fb8901114603d40318cfd016102a600180a901760064095802b00362eec06981190049035600180bb003204ac015801b17760af40b18315003a02ac0a180d72a1610a405380d3004a06440ec81190153000c15e8163062a007405d80ab0286006409580d72a160ca425e80a88057000c15e8163062a007405d80ab0286006409580d72a160354015400d801a4bd206bc0030032129c04c801b01a6009477e8f051e223a4c3898627019900ae001801d057a058c18a8019014e0cac0158e1e81ab000c05d80190256050c00e82bd02c602ac18a84a701a6009401b80a70036) (q (ReplayFast.packedGroup 6 0x714a4140a981520934256936d277a02d4025800b01c20634b2f40e1815209349b6804b001612b405a80e104a2063496940e1815209349b6804b001612b405a93bd23d206341a440a981520434054926504a60472054d0a50152095407d40a98152035e12a904e800b001406440cb991a01fc59540578196015402b40cb822a04445e086f501c2015e06f80570e45031e193832501e902fe02780bb005d012603380ae804b0124012402f805e0092014c0290049025604a8024817b0534012408b8116009205dc47f004902de0a380248097012c012404d809a0092027c04f0049019e033802481431e4411b40998656077a049c0990015016e75d805a80f305dc0b0400d801a01e2048c4a32ea9023e37c810080ef01dc0d6405380a606da046c26901ed022624c80f680f7099407b4075ab76002a035c12903a5018e225800a80c318b4005405181a2002a024c067011d00be03380908053019c046401bae12032a00cc0f302d9005eae0825b0b4607742518ac9009218a4ba582c70016009414b8140801b08c4005c00d020601cc0b48125024e02ac0cb800b09565bec5de84c3098a04cc01f801700d6061c32b81708017040c03981970156003400580f7086600640e98fe9021601d408c8117020a189c44b84a32f49006600580f70bc200a400c801a80531784005807b0305006e00585e10b7200340448cb6801b040c0928297001601ccb72801b02ea1184093845f06a2065401480ab026213f405e800d22d900a607b921b02325704063400d820601cc00d845f2dca02ac093813109fa1adc64e80290e3e1e440b480c502c63b4c1af806100160d440ca800d017a5a2c071802f045e327c6378159190900be00580ba801b040c03996e5001a03da014c103024a0a5c00580732dca006c093845f06a20654055813109fa1adc05e802f0052038c03f8cc11976178c662402f8e9200a48b6871f0f7e1f2cbe28686805300bc07b401b8016040c03996e5024e056c0b1806300a2033406b84ab2726024caf3802900360f344b6817b038a0d8a049c0630016040c02880cd272601cc2e996e5015605a409385bb0cbe1ba4035c4ab177a071c03540518206049434084ad030e002c03996e5015601440cb841280a30284081807302d212b4031809305121a8c10381250d02061c005858d00f65b94af3814b0306327c63c80fd036a01441ff40a1820601ccb72800b01ee02ec2cf80e48127040c03996e5001603dc049800d81fe0032049c00b0206588c03180d500e65b942dc81250d0212b40c38685015605a40939483095a01cc0cb8581027e071c0cc826701fa05f40508ddd1bad018e08181250d0201ccb72800b024e024c03184ad2906070405a40938956046c33240638206049404984530d0a002c03996e50156049c07b85b90342018c8ed8d1718a634ac05b807f0a8a2c540e28d1c80c703dc2dc8119017e018c2bc40938016040c03996e501ee4de49be85b9019a06847f48d01189e03fc031402fa43604641f180c68033476c006c093017d002e00593930016040c093807302d2056c00c80c5032a02ac0cb813f038a003491d83468033040c09380190ac2079200cc103034e01540064017a8a625b419381548017040c039800b2dca074a005c02f018a040c0398169024a049c0b180ab0016124c34084c508be3b4c09889af2a12003402a81c121dd00360818073032e04fcb678016801706a407b8fe9095a040c01780c5024e01cc0b4815b02c6065c056801700aa076c0068aeb02fe4f2c06f800b035e0064538838328c22faca4a8cad13c100660be87670362181c00c807f163106be25e8581027e1d9c2b441a9820600bc093812502b601cc0b18187098a0d4422f8685289e065c09f81c702fa5b3c00b81db053a1d9c1f5406b80d605f200bc0f701f203ec0778017020d00be0818155064e00bc0d481e5015613f435b83010e4a05c68b680e48207040cb11817080ef01dc0dc4135826a07520a4c55b0ac6052405c4103820603ea0b8c17101f1040e0b880f90156044c081800301de14cc06181e9177a05f407b81632726041c2b98395193204040c9817b02ca043c0c581ae82731dbc09c41e9820e03dc2528433018612c467e8103023a229400180ef0a66569c08741af82fe00460bc801082e305c4055811282e3030c07b803d08ce0174258810709c204ec27987712a0215cc25084c4824333940f580b881b7119c27080da80eb03dc90d9399023100360b880ab035e0c24090400b801a002a001c003001a01d20d5c003001a06aa0f3c25900050796006820f000500160028742833300140cc405380a6000a0dcc1b90005074e00681d3000507860068537000504f609e800283bf097c00141db8532000a064c0c90005076613a800283030604001416f800a05ba03bc00500ed075e3718002807f00fc0014157801a055a0ddc00506f506de00281f0836b00340fd41b3800a07f2036c00d00d906c60068740835f001439a41ad800a1b2a0d4c00d2f3a000a0d3c003001a09e203ec00d00f902de00680b6812700340494089801a02220d2c00d17dd068e00282ec8343003420e419f801a2d8a0cecb830005066e00282ca821b00340864197ac2a000a0cac2c30005064693c8002830f0014b804185a676000a0c1c00d1f6905fe006927c82fb) (ReplayFast.packedGroup 6 0x4d040238067009200040b480b1032e0a5c9a68193239a03140bd853301524994490823300ba45ea006c00701564cbc2558bbd00560034007801b002d003e00691c1000e4cbc25580ab265610cc00790950312081c9db917124ae1b44908400d824600340cb4017803e00440009330802312ac319801d21d5003601c8066800f18fc003801100120032008c051000f128c31f80ab008e019c02480010162065c14b8193015a00bc23080bb014a005c01680432d262284400803701521594078806300b218a400380ef121e472a003c63f00ce065c01680ab0002012414b80b1032600bc23080bb014a005c01b80a90aca011c05684a32d26228440080f100c6016431480b7009a001c062889702d205e40088f4300764b0a02cc047232a3b1c0bc81db246d00deb49889d118a225c45c88a3104e029c31f81012686473c9989349263a00dc04785330e5a515c23484b1141215640bc8941136d00b601780bb08c2012414b863f0012428c96580fa802f000403381970162064c0178461017600fc01640118a66010c25184330c52004402c890f0186005c0834059a5a23ce40c5805a805b128c31f802d01fa087c003800901520f7c0218b4100b245e2017c0670162064c0cb8001094618fc030802f005a087c02f80070a660024054892107bd00be0308067016202b4024804700c601d4027802e80eb019c0588193032e00040248075243e040436a926680eb0a5c251863f000e002405480752b62227cbab91951682413a03ad18d168240fa031c00122fa3a1407c815f227a004c36a912c80c3013405b802480bf019c05880ad00920004023802d1d0a057c05e809480b3263c89e403f809a02dc014403b808e474c272809902a500e6028800d8156002c01c90a3007e00ec01e8473001a02a478d909100c6414a006c03b0d2e11cc336803f177a024c846800d0e1e425201fc03f00b2429202ec09925a5016601d80392146035cbe7403f895600e484a8bbd00e6065c01d866d007e04f431290a1214640c485486970a6615d409c403b8072429c01d81272146413c03090a509562ef40ca939312da42a40158351038a071c84a86a10e1e0fac6f98b4f0e92052c28480e6807700e484680592142017c44b88a300e900e601c90a1212a00ec299805d010a423423c812d2eea42a2042d08d0252429a02ec3b3211900ee8468073032e40c201cc0392142011c84a8e5b02f60174233803d1412229444c808509562ef40ca9379272642a429685d10ae6036c64c86152046064caf38165025e00ea042c047212a42949cc9599207e136c0d58ce28073429c04284b300ba428472d90a50946189c01c9094810b11242558bbd212a075c01590a10a2242a203accfd212901662bb9378808f011c03a80852c460162023c047010e016403380b1224a058c0df829f19420b6c6414087808e0cbc19694830012070404380b9032a03d2045c1c10161021e36386cd0156048c2a0408580ce013409b40759be23bfa023c0472c4646ac02c804c808f0c8c1988047092a019c09b80b10116589a023c6b90646011c39289672eea58ac02c80ba808f02ac89281630d9a0cc4023816b00ea064c0429483098a2e1425084ab212a3c9c73f8f2122023a52042c0ab0d8e1b340b585410d720bd41798581038e50941eb87610956196c09e4075828602c4033805980a23962023c0ab065a0c8c023858100b203b40e840598d8e1ae41968581038e1e2c3b283eb1e89011e89286cd06622e1478f403989e60274140903100060f7a01bd31d266213cc9a14013809e004a00bc4b1002d00d60288e56802f18a4ad38d29114a5cf2009c0bd0051002601a80a90012490c00b84ad0312048c087913d23c6495c8ca804709c24f3c2d18013113e228491b8843012e0f74025813b045611c40434017895a06240558017010a58ac921913d24c2495c93480db24a1002609180ab006a12b40548629001200e402c8e0d050605cc042803725d5016601a8009007212b40c481230156016402580b307ba035202cd20525d64bcc8d7915d25c633f406e843500ba0d4a01cc4ad00d6049400f8297002e4814b9a8855107e14ec97a4017895a00e2004c0350c5212b4054800900d6130c00f846100ea005c90d80399c1a04fca414009806a02ac0548009262e128c21984ad0312048c055917702264cac8e480072686011c27080dd16720004259889f112e227409d88592b5e1daca2595fc801300d40548039013e12c40918009020e47042998090801312c425184f308c6028c023951f2a02227c004805910b2568414b80ae8147118c00b84a30c5212b40c48123223e44b404e8084813f12c425184330c52027c2568189024603f410f85331e8622c447588a7274e02442708cfd08c60bc405f80172259024621984a3013e18a443884ad031245c40238091242238341418173091a4b1a01cc4ad031200e4326930c807300e414184ad1c1a062427280ab289e00ac3b39483039a143c98f4085895a383403380b5016100e601a920f0daa030a01ac035095a062409180a30156033c96992f722f647349a087c10a660374bb2882b103a021401c932e819f019c058804b2c6202d60e09482806b00d402583dc806b002c14180350456487201ac0cf006a4cbc8bd84e502762c1c0c680b5028500d60678034816b))) (q (ReplayFast.packedGroup 6 0x340c081e0801b001c001824d01521e44255802f0b5a16c42da93bd00e20cec193818503c602bc01987210416009c000800d047a0fac0df809a801b1e4400180a9095600bc003824d0aa24ef418585c500b2055c046806d0b5d001e0018001000e0034007c0f700f64774129903a801b1e440018007001a02ac126800f032e03cc00c8073004201c405c80a903b2531c07a83bf0e722352007c7910006001c00680ab049a02a4255875b001e02c406480170036068c2628541038e135c0a883d28037000c12680070152003c0588017000203dc46a803100aa083411e941f0e4d005e25593a2801f1e440018007001a02a43ad84ab049a005c00d800f079e58042d881808037008ca9d4017878651ea007c001047a03dc001824d001e030433a400f80ce01bc05c81d1111e12541ac83d2801b00041268767152612ac097889328220832003c001049a4ef4b82818d01124812001c00d0f2202ac0008007033a000c272800f078a06fc0e481cd01da06441af8b3125d5003e003800f0286071ca41400f801e0046000907e801f02ac00080031e02001c00692eb25e615d40078bbb0e520ebc016400f800203dc007842101a2019c00980b101a6071c9c9400f81560004979819d008e1e440a9817b030a048497c81c72c2d000e003800d0f2206740cf8001001e18fc00880031e021084b11819d008e054c0c281c3019a045421d80550dea2f02001d623033e03b403e832906ba000c01f805900ad0046b1183c501bd003e3c8819d033e003c00088b70989003e0e681c7039e01140584007800e003401b800f09560004055801b0f22131c00b80108037019c05884ad095612f40e28025009e033200bc0bb0a2d004603381690f220424263801701761e2c359871e801f12b400d4007806e02ac3c8802b07d600dc006801d000e003c3c895310d66001c262801100370004025401180ce0124058819703822512003c6e90d661e44a988705000203dc0238007130a004434f86990a2e4c2438d817a8023007c6d34007898a02ac3c8802b000203dc00395e70cc2006cb7d81d900a6004401a81c503961c9c0a1805880234b3c8d192b90a66004200ec791006e000407b800d12ce1c7c1b0801d00d2130c05d86190072579c063807f18bd00e600480de803b1e444b3836102ce00340078325064e1c7ca988705015600ac01b8047098a130c05d8619003a079c01d850f00a20f7a00ec3252bce0664063801d07ad00de0068791006e0f441dd802d001e0004025800101ee00fc11e8726806f000405587672402448425581b3024601340cb4035801601a403f8409026a1b7c3ca80ca801f0a24004400d801a4db4b828039002a022c021400d800203dc0558035008e1e440078043007a1c1c090802b025605ec25584bd0f160ca416486c5195a1a1427e8175006e00040068051212a41ec2358c30801b0004055806700c202f4058819701b2064c00692ee807b000401e80f68087000407b80ab006a1e44021812b024200f2021c00101ee010c67882d518a1010e02187b10f5a33d201bc361006d010e00080f7015600d43c8803d2bd633e416d8d32807b33ec16d8d34801f00040558791033a00f4210835f06ae0d74021805d00be003caf58ba4801f316c58c8ce11a6e01fc28f8013007e003c901405f800202ac3c8854f130a12ac015405d800203dc62882d91a3d010e0e3804d016100f6000907f000202ac01a80470f22014403380b1032e070c0df8f0102f604840218b94806b00f401a86d280b7000405580471cae42040bd876f210d016638c907e809b019c025c05120fd00e69b69705002a06fc058403580721e4401a83c9039a0db201ac03d0072011c3c880350ece01f40d291210c8a12ac0b788d503c205542ef861b030100d601e8039033a1db42108035038e2e9201ac001008e02c40c2814300de019c01a833e808700fc014804b047900f601c819d008e1e44382835f01da054c0388185015e065c0df835f122e54c44b383db0d66223a01cc791007a00e402186e7009a315c67a82d5001602ec38f404d807a010c37380390f221e843d18cf1189a12f416c81bb0e3e002c00d40438eda24e43ca87a319f100e626380370072019c0e280b0807b285c352403980a2002c9be84c3000212ac84290950d3e340c23a846b214601ac83d4037812a002c01b807f05aa020a01bcb030102313a017c02b00ee0524262402d81e60f9c0cb401f85aa331200ec1c10171005e00b811f0f621e9470d4017823e36a43cb8da6800b00141ed4011a5ae4b3c9608395256d003e0c7915a801b42548d692ed060a456a003c4c30056053c1f580af12da031ca2940018156001c2558bbd0056003c033801b032e007c008800d00024d22006c007001e02ac0338197003612ac5de802b003e004406780b10326003423780012686473c8538533280e00fc8be400f801e588c01c400f8072001c091800b177a0034055800f2392447c8e8813b01b646ec0939393038e0714034400f800e4edc1039197001600f425580ab177a00ac006800f22ee44b48bf913d0456098c0ee80e906ce45f4adf82970486215441f88a702ba244467e86eb2df645aa007c471007a138409d909900f220841b3884323c608ac13182fd2cca1d42003c009000e4294003811d008612940688f3d0156) (q (ReplayFast.packedGroup 3 0x74000804f015a004c005800d007e00a4075823d037a1adc1808144803b000497a401b800e000497b4011802200260038008800700040014019801e05a200bc00f016100560028048801f019c002c001000a18fc004804a800b001c002400d808e2d82005c0470335000e00192fa800f00040018bbd25f50016028800900024212001c003000a000407b80a9001e465c10380890bc9001600280070006093433180a8800b000c12693bd000e1e4405484ab0aa216d42d8802f001a00540278209015e02c40f080c7001606940df81970009002e005800700060344167805b014100360038003049a02a42a885b10956) (ReplayFast.packedGroup 1 0x800f032d00060018005000202ecbba40018022006c25380070002004407b920525ea01040329242800f00047808015003200140048017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38426 : (runProg 6 (evenMask 217) (s38426,get4 s38426 0) p38426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h46 h80 h84 h85 h98 h103 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R (R Z6873 u46 46) u110 110),(R u1 Z3 1)⟩,⟨Z918,Z4328,(R Z7522 u98 98),Z918⟩,⟨(R u91 Z1596 91),Z5182,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2663,(R Z5849 u120 120),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z159 8),Z3601,(R Z6996 u98 98),(R u8 Z159 8)⟩,⟨Z1137,Z4544,(R (R (R Z7646 u46 46) u98 98) u110 110),Z1137⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5361 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2845,(R (R Z6209 u46 46) u110 110),Z2845,Z2845⟩⟩,⟨⟨Z484,Z3824,(R Z7138 u108 108),Z484⟩,⟨Z1330,Z4935,(R Z7762 u98 98),Z1330⟩,⟨(R Z2221 u108 108),Z5467,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6548 u46 46) u98 98) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4146,Z7283,(R u80 Z699 80)⟩,⟨Z1501,Z5089,Z1501,Z1501⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z5703 u120 120),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3247,(R Z6738 u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,Z6908,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4388,(R (R Z7556 u46 46) u110 110),(R u91 Z977 91)⟩,⟨(R u80 Z1644 80),(R Z5205 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2698 u84 84) u120 120),Z5954,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3641,(R (R Z7022 u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1169,Z4620,(R (R Z7674 u46 46) u110 110),Z1169⟩,⟨Z1905,(R (R Z5386 u84 84) u120 120),Z1905,Z1905⟩,⟨Z2877,Z6286,Z2877,Z2877⟩⟩,⟨⟨(R u27 Z524 27),Z3861,Z7186,(R u27 Z524 27)⟩,⟨(R u27 Z1377 27),Z5000,Z7790,(R u27 Z1377 27)⟩,⟨Z2243,Z5491,Z2243,Z2243⟩,⟨Z3100,(R Z6634 u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z752 80),Z4182,Z7342,(R u80 Z752 80)⟩,⟨Z1517,Z5112,Z1517,Z1517⟩,⟨Z2558,(R Z5739 u120 120),Z2558,Z2558⟩,⟨Z3272,Z6795,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z6954,(R u1 Z41 1)⟩,⟨Z1047,Z4446,(R (R (R Z7590 u85 85) u98 98) u108 108),Z1047⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨Z2764,Z6010,Z2764,Z2764⟩⟩,⟨⟨Z343,Z3722,(R (R Z7047 u46 46) u110 110),Z343⟩,⟨(R u8 Z1204 8),(R Z4678 u120 120),(R Z7695 u98 98),(R u8 Z1204 8)⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),(R Z5410 u84 84),(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨(R u121 Z2938 121),(R (R Z6412 u85 85) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z592 80),Z3886,(R Z7224 u85 85),(R u80 Z592 80)⟩,⟨Z1394,Z5039,(R (R Z7834 u46 46) u110 110),Z1394⟩,⟨(R Z2325 u110 110),Z5542,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3144 121),(R (R Z6666 u46 46) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4238 u120 120),(R (R (R Z7377 u46 46) u108 108) u110 110),(R u80 Z807 80)⟩,⟨Z1538,Z5135,Z1538,Z1538⟩,⟨Z2594,Z5776,Z2594,Z2594⟩,⟨Z3293,Z6820,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R (R Z6976 u46 46) u110 110),(R u1 Z100 1)⟩,⟨Z1105,Z4502,(R (R (R Z7618 u46 46) u85 85) u110 110),Z1105⟩,⟨Z1818,(R Z5331 u84 84),Z1818,Z1818⟩,⟨(R Z2800 u120 120),Z6086,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3787,(R Z7104 u85 85),(R u65 Z434 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4712 u120 120),Z7730,(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2132,Z5441,Z2132,Z2132⟩,⟨(R u57 Z2954 57),(R (R Z6472 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z643,(R Z4106 u120 120),(R Z7253 u98 98),Z643⟩,⟨(R u91 Z1430 91),(R Z5069 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z5654,Z2415,Z2415⟩,⟨(R Z3205 u110 110),Z6717,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u1 Z849 1),(R Z4286 u84 84),(R (R Z7494 u85 85) u108 108),(R u1 Z849 1)⟩,⟨(R u27 Z1554 27),Z5160,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2647,(R Z5812 u120 120),Z2647,Z2647⟩,⟨Z3321,(R Z6846 u98 98),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,Z6880,(R u1 Z10 1)⟩,⟨Z929,Z4346,(R Z7528 u98 98),Z929⟩,⟨Z1621,Z5186,Z1621,Z1621⟩,⟨Z2667,(R Z5853 u120 120),Z2667,Z2667⟩⟩,⟨⟨Z176,Z3614,(R Z7000 u98 98),Z176⟩,⟨Z1141,Z4552,(R Z7650 u98 98),Z1141⟩,⟨(R u37 Z1882 37),(R (R Z5369 u84 84) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6218,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z497,Z3830,(R Z7157 u108 108),Z497⟩,⟨Z1347,(R Z4946 u84 84),(R Z7766 u98 98),Z1347⟩,⟨Z2227,Z5473,Z2227,Z2227⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6556 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4156,(R Z7310 u98 98),(R u80 Z708 80)⟩,⟨Z1505,Z5094,Z1505,Z1505⟩,⟨(R u121 Z2519 121),Z5715,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3259,Z6748,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,(R Z6919 u85 85),(R u65 Z29 65)⟩,⟨(R Z985 u84 84),Z4404,(R (R Z7568 u85 85) u98 98),(R Z985 u84 84)⟩,⟨(R u80 Z1649 80),Z5213,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u37 Z2710 37),(R Z5977 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u8 Z261 8),Z3647,(R (R Z7026 u46 46) u110 110),(R u8 Z261 8)⟩,⟨Z1182,Z4640,Z7678,Z1182⟩,⟨(R (R Z1931 u40 40) u46 46),(R Z5391 u84 84),(R (R Z1931 u40 40) u46 46),(R (R Z1931 u40 40) u46 46)⟩,⟨(R Z2885 u40 40),(R Z6374 u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u91 Z548 91),Z3866,Z7206,(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z5010,Z7795,(R u91 Z1381 91)⟩,⟨Z2248,Z5496,Z2248,Z2248⟩,⟨Z3105,(R Z6646 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z757 80),(R Z4190 u84 84),Z7351,(R u80 Z757 80)⟩,⟨Z1521,Z5116,Z1521,Z1521⟩,⟨Z2568,(R Z5749 u120 120),Z2568,Z2568⟩,⟨Z3276,Z6805,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,(R Z6959 u85 85),(R u1 Z45 1)⟩,⟨Z1067,Z4460,(R (R Z7594 u85 85) u98 98),Z1067⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨Z2771,Z6038,Z2771,Z2771⟩⟩,⟨⟨(R Z352 u103 103),Z3750,(R (R Z7062 u46 46) u110 110),(R Z352 u103 103)⟩,⟨(R u8 Z1209 8),Z4686,(R Z7713 u108 108),(R u8 Z1209 8)⟩,⟨(R u57 Z2067 57),(R Z5415 u84 84),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),(R Z6429 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4052,Z7234,(R u80 Z603 80)⟩,⟨(R u27 Z1398 27),(R Z5047 u120 120),(R (R Z7838 u46 46) u110 110),(R u27 Z1398 27)⟩,⟨Z2392,Z5587,Z2392,Z2392⟩,⟨Z3158,Z6676,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z815 80),Z4246,(R (R Z7383 u46 46) u110 110),(R u80 Z815 80)⟩,⟨Z1542,(R Z5144 u120 120),Z1542,Z1542⟩,⟨Z2621,(R Z5784 u120 120),Z2621,Z2621⟩,⟨Z3300,Z6826,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,Z6981,(R u65 Z116 65)⟩,⟨Z1109,Z4512,(R (R (R Z7622 u46 46) u85 85) u110 110),Z1109⟩,⟨Z1826,(R Z5337 u84 84),Z1826,Z1826⟩,⟨Z2804,Z6094,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z450 65),Z3800,Z7116,(R u65 Z450 65)⟩,⟨Z1254,(R Z4720 u120 120),(R Z7740 u98 98),Z1254⟩,⟨(R (R Z2167 u98 98) u108 108),Z5447,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z6509 u46 46) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z665,Z4116,(R Z7258 u108 108),Z665⟩,⟨Z1461,(R Z5073 u84 84),Z1461,Z1461⟩,⟨(R Z2429 u103 103),Z5674,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3209 u110 110),(R Z6721 u98 98),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z883,(R Z4294 u84 84),(R Z7498 u85 85),Z883⟩,⟨(R u27 Z1564 27),Z5164,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2651,Z5820,Z2651,Z2651⟩,⟨Z3337,Z6852,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3395,Z6889,(R u1 Z17 1)⟩,⟨(R Z933 u84 84),Z4360,(R (R (R Z7546 u46 46) u108 108) u110 110),(R Z933 u84 84)⟩,⟨(R Z1631 u16 16),Z5190,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2673,Z5860,Z2673,Z2673⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3618,Z7006,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1145 u85 85),Z4584,Z7656,(R Z1145 u85 85)⟩,⟨(R u101 Z1891 101),(R Z5374 u84 84),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2861,(R Z6254 u98 98),Z2861,Z2861⟩⟩,⟨⟨Z506,Z3837,(R (R Z7161 u46 46) u110 110),Z506⟩,⟨Z1354,Z4957,(R Z7778 u108 108),Z1354⟩,⟨Z2232,Z5479,Z2232,Z2232⟩,⟨Z3073,(R Z6564 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R Z722 u110 110),Z4163,(R Z7323 u85 85),(R Z722 u110 110)⟩,⟨Z1509,Z5099,Z1509,Z1509⟩,⟨Z2537,Z5722,Z2537,Z2537⟩,⟨Z3264,(R Z6757 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3449,(R (R Z6926 u46 46) u110 110),(R u65 Z33 65)⟩,⟨Z1008,Z4420,(R Z7575 u85 85),Z1008⟩,⟨Z1654,Z5217,Z1654,Z1654⟩,⟨(R u37 Z2720 37),Z5988,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R Z295 u72 72),Z3661,Z7031,(R Z295 u72 72)⟩,⟨Z1194,Z4652,Z7683,Z1194⟩,⟨(R u37 Z1969 37),(R Z5400 u84 84),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),Z6382,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3875,Z7211,(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5022,(R (R (R Z7821 u46 46) u108 108) u110 110),(R u91 Z1385 91)⟩,⟨(R u37 Z2290 37),(R Z5503 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R (R Z6655 u46 46) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,Z4204,(R Z7357 u98 98),Z761⟩,⟨Z1529,Z5125,Z1529,Z1529⟩,⟨Z2580,Z5753,Z2580,Z2580⟩,⟨Z3280,(R (R Z6811 u85 85) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R Z6966 u85 85),(R u65 Z66 65)⟩,⟨Z1097,Z4470,(R (R (R Z7599 u46 46) u85 85) u110 110),Z1097⟩,⟨Z1788,(R Z5320 u84 84),Z1788,Z1788⟩,⟨Z2777,Z6056,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z365 8),Z3760,(R Z7085 u98 98),(R u8 Z365 8)⟩,⟨(R u8 Z1215 8),Z4692,(R (R Z7719 u46 46) u110 110),(R u8 Z1215 8)⟩,⟨(R u121 Z2100 121),Z5421,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2946,(R Z6436 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4068,Z7243,Z618⟩,⟨(R u27 Z1402 27),(R Z5052 u120 120),(R (R Z7842 u46 46) u110 110),(R u27 Z1402 27)⟩,⟨Z2403,Z5596,Z2403,Z2403⟩,⟨Z3180,Z6694,Z3180,Z3180⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4256 u84 84),(R (R Z7387 u46 46) u110 110),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1546,Z5148,Z1546,Z1546⟩,⟨Z2630,(R Z5792 u120 120),Z2630,Z2630⟩,⟨Z3309,(R Z6832 u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R (R Z6986 u46 46) u110 110),(R u65 Z126 65)⟩,⟨Z1113,Z4526,(R Z7627 u85 85),Z1113⟩,⟨Z1833,(R (R Z5348 u84 84) u120 120),Z1833,Z1833⟩,⟨Z2811,(R (R Z6146 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨Z471,Z3814,Z7125,Z471⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4728,(R (R Z7752 u98 98) u108 108),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2172,Z5457,Z2172,Z2172⟩,⟨(R u121 Z2978 121),Z6520,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z670,(R Z4126 u84 84),(R (R (R Z7272 u46 46) u108 108) u110 110),Z670⟩,⟨Z1476,(R Z5079 u84 84),Z1476,Z1476⟩,⟨(R Z2434 u103 103),Z5678,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3220,Z6726,Z3220,Z3220⟩⟩,⟨⟨Z898,(R Z4302 u84 84),(R Z7502 u98 98),Z898⟩,⟨(R u27 Z1572 27),Z5172,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2655,Z5831,Z2655,Z2655⟩,⟨Z3352,(R Z6864 u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z6904 u85 85),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4368,(R (R Z7552 u46 46) u110 110),(R u27 Z941 27)⟩,⟨(R u80 Z1640 80),(R Z5195 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2687,(R Z5870 u120 120),Z2687,Z2687⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3633,(R Z7018 u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1151,(R Z4606 u120 120),(R Z7668 u108 108),Z1151⟩,⟨(R u101 Z1899 101),(R Z5379 u84 84),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2868,(R (R Z6270 u46 46) u110 110),Z2868,Z2868⟩⟩,⟨⟨Z510,Z3854,Z7176,Z510⟩,⟨Z1358,Z4964,(R (R Z7783 u46 46) u110 110),Z1358⟩,⟨Z2237,Z5485,Z2237,Z2237⟩,⟨Z3089,(R (R Z6578 u46 46) u110 110),Z3089,Z3089⟩⟩,⟨⟨(R Z745 u16 16),(R Z4176 u120 120),(R Z7330 u85 85),(R Z745 u16 16)⟩,⟨Z1513,Z5106,Z1513,Z1513⟩,⟨Z2551,(R Z5734 u120 120),Z2551,Z2551⟩,⟨Z3268,(R (R Z6773 u46 46) u110 110),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z6948,(R u1 Z37 1)⟩,⟨Z1013,Z4432,(R Z7584 u85 85),Z1013⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5221,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z6005 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z300,Z3668,Z7036,Z300⟩,⟨(R Z1198 u85 85),Z4666,(R (R Z7690 u98 98) u108 108),(R Z1198 u85 85)⟩,⟨(R u37 Z1973 37),(R Z5405 u84 84),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),(R Z6404 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z574,Z3881,(R (R Z7217 u85 85) u98 98),Z574⟩,⟨(R u91 Z1390 91),Z5026,(R Z7827 u108 108),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z5507,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),(R (R Z6660 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z770,Z4212,(R Z7363 u108 108),Z770⟩,⟨Z1534,Z5131,Z1534,Z1534⟩,⟨(R Z2590 u98 98),Z5760,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3284,(R Z6815 u85 85),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z6971,Z88⟩,⟨Z1101,Z4484,(R (R Z7614 u85 85) u108 108),Z1101⟩,⟨(R Z1812 u103 103),(R Z5324 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2786,(R (R Z6078 u46 46) u110 110),Z2786,Z2786⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3776,Z7094,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u8 Z1220 8),Z4700,Z7723,(R u8 Z1220 8)⟩,⟨Z2112,Z5429,Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R Z6454 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z637,Z4088,(R Z7248 u98 98),Z637⟩,⟨(R u91 Z1423 91),Z5059,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2408,Z5615,Z2408,Z2408⟩,⟨Z3188,Z6712,Z3188,Z3188⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z4272 u84 84),(R Z7489 u85 85),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1550,Z5154,Z1550,Z1550⟩,⟨Z2642,Z5804,Z2642,Z2642⟩,⟨(R Z3315 u120 120),Z6836,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z3593,Z6991,Z139⟩,⟨Z1133,Z4536,(R Z7632 u85 85),Z1133⟩,⟨(R u104 Z1850 104),(R Z5357 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2829,Z6162,Z2829,Z2829⟩⟩,⟨⟨Z480,Z3820,(R Z7132 u98 98),Z480⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4906,(R (R (R Z7757 u46 46) u98 98) u110 110),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2194,Z5462,Z2194,Z2194⟩,⟨(R u121 Z2982 121),(R Z6536 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z679,Z4138,(R (R Z7279 u46 46) u110 110),Z679⟩,⟨Z1496,(R (R Z5084 u84 84) u120 120),Z1496,Z1496⟩,⟨(R (R (R Z2461 u16 16) u40 40) u46 46),Z5696,(R (R (R Z2461 u16 16) u40 40) u46 46),(R (R (R Z2461 u16 16) u40 40) u46 46)⟩,⟨Z3239,Z6734,Z3239,Z3239⟩⟩,⟨⟨Z908,Z4316,(R Z7512 u98 98),Z908⟩,⟨(R u91 Z1586 91),Z5177,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2659,Z5841,Z2659,Z2659⟩,⟨Z3373,(R (R Z6869 u46 46) u110 110),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z6877,(R u1 Z5 1)⟩,⟨Z926,Z4336,(R (R Z7524 u98 98) u108 108),Z926⟩,⟨(R u91 Z1597 91),(R Z5183 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2664,Z5850,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z160 8),Z3602,(R Z6997 u98 98),(R u8 Z160 8)⟩,⟨Z1138,Z4546,(R Z7647 u98 98),Z1138⟩,⟨(R u37 Z1875 37),(R Z5364 u84 84),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2847,(R (R Z6210 u46 46) u110 110),Z2847,Z2847⟩⟩,⟨⟨Z485,Z3825,(R (R Z7139 u46 46) u110 110),Z485⟩,⟨Z1331,(R Z4937 u84 84),(R Z7763 u98 98),Z1331⟩,⟨Z2222,(R Z5469 u120 120),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6550 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4148,Z7287,(R u80 Z700 80)⟩,⟨Z1502,Z5090,Z1502,Z1502⟩,⟨(R u57 Z2490 57),Z5705,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,(R (R Z6742 u46 46) u110 110),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3433,(R (R Z6911 u46 46) u110 110),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4392,Z7562,(R u91 Z979 91)⟩,⟨(R u80 Z1646 80),(R Z5206 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2699 u84 84) u120 120),Z5962,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3642,(R (R Z7023 u46 46) u110 110),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1173,Z4624,(R (R Z7675 u46 46) u110 110),Z1173⟩,⟨(R u37 Z1911 37),(R Z5387 u84 84),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2881,Z6288,Z2881,Z2881⟩⟩,⟨⟨(R u27 Z531 27),Z3862,Z7187,(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z5002,Z7791,(R u91 Z1378 91)⟩,⟨Z2244,Z5493,Z2244,Z2244⟩,⟨(R Z3101 u108 108),(R Z6636 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z753 80),Z4184,(R Z7343 u98 98),(R u80 Z753 80)⟩,⟨Z1518,Z5113,Z1518,Z1518⟩,⟨Z2560,(R Z5743 u120 120),Z2560,Z2560⟩,⟨Z3273,Z6797,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z6955,(R u1 Z42 1)⟩,⟨Z1063,Z4448,(R (R (R (R Z7591 u46 46) u85 85) u98 98) u110 110),Z1063⟩,⟨Z1735,Z5296,Z1735,Z1735⟩,⟨Z2766,Z6014,Z2766,Z2766⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3726,Z7048,(R (R Z348 u72 72) u103 103)⟩,⟨Z1206,(R Z4680 u120 120),(R (R Z7699 u46 46) u110 110),Z1206⟩,⟨(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120),(R (R Z5412 u84 84) u120 120),(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120)⟩,⟨(R u121 Z2939 121),(R (R Z6422 u85 85) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z593,Z3891,(R Z7225 u85 85),Z593⟩,⟨(R u27 Z1395 27),Z5042,(R (R Z7835 u46 46) u110 110),(R u27 Z1395 27)⟩,⟨Z2382,Z5551,Z2382,Z2382⟩,⟨(R u121 Z3149 121),(R (R Z6668 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4240 u120 120),(R Z7379 u108 108),(R u80 Z809 80)⟩,⟨Z1539,Z5136,Z1539,Z1539⟩,⟨Z2600,(R Z5779 u120 120),Z2600,Z2600⟩,⟨Z3294,(R Z6822 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,Z6977,(R u1 Z101 1)⟩,⟨Z1106,Z4504,(R (R (R Z7619 u46 46) u85 85) u110 110),Z1106⟩,⟨Z1820,(R Z5333 u84 84),Z1820,Z1820⟩,⟨(R Z2801 u120 120),Z6088,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7106 u85 85),(R u65 Z437 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4714 u120 120),(R (R (R Z7735 u46 46) u98 98) u110 110),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5442,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2955 57),Z6484,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z644,(R Z4108 u120 120),(R Z7254 u98 98),Z644⟩,⟨(R Z1446 u84 84),Z5070,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2418,Z5661,Z2418,Z2418⟩,⟨Z3206,(R Z6718 u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z859 65),(R Z4288 u84 84),(R (R (R Z7495 u46 46) u85 85) u110 110),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),(R Z5161 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2648,(R Z5813 u120 120),Z2648,Z2648⟩,⟨Z3325,(R Z6849 u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3392,Z6881,(R u1 Z11 1)⟩,⟨(R Z930 u84 84),Z4348,(R Z7529 u98 98),(R Z930 u84 84)⟩,⟨(R Z1627 u16 16),(R Z5187 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2668,Z5854,Z2668,Z2668⟩⟩,⟨⟨Z182,Z3615,(R Z7002 u108 108),Z182⟩,⟨(R Z1142 u85 85),Z4554,(R Z7651 u98 98),(R Z1142 u85 85)⟩,⟨(R u37 Z1885 37),(R Z5371 u84 84),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6222,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z499,Z3832,(R (R Z7158 u46 46) u110 110),Z499⟩,⟨Z1350,(R Z4947 u84 84),(R Z7767 u98 98),Z1350⟩,⟨Z2229,Z5475,Z2229,Z2229⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6558 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4158,(R Z7313 u108 108),(R u80 Z709 80)⟩,⟨Z1506,Z5095,Z1506,Z1506⟩,⟨(R u121 Z2525 121),Z5716,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,Z6750,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,Z6920,(R u65 Z30 65)⟩,⟨Z1001,(R Z4408 u120 120),(R Z7569 u85 85),Z1001⟩,⟨Z1650,Z5214,Z1650,Z1650⟩,⟨(R u37 Z2712 37),(R Z5978 u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u8 Z262 8),Z3649,Z7027,(R u8 Z262 8)⟩,⟨Z1183,Z4644,Z7680,Z1183⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z5393 u84 84) u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2915 57),(R (R Z6377 u46 46) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z550 91),Z3868,(R Z7208 u108 108),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z5011,(R (R (R Z7818 u46 46) u108 108) u110 110),(R u91 Z1382 91)⟩,⟨Z2249,Z5498,Z2249,Z2249⟩,⟨(R u57 Z3106 57),(R Z6650 u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4192 u84 84),(R Z7353 u98 98),(R u80 Z758 80)⟩,⟨Z1524,Z5117,Z1524,Z1524⟩,⟨Z2571,Z5750,Z2571,Z2571⟩,⟨Z3277,(R Z6806 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R Z6960 u85 85),(R u65 Z62 65)⟩,⟨Z1068,Z4462,(R (R Z7595 u85 85) u98 98),Z1068⟩,⟨Z1773,(R Z5315 u84 84),Z1773,Z1773⟩,⟨Z2774,Z6040,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z354 8),Z3752,(R Z7082 u85 85),(R u8 Z354 8)⟩,⟨Z1210,Z4687,(R Z7715 u108 108),Z1210⟩,⟨(R u57 Z2070 57),(R Z5416 u84 84),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2943 121),(R Z6430 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z605,Z4056,Z7237,Z605⟩,⟨(R u27 Z1399 27),Z5048,(R (R Z7839 u46 46) u110 110),(R u27 Z1399 27)⟩,⟨Z2395,Z5588,Z2395,Z2395⟩,⟨Z3160,Z6678,Z3160,Z3160⟩⟩,⟨⟨(R u80 Z816 80),Z4248,(R (R Z7384 u46 46) u110 110),(R u80 Z816 80)⟩,⟨Z1543,Z5145,Z1543,Z1543⟩,⟨Z2623,(R Z5785 u120 120),Z2623,Z2623⟩,⟨Z3302,Z6827,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z6982 u98 98),(R u65 Z117 65)⟩,⟨Z1110,Z4516,(R Z7623 u85 85),Z1110⟩,⟨Z1827,(R Z5338 u84 84),Z1827,Z1827⟩,⟨(R Z2805 u120 120),Z6096,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z455,Z3810,Z7117,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4722,(R (R (R (R Z7748 u46 46) u98 98) u108 108) u110 110),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2168 u98 98) u110 110),Z5451,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u121 Z2975 121),(R (R Z6510 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z666,Z4120,(R (R Z7259 u46 46) u110 110),Z666⟩,⟨Z1467,(R Z5074 u84 84),Z1467,Z1467⟩,⟨(R Z2430 u103 103),Z5675,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3210 u110 110),Z6722,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z885,(R Z4296 u84 84),(R Z7499 u85 85),Z885⟩,⟨(R u27 Z1565 27),Z5165,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2652,Z5821,Z2652,Z2652⟩,⟨Z3339,Z6853,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,(R (R Z6895 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z934,Z4362,(R Z7547 u108 108),Z934⟩,⟨(R Z1632 u16 16),Z5191,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2675,(R Z5863 u120 120),Z2675,Z2675⟩⟩,⟨⟨(R Z191 u84 84),Z3619,Z7008,(R Z191 u84 84)⟩,⟨(R Z1146 u85 85),Z4592,Z7658,(R Z1146 u85 85)⟩,⟨(R u101 Z1892 101),(R Z5376 u84 84),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2863,(R Z6256 u98 98),Z2863,Z2863⟩⟩,⟨⟨Z507,Z3839,(R (R Z7162 u46 46) u110 110),Z507⟩,⟨Z1355,Z4958,(R Z7779 u108 108),Z1355⟩,⟨Z2233,Z5480,Z2233,Z2233⟩,⟨Z3074,(R Z6568 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z724,Z4164,(R (R Z7325 u85 85) u108 108),Z724⟩,⟨Z1510,Z5100,Z1510,Z1510⟩,⟨Z2541,Z5723,Z2541,Z2541⟩,⟨Z3265,(R (R Z6758 u46 46) u110 110),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z6929,(R u65 Z34 65)⟩,⟨Z1010,Z4422,(R (R Z7578 u85 85) u98 98),Z1010⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5218 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),Z5993,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3663,Z7032,(R Z296 u72 72)⟩,⟨(R Z1195 u85 85),(R Z4660 u120 120),Z7685,(R Z1195 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5401 u84 84),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),Z6390,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3876,Z7212,(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z5023,(R (R (R Z7822 u46 46) u108 108) u110 110),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),(R Z5504 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3124 57),(R (R Z6656 u46 46) u110 110),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z764,Z4206,(R Z7358 u98 98),Z764⟩,⟨Z1530,Z5127,Z1530,Z1530⟩,⟨Z2582,Z5755,Z2582,Z2582⟩,⟨Z3281,(R (R (R Z6812 u46 46) u85 85) u110 110),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R Z6968 u85 85),(R u65 Z67 65)⟩,⟨Z1098,Z4472,(R Z7600 u85 85),Z1098⟩,⟨Z1799,(R Z5321 u84 84),Z1799,Z1799⟩,⟨Z2778,Z6060,Z2778,Z2778⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3762,(R (R Z7089 u46 46) u110 110),(R (R u8 Z376 8) u40 40)⟩,⟨(R u8 Z1217 8),(R Z4694 u120 120),(R (R Z7720 u46 46) u110 110),(R u8 Z1217 8)⟩,⟨(R u121 Z2102 121),Z5424,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R Z6441 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4072,Z7244,Z621⟩,⟨(R u27 Z1403 27),(R Z5053 u120 120),Z7849,(R u27 Z1403 27)⟩,⟨Z2404,Z5597,Z2404,Z2404⟩,⟨(R Z3181 u46 46),Z6702,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z4260 u84 84),Z7388,(R u80 (R Z825 u72 72) 80)⟩,⟨Z1547,Z5151,Z1547,Z1547⟩,⟨Z2632,Z5793,Z2632,Z2632⟩,⟨(R Z3311 u120 120),(R (R Z6833 u46 46) u110 110),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z6988,(R u65 Z127 65)⟩,⟨Z1114,Z4528,(R Z7628 u85 85),Z1114⟩,⟨Z1834,(R Z5350 u84 84),Z1834,Z1834⟩,⟨Z2813,(R (R Z6147 u46 46) u110 110),Z2813,Z2813⟩⟩,⟨⟨Z472,Z3816,Z7127,Z472⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4730,(R (R (R Z7754 u46 46) u98 98) u110 110),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2175,Z5458,Z2175,Z2175⟩,⟨(R u121 Z2979 121),Z6526,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,(R Z4128 u84 84),(R Z7274 u108 108),Z671⟩,⟨Z1483,(R Z5081 u84 84),Z1483,Z1483⟩,⟨Z2435,(R Z5689 u120 120),Z2435,Z2435⟩,⟨Z3232,Z6727,Z3232,Z3232⟩⟩,⟨⟨Z901,(R Z4304 u84 84),(R (R Z7506 u46 46) u110 110),Z901⟩,⟨(R u91 Z1580 91),(R Z5174 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2656,(R Z5832 u120 120),Z2656,Z2656⟩,⟨Z3357,(R Z6865 u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z6905,(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4372,(R (R Z7553 u46 46) u110 110),(R u27 Z945 27)⟩,⟨Z1641,(R Z5197 u84 84),Z1641,Z1641⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z5871 u120 120),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3635,(R Z7019 u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1152,(R Z4608 u120 120),(R Z7670 u108 108),Z1152⟩,⟨(R u101 Z1901 101),(R Z5382 u84 84),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2870,(R (R Z6272 u46 46) u110 110),Z2870,Z2870⟩⟩,⟨⟨Z511,Z3858,(R Z7178 u98 98),Z511⟩,⟨(R u27 Z1363 27),Z4982,(R (R Z7784 u46 46) u110 110),(R u27 Z1363 27)⟩,⟨Z2238,Z5487,Z2238,Z2238⟩,⟨Z3093,Z6588,Z3093,Z3093⟩⟩,⟨⟨(R Z748 u16 16),Z4178,Z7334,(R Z748 u16 16)⟩,⟨Z1514,Z5108,Z1514,Z1514⟩,⟨Z2553,Z5735,Z2553,Z2553⟩,⟨Z3269,Z6778,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z6949 u98 98),(R u1 Z38 1)⟩,⟨Z1014,Z4436,(R Z7585 u85 85),Z1014⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5268,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z6006 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z305 8),Z3670,Z7042,(R u8 Z305 8)⟩,⟨(R Z1200 u85 85),Z4668,(R (R (R Z7691 u46 46) u98 98) u110 110),(R Z1200 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5406 u84 84),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),(R Z6406 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z580,Z3882,(R (R Z7220 u85 85) u108 108),Z580⟩,⟨(R u91 Z1391 91),Z5029,(R Z7829 u108 108),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),Z5515,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),(R (R Z6662 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,Z4220,(R (R Z7364 u46 46) u110 110),Z776⟩,⟨Z1535,Z5132,Z1535,Z1535⟩,⟨(R Z2591 u98 98),(R Z5764 u120 120),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3285,(R Z6816 u85 85),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R Z6972 u98 98),(R u1 Z89 1)⟩,⟨Z1102,Z4490,(R (R Z7615 u85 85) u108 108),Z1102⟩,⟨(R Z1813 u103 103),(R Z5325 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2788,(R (R Z6080 u46 46) u110 110),Z2788,Z2788⟩⟩,⟨⟨Z406,Z3780,(R Z7096 u85 85),Z406⟩,⟨(R u8 Z1221 8),Z4704,Z7726,(R u8 Z1221 8)⟩,⟨Z2117,Z5431,Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R Z6456 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z639,Z4092,(R (R Z7250 u98 98) u108 108),Z639⟩,⟨(R u91 Z1424 91),Z5065,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,(R Z5639 u120 120),Z2411,Z2411⟩,⟨Z3193,Z6713,Z3193,Z3193⟩⟩,⟨⟨Z830,(R Z4276 u84 84),(R Z7490 u85 85),Z830⟩,⟨Z1551,Z5155,Z1551,Z1551⟩,⟨Z2644,Z5805,Z2644,Z2644⟩,⟨(R Z3316 u120 120),Z6838,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R Z6992 u98 98),Z141⟩,⟨Z1134,(R Z4538 u120 120),(R Z7633 u98 98),Z1134⟩,⟨(R u104 Z1851 104),(R Z5358 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2830,Z6178,Z2830,Z2830⟩⟩,⟨⟨Z481,Z3821,(R Z7133 u98 98),Z481⟩,⟨Z1307,Z4911,(R (R (R Z7758 u46 46) u98 98) u110 110),Z1307⟩,⟨(R Z2217 u108 108),Z5463,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2998,(R (R Z6542 u98 98) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z688,Z4140,(R (R Z7280 u46 46) u110 110),Z688⟩,⟨(R Z1498 u85 85),(R Z5085 u84 84),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u104 Z2469 104),(R Z5698 u120 120),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3240,(R Z6735 u85 85),Z3240,Z3240⟩⟩,⟨⟨Z909,Z4320,(R Z7515 u108 108),Z909⟩,⟨(R u91 Z1590 91),Z5178,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2660,Z5845,Z2660,Z2660⟩,⟨Z3375,(R (R Z6870 u46 46) u110 110),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,Z6878,(R u1 Z6 1)⟩,⟨Z927,Z4342,(R (R (R Z7525 u46 46) u98 98) u110 110),Z927⟩,⟨(R u91 Z1598 91),Z5184,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2665,Z5851,Z2665,Z2665⟩⟩,⟨⟨Z161,Z3603,(R Z6998 u98 98),Z161⟩,⟨Z1139,Z4548,(R Z7648 u98 98),Z1139⟩,⟨(R u37 Z1876 37),(R Z5367 u84 84),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2850,(R (R Z6212 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨Z488,Z3828,Z7144,Z488⟩,⟨Z1344,(R Z4941 u84 84),(R Z7764 u98 98),Z1344⟩,⟨Z2224,Z5470,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6552 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z703,Z4152,Z7292,Z703⟩,⟨Z1503,Z5091,Z1503,Z1503⟩,⟨(R u57 Z2493 57),Z5708,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3252,Z6745,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,Z6913,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4398,Z7566,(R u91 Z980 91)⟩,⟨Z1647,Z5211,Z1647,Z1647⟩,⟨Z2700,Z5966,Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3644,(R (R Z7024 u46 46) u110 110),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1180,Z4628,(R (R Z7676 u46 46) u110 110),Z1180⟩,⟨(R u37 Z1912 37),(R Z5388 u84 84),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2883 u40 40),(R Z6362 u98 98),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u91 Z541 91),Z3863,(R Z7202 u85 85),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z5006,Z7792,(R u91 Z1379 91)⟩,⟨Z2245,Z5494,Z2245,Z2245⟩,⟨(R Z3102 u108 108),(R Z6638 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z754 80),Z4186,(R (R Z7347 u46 46) u110 110),(R u80 Z754 80)⟩,⟨Z1519,Z5114,Z1519,Z1519⟩,⟨Z2561,(R Z5747 u120 120),Z2561,Z2561⟩,⟨Z3274,(R (R Z6800 u46 46) u110 110),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z6956,(R u1 Z43 1)⟩,⟨Z1065,Z4452,(R (R Z7592 u85 85) u98 98),Z1065⟩,⟨Z1736,(R Z5299 u120 120),Z1736,Z1736⟩,⟨Z2767,Z6016,Z2767,Z2767⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3729,Z7057,(R (R Z349 u72 72) u103 103)⟩,⟨(R u8 Z1207 8),Z4682,Z7702,(R u8 Z1207 8)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120),(R (R Z5413 u84 84) u120 120),(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120)⟩,⟨(R u121 Z2940 121),(R (R (R Z6425 u46 46) u85 85) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z596 80),Z3951,(R Z7228 u98 98),(R u80 Z596 80)⟩,⟨(R u27 Z1396 27),(R Z5043 u120 120),(R (R Z7836 u46 46) u110 110),(R u27 Z1396 27)⟩,⟨Z2388,Z5552,Z2388,Z2388⟩,⟨(R u121 Z3150 121),(R (R Z6670 u46 46) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4242,(R Z7380 u108 108),(R u80 Z810 80)⟩,⟨Z1540,Z5137,Z1540,Z1540⟩,⟨Z2616,Z5780,Z2616,Z2616⟩,⟨Z3296,(R (R Z6823 u46 46) u110 110),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z6978,(R u1 Z104 1)⟩,⟨Z1107,Z4506,(R (R (R Z7620 u46 46) u85 85) u110 110),Z1107⟩,⟨Z1821,(R Z5334 u84 84),Z1821,Z1821⟩,⟨(R Z2802 u120 120),Z6090,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R Z7111 u108 108),(R u65 Z441 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4716 u120 120),(R Z7736 u98 98),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z5443,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2956 57),(R Z6494 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z647,Z4112,(R Z7255 u98 98),Z647⟩,⟨Z1447,Z5071,Z1447,Z1447⟩,⟨Z2421,(R Z5668 u120 120),Z2421,Z2421⟩,⟨(R Z3207 u110 110),Z6719,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4290 u84 84),(R Z7496 u85 85),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z5162,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2649,Z5814,Z2649,Z2649⟩,⟨Z3326,(R (R Z6850 u46 46) u110 110),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,Z6883,(R u1 Z15 1)⟩,⟨(R Z931 u84 84),(R Z4356 u120 120),(R Z7532 u108 108),(R Z931 u84 84)⟩,⟨Z1628,(R Z5188 u120 120),Z1628,Z1628⟩,⟨Z2670,(R Z5857 u120 120),Z2670,Z2670⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3616,(R (R Z7003 u46 46) u110 110),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1143 u85 85),(R Z4576 u120 120),(R (R Z7654 u46 46) u110 110),(R Z1143 u85 85)⟩,⟨(R u37 Z1888 37),(R Z5372 u84 84),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6224,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z501,Z3833,(R (R Z7159 u46 46) u110 110),Z501⟩,⟨Z1352,(R (R Z4948 u84 84) u120 120),(R (R (R Z7776 u46 46) u108 108) u110 110),Z1352⟩,⟨Z2230,(R Z5477 u120 120),Z2230,Z2230⟩,⟨Z3052,(R Z6560 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z711 80),Z4160,(R (R Z7314 u46 46) u110 110),(R u80 Z711 80)⟩,⟨Z1507,Z5096,Z1507,Z1507⟩,⟨(R u121 Z2529 121),Z5717,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,Z6752,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,Z6921,(R u65 Z31 65)⟩,⟨Z1002,Z4412,(R (R (R Z7572 u46 46) u85 85) u110 110),Z1002⟩,⟨(R u80 Z1651 80),Z5215,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2714 37),Z5984,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z272,Z3651,Z7028,Z272⟩,⟨Z1184,Z4648,Z7681,Z1184⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5394 u84 84),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2916 57),(R (R Z6378 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z554 91),Z3873,(R (R Z7209 u46 46) u110 110),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R Z5017 u120 120),(R (R (R Z7819 u46 46) u108 108) u110 110),(R u91 Z1383 91)⟩,⟨Z2276,(R Z5499 u120 120),Z2276,Z2276⟩,⟨(R u57 Z3112 57),(R (R Z6653 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4196,(R (R Z7355 u98 98) u108 108),(R u80 Z759 80)⟩,⟨Z1527,Z5118,Z1527,Z1527⟩,⟨Z2574,Z5751,Z2574,Z2574⟩,⟨Z3278,(R Z6807 u85 85),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,(R (R Z6961 u85 85) u98 98),(R u65 Z63 65)⟩,⟨Z1095,Z4464,(R (R Z7596 u85 85) u98 98),Z1095⟩,⟨Z1786,(R Z5316 u84 84),Z1786,Z1786⟩,⟨Z2775,(R Z6050 u85 85),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z356 8),Z3754,Z7083,(R u8 Z356 8)⟩,⟨(R u8 Z1211 8),Z4688,(R Z7716 u108 108),(R u8 Z1211 8)⟩,⟨(R u121 Z2093 121),(R Z5417 u84 84),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R Z6432 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4060 u84 84),(R Z7238 u98 98),(R u80 Z608 80)⟩,⟨(R u27 Z1400 27),Z5049,(R (R Z7840 u46 46) u110 110),(R u27 Z1400 27)⟩,⟨Z2398,Z5593,Z2398,Z2398⟩,⟨Z3173,Z6682,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z819 80),Z4250,(R (R Z7385 u46 46) u110 110),(R u80 Z819 80)⟩,⟨Z1544,Z5146,Z1544,Z1544⟩,⟨Z2626,Z5789,Z2626,Z2626⟩,⟨Z3303,(R Z6829 u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z6983,(R u65 Z118 65)⟩,⟨Z1111,Z4520,(R Z7624 u85 85),Z1111⟩,⟨Z1828,(R Z5339 u84 84),Z1828,Z1828⟩,⟨Z2806,(R Z6130 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z459,Z3811,(R (R Z7122 u46 46) u110 110),Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4724,(R (R Z7749 u98 98) u108 108),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z5452,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2976 121),(R (R Z6512 u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z668,Z4122,Z7262,Z668⟩,⟨Z1469,(R Z5077 u84 84),Z1469,Z1469⟩,⟨(R Z2432 u103 103),(R Z5676 u120 120),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3211,(R Z6724 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z894,(R (R Z4298 u84 84) u120 120),(R Z7500 u85 85),Z894⟩,⟨(R u27 Z1566 27),Z5169,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2653,(R Z5824 u120 120),Z2653,Z2653⟩,⟨Z3341,Z6855,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3408,Z6901,(R u65 Z19 65)⟩,⟨(R Z935 u84 84),Z4364,(R Z7549 u108 108),(R Z935 u84 84)⟩,⟨Z1634,Z5192,Z1634,Z1634⟩,⟨Z2676,(R Z5865 u120 120),Z2676,Z2676⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3620,(R (R (R Z7016 u46 46) u108 108) u110 110),(R (R Z192 u72 72) u84 84)⟩,⟨Z1147,Z4596,Z7659,Z1147⟩,⟨(R u101 Z1893 101),(R Z5377 u84 84),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2864,(R Z6266 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z508,Z3840,Z7163,Z508⟩,⟨Z1356,Z4960,(R Z7781 u108 108),Z1356⟩,⟨Z2235,Z5481,Z2235,Z2235⟩,⟨Z3075,(R Z6574 u108 108),Z3075,Z3075⟩⟩,⟨⟨Z739,Z4166,(R (R (R Z7326 u46 46) u85 85) u110 110),Z739⟩,⟨Z1511,Z5101,Z1511,Z1511⟩,⟨Z2544,Z5724,Z2544,Z2544⟩,⟨Z3266,Z6762,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z6931,Z35⟩,⟨Z1011,Z4424,(R (R Z7581 u85 85) u108 108),Z1011⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5219,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),Z5994,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z297 u72 72),Z3665,Z7033,(R Z297 u72 72)⟩,⟨(R Z1196 u85 85),Z4662,Z7686,(R Z1196 u85 85)⟩,⟨(R u37 Z1971 37),(R Z5403 u84 84),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),Z6394,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,Z3879,Z7213,Z560⟩,⟨(R u91 Z1388 91),Z5024,(R Z7824 u108 108),(R u91 Z1388 91)⟩,⟨(R Z2299 u46 46),(R Z5505 u120 120),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u121 Z3132 121),(R (R Z6657 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,Z4208,(R Z7360 u98 98),Z765⟩,⟨Z1531,Z5128,Z1531,Z1531⟩,⟨Z2585,(R Z5757 u120 120),Z2585,Z2585⟩,⟨Z3282,(R Z6813 u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R Z6969 u85 85),(R u65 Z69 65)⟩,⟨Z1099,Z4478,(R Z7602 u85 85),Z1099⟩,⟨Z1801,(R Z5322 u84 84),Z1801,Z1801⟩,⟨Z2779,(R Z6062 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3763,Z7091,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u8 Z1218 8),(R Z4696 u120 120),(R (R Z7721 u46 46) u110 110),(R u8 Z1218 8)⟩,⟨(R u121 Z2106 121),(R Z5427 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),(R Z6442 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z628,Z4076,Z7245,Z628⟩,⟨(R u27 Z1404 27),(R Z5057 u84 84),Z7851,(R u27 Z1404 27)⟩,⟨Z2406,Z5606,Z2406,Z2406⟩,⟨(R Z3182 u46 46),Z6704,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4264 u84 84),Z7392,(R u80 (R Z827 u72 72) 80)⟩,⟨Z1548,Z5152,Z1548,Z1548⟩,⟨Z2639,Z5799,Z2639,Z2639⟩,⟨(R Z3312 u120 120),Z6834,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z6989,(R u65 Z129 65)⟩,⟨Z1115,Z4530,(R Z7629 u85 85),Z1115⟩,⟨Z1838,(R Z5354 u84 84),Z1838,Z1838⟩,⟨Z2815,(R (R Z6148 u46 46) u110 110),Z2815,Z2815⟩⟩,⟨⟨Z475,Z3817,(R Z7128 u98 98),Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4732,(R (R (R Z7755 u46 46) u98 98) u110 110),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2179,(R Z5460 u120 120),Z2179,Z2179⟩,⟨(R u121 Z2980 121),Z6528,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z676,Z4132,(R Z7275 u108 108),Z676⟩,⟨(R Z1494 u85 85),(R Z5082 u84 84),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2441,Z5691,Z2441,Z2441⟩,⟨Z3233,Z6728,Z3233,Z3233⟩⟩,⟨⟨Z904,(R Z4308 u84 84),Z7507,Z904⟩,⟨(R u91 Z1584 91),Z5175,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2657,(R Z5834 u120 120),Z2657,Z2657⟩,⟨Z3359,(R Z6866 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z6906,(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4376,(R (R Z7554 u46 46) u110 110),(R u27 Z954 27)⟩,⟨(R u80 Z1642 80),(R Z5199 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2696 u84 84) u120 120),Z5872,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3637,(R Z7020 u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1158,Z4612,(R Z7671 u108 108),Z1158⟩,⟨(R u101 Z1903 101),(R Z5383 u84 84),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2872,Z6276,Z2872,Z2872⟩⟩,⟨⟨(R u27 Z518 27),Z3859,(R Z7181 u108 108),(R u27 Z518 27)⟩,⟨(R u27 Z1364 27),Z4985,(R (R Z7785 u46 46) u110 110),(R u27 Z1364 27)⟩,⟨Z2239,Z5488,Z2239,Z2239⟩,⟨Z3096,Z6594,Z3096,Z3096⟩⟩,⟨⟨(R Z749 u16 16),Z4179,(R (R Z7337 u46 46) u110 110),(R Z749 u16 16)⟩,⟨Z1515,Z5109,Z1515,Z1515⟩,⟨Z2554,Z5736,Z2554,Z2554⟩,⟨Z3270,(R Z6793 u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z6950,(R u1 Z39 1)⟩,⟨Z1015,Z4440,(R Z7586 u85 85),Z1015⟩,⟨Z1726,Z5277,Z1726,Z1726⟩,⟨(R Z2748 u85 85),(R (R Z6007 u46 46) u110 110),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u8 Z308 8),Z3672,Z7044,(R u8 Z308 8)⟩,⟨Z1201,Z4672,(R Z7693 u98 98),Z1201⟩,⟨(R u104 Z2048 104),(R (R Z5408 u84 84) u120 120),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2936 121),(R Z6408 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z586 u16 16),Z3883,(R (R (R Z7221 u46 46) u85 85) u110 110),(R Z586 u16 16)⟩,⟨(R u91 Z1392 91),(R Z5032 u120 120),(R Z7830 u108 108),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z5523,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),(R (R Z6664 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4230,Z7367,(R u80 Z804 80)⟩,⟨Z1536,Z5133,Z1536,Z1536⟩,⟨(R Z2592 u98 98),Z5774,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3289,(R Z6817 u85 85),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z6973,(R u1 Z92 1)⟩,⟨Z1103,(R Z4498 u120 120),(R (R Z7616 u85 85) u108 108),Z1103⟩,⟨(R Z1814 u103 103),(R Z5328 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2796,Z6082,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z411 1),Z3784,(R (R (R Z7101 u46 46) u85 85) u110 110),(R u1 Z411 1)⟩,⟨Z1229,Z4708,Z7727,Z1229⟩,⟨Z2119,Z5432,Z2119,Z2119⟩,⟨(R u57 Z2952 57),(R (R Z6469 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z640,Z4096,(R (R (R Z7251 u46 46) u98 98) u110 110),Z640⟩,⟨(R u91 Z1426 91),Z5066,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2412,Z5641,Z2412,Z2412⟩,⟨Z3199,Z6714,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z836 1),(R Z4278 u84 84),(R (R Z7491 u85 85) u98 98),(R u1 Z836 1)⟩,⟨Z1552,Z5158,Z1552,Z1552⟩,⟨Z2645,Z5806,Z2645,Z2645⟩,⟨Z3317,(R (R Z6841 u98 98) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z149,Z3596,(R (R Z6994 u98 98) u108 108),Z149⟩,⟨Z1135,(R Z4540 u120 120),(R (R Z7637 u46 46) u110 110),Z1135⟩,⟨Z1854,(R (R Z5359 u84 84) u120 120),Z1854,Z1854⟩,⟨Z2831,(R Z6194 u98 98),Z2831,Z2831⟩⟩,⟨⟨Z482,Z3822,(R Z7134 u98 98),Z482⟩,⟨Z1324,Z4924,(R Z7759 u98 98),Z1324⟩,⟨(R Z2219 u108 108),Z5464,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6544 u98 98) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4142,(R (R Z7281 u46 46) u110 110),(R (R Z697 u16 16) u46 46)⟩,⟨(R Z1499 u85 85),(R Z5086 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5699,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3245,Z6736,Z3245,Z3245⟩⟩,⟨⟨Z914,Z4324,(R (R Z7516 u46 46) u110 110),Z914⟩,⟨(R u91 Z1591 91),(R Z5179 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2661,(R Z5847 u120 120),Z2661,Z2661⟩,⟨Z3376,(R (R Z6871 u46 46) u110 110),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,Z6879,(R u1 Z9 1)⟩,⟨Z928,Z4344,(R Z7526 u98 98),Z928⟩,⟨Z1606,Z5185,Z1606,Z1606⟩,⟨Z2666,Z5852,Z2666,Z2666⟩⟩,⟨⟨Z165,Z3613,(R Z6999 u98 98),Z165⟩,⟨Z1140,Z4550,(R Z7649 u98 98),Z1140⟩,⟨(R u37 Z1880 37),(R Z5368 u84 84),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6214,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z3829,(R (R (R Z7152 u46 46) u108 108) u110 110),Z491⟩,⟨Z1345,(R Z4943 u84 84),(R Z7765 u98 98),Z1345⟩,⟨Z2226,Z5472,Z2226,Z2226⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6554 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z705,Z4154,(R Z7307 u85 85),Z705⟩,⟨Z1504,Z5093,Z1504,Z1504⟩,⟨(R u121 Z2516 121),(R Z5713 u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3258,Z6747,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3441,Z6918,(R u65 Z28 65)⟩,⟨(R u91 Z982 91),Z4400,(R Z7567 u85 85),(R u91 Z982 91)⟩,⟨(R u80 Z1648 80),Z5212,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u37 Z2703 37),Z5974,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z247,Z3645,(R (R Z7025 u46 46) u110 110),Z247⟩,⟨Z1181,(R Z4636 u120 120),(R (R Z7677 u46 46) u110 110),Z1181⟩,⟨(R u37 Z1915 37),(R Z5390 u84 84),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2884 u40 40),(R Z6364 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u91 Z544 91),Z3864,(R Z7205 u98 98),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z5008 u120 120),Z7794,(R u91 Z1380 91)⟩,⟨Z2247,(R Z5495 u120 120),Z2247,Z2247⟩,⟨(R Z3103 u108 108),(R Z6642 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z755 80),Z4188,Z7349,(R u80 Z755 80)⟩,⟨Z1520,Z5115,Z1520,Z1520⟩,⟨Z2563,(R Z5748 u120 120),Z2563,Z2563⟩,⟨Z3275,Z6803,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3508,Z6957,(R u1 Z44 1)⟩,⟨Z1066,(R Z4456 u120 120),(R (R Z7593 u85 85) u98 98),Z1066⟩,⟨Z1737,(R Z5307 u120 120),Z1737,Z1737⟩,⟨Z2768,Z6018,Z2768,Z2768⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3739,(R Z7058 u98 98),(R (R Z350 u72 72) u103 103)⟩,⟨Z1208,Z4684,(R (R (R Z7712 u46 46) u108 108) u110 110),Z1208⟩,⟨(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R Z5414 u84 84) u120 120),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120)⟩,⟨(R u121 Z2941 121),(R (R (R Z6428 u46 46) u85 85) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4050,(R (R Z7232 u46 46) u110 110),(R u80 Z602 80)⟩,⟨(R u27 Z1397 27),Z5045,(R (R Z7837 u46 46) u110 110),(R u27 Z1397 27)⟩,⟨Z2389,(R Z5555 u120 120),Z2389,Z2389⟩,⟨Z3155,(R (R Z6672 u46 46) u110 110),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z813 80),Z4244,(R Z7381 u108 108),(R u80 Z813 80)⟩,⟨Z1541,Z5139,Z1541,Z1541⟩,⟨Z2618,(R Z5783 u120 120),Z2618,Z2618⟩,⟨Z3297,Z6825,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,Z6979,(R u65 Z115 65)⟩,⟨Z1108,Z4508,(R (R (R Z7621 u46 46) u85 85) u110 110),Z1108⟩,⟨Z1822,(R (R Z5336 u84 84) u120 120),Z1822,Z1822⟩,⟨(R Z2803 u120 120),Z6092,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3799,(R (R Z7112 u46 46) u110 110),(R u65 Z443 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4718 u120 120),(R Z7739 u98 98),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2166 u108 108) u110 110),Z5445,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u121 Z2973 121),(R Z6496 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z651,Z4114,(R Z7256 u98 98),Z651⟩,⟨Z1455,Z5072,Z1455,Z1455⟩,⟨Z2427,Z5670,Z2427,Z2427⟩,⟨(R Z3208 u110 110),Z6720,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4292 u84 84),(R Z7497 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5163,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2650,Z5816,Z2650,Z2650⟩,⟨Z3327,Z6851,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3394,Z6884,(R u1 Z16 1)⟩,⟨(R Z932 u84 84),Z4358,(R (R Z7533 u46 46) u110 110),(R Z932 u84 84)⟩,⟨(R Z1630 u16 16),(R Z5189 u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2672,(R Z5859 u120 120),Z2672,Z2672⟩⟩,⟨⟨(R Z189 u72 72),Z3617,Z7005,(R Z189 u72 72)⟩,⟨(R Z1144 u85 85),Z4580,Z7655,(R Z1144 u85 85)⟩,⟨(R u101 Z1890 101),(R Z5373 u84 84),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2860,Z6230,Z2860,Z2860⟩⟩,⟨⟨Z504,Z3835,(R (R Z7160 u46 46) u110 110),Z504⟩,⟨Z1353,(R Z4949 u84 84),(R Z7777 u108 108),Z1353⟩,⟨Z2231,Z5478,Z2231,Z2231⟩,⟨Z3069,(R Z6562 u98 98),Z3069,Z3069⟩⟩,⟨⟨Z714,Z4162,(R (R Z7322 u85 85) u98 98),Z714⟩,⟨Z1508,(R Z5098 u120 120),Z1508,Z1508⟩,⟨(R u121 Z2532 121),(R Z5721 u120 120),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3263,Z6753,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,(R Z6922 u98 98),(R u65 Z32 65)⟩,⟨Z1005,Z4416,(R Z7574 u85 85),Z1005⟩,⟨(R u80 Z1652 80),Z5216,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u37 Z2716 37),Z5986,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z294 u72 72),Z3658,Z7030,(R Z294 u72 72)⟩,⟨Z1193,Z4650,Z7682,Z1193⟩,⟨(R u101 Z1941 101),(R Z5397 u84 84),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R (R Z6380 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z555 91),Z3874,Z7210,(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z5021,(R (R (R Z7820 u46 46) u108 108) u110 110),(R u91 Z1384 91)⟩,⟨(R u37 Z2287 37),Z5500,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3117 57),(R (R Z6654 u46 46) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4198,(R (R (R Z7356 u46 46) u98 98) u110 110),(R u80 Z760 80)⟩,⟨Z1528,Z5119,Z1528,Z1528⟩,⟨Z2578,Z5752,Z2578,Z2578⟩,⟨Z3279,(R Z6809 u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3515,(R (R (R Z6965 u46 46) u85 85) u110 110),(R u65 Z64 65)⟩,⟨Z1096,Z4468,(R (R Z7598 u85 85) u108 108),Z1096⟩,⟨Z1787,(R Z5317 u84 84),Z1787,Z1787⟩,⟨Z2776,(R Z6052 u85 85),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z359 8),Z3756,Z7084,(R u8 Z359 8)⟩,⟨(R u8 Z1213 8),Z4690,(R (R Z7718 u46 46) u110 110),(R u8 Z1213 8)⟩,⟨(R u121 Z2096 121),Z5420,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),(R Z6434 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4064,(R (R Z7242 u46 46) u110 110),(R Z615 u108 108)⟩,⟨(R u27 Z1401 27),(R Z5051 u120 120),(R (R Z7841 u46 46) u110 110),(R u27 Z1401 27)⟩,⟨Z2401,(R Z5594 u120 120),Z2401,Z2401⟩,⟨(R Z3179 u46 46),Z6690,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u80 Z822 80),Z4252,(R (R Z7386 u46 46) u110 110),(R u80 Z822 80)⟩,⟨Z1545,Z5147,Z1545,Z1545⟩,⟨Z2627,Z5790,Z2627,Z2627⟩,⟨Z3306,Z6830,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R Z6985 u108 108),(R u65 Z125 65)⟩,⟨Z1112,Z4524,(R Z7625 u85 85),Z1112⟩,⟨Z1832,(R Z5346 u84 84),Z1832,Z1832⟩,⟨Z2808,(R (R Z6145 u46 46) u110 110),Z2808,Z2808⟩⟩,⟨⟨Z465,Z3813,Z7124,Z465⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4726,(R (R Z7751 u98 98) u108 108),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,Z5455,Z2170,Z2170⟩,⟨(R u121 Z2977 121),Z6518,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,Z4124,Z7264,Z669⟩,⟨Z1470,(R Z5078 u84 84),Z1470,Z1470⟩,⟨(R Z2433 u103 103),Z5677,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3219,(R (R Z6725 u46 46) u110 110),Z3219,Z3219⟩⟩,⟨⟨Z896,(R (R Z4300 u84 84) u120 120),Z7501,Z896⟩,⟨(R u27 Z1571 27),Z5171,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2654,(R Z5828 u120 120),Z2654,Z2654⟩,⟨Z3351,(R (R (R Z6863 u46 46) u108 108) u110 110),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3410,Z6903,(R u65 Z20 65)⟩,⟨Z936,Z4366,(R Z7550 u108 108),Z936⟩,⟨(R u80 Z1635 80),(R Z5194 u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2681,(R Z5869 u120 120),Z2681,Z2681⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3632,(R Z7017 u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1148,Z4598,(R (R (R Z7667 u46 46) u108 108) u110 110),Z1148⟩,⟨(R u101 Z1898 101),(R (R Z5378 u84 84) u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2866,(R (R Z6269 u46 46) u110 110),Z2866,Z2866⟩⟩,⟨⟨Z509,Z3841,Z7167,Z509⟩,⟨Z1357,Z4963,(R (R Z7782 u46 46) u110 110),Z1357⟩,⟨Z2236,Z5482,Z2236,Z2236⟩,⟨Z3076,(R (R Z6577 u46 46) u110 110),Z3076,Z3076⟩⟩,⟨⟨Z742,(R Z4174 u120 120),(R Z7328 u85 85),Z742⟩,⟨Z1512,Z5103,Z1512,Z1512⟩,⟨Z2547,Z5731,Z2547,Z2547⟩,⟨Z3267,Z6767,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z6947,(R u1 Z36 1)⟩,⟨Z1012,Z4428,(R (R (R Z7582 u46 46) u85 85) u110 110),Z1012⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5220,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),(R Z6002 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z298,Z3666,Z7034,Z298⟩,⟨(R Z1197 u85 85),Z4664,(R Z7688 u98 98),(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z5404 u84 84) u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),(R Z6402 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,Z3880,(R Z7215 u85 85),Z565⟩,⟨(R u91 Z1389 91),(R Z5025 u120 120),(R Z7826 u108 108),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z5506,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R (R Z6658 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z768,Z4210,(R Z7361 u98 98),Z768⟩,⟨Z1533,Z5129,Z1533,Z1533⟩,⟨(R Z2588 u98 98),Z5758,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,(R Z6814 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3522,(R Z6970 u85 85),(R Z87 u98 98)⟩,⟨Z1100,Z4480,(R (R (R (R Z7612 u46 46) u85 85) u108 108) u110 110),Z1100⟩,⟨Z1811,(R (R Z5323 u84 84) u120 120),Z1811,Z1811⟩,⟨Z2784,(R Z6064 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3775,Z7092,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1219,Z4698,(R (R Z7722 u46 46) u110 110),Z1219⟩,⟨(R u121 Z2109 121),Z5428,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),(R Z6444 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z630,Z4080,Z7246,Z630⟩,⟨(R u91 Z1421 91),Z5058,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2407,Z5609,Z2407,Z2407⟩,⟨(R Z3184 u46 46),Z6710,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4268 u84 84),Z7394,(R u80 (R Z828 u72 72) 80)⟩,⟨Z1549,(R Z5153 u120 120),Z1549,Z1549⟩,⟨Z2641,(R Z5803 u120 120),Z2641,Z2641⟩,⟨(R Z3314 u120 120),Z6835,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z6990,(R u65 Z130 65)⟩,⟨Z1132,Z4532,(R Z7630 u85 85),Z1132⟩,⟨(R Z1843 u40 40),(R Z5356 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2827,Z6154,Z2827,Z2827⟩⟩,⟨⟨Z478,Z3818,(R (R (R Z7131 u46 46) u98 98) u110 110),Z478⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4905 u84 84),(R (R (R Z7756 u46 46) u98 98) u110 110),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2193,Z5461,Z2193,Z2193⟩,⟨(R u121 Z2981 121),(R Z6534 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z677,Z4134,(R (R Z7278 u46 46) u110 110),Z677⟩,⟨(R Z1495 u85 85),(R Z5083 u84 84),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2458 u16 16) u46 46),Z5695,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨Z3234,Z6730,Z3234,Z3234⟩⟩,⟨⟨Z906,(R Z4312 u84 84),Z7509,Z906⟩,⟨(R u91 Z1585 91),Z5176,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2658,(R Z5839 u120 120),Z2658,Z2658⟩,⟨Z3372,(R Z6868 u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z6907 u98 98),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z4380,(R (R Z7555 u46 46) u110 110),(R u91 Z973 91)⟩,⟨Z1643,(R Z5201 u84 84),Z1643,Z1643⟩,⟨(R Z2697 u84 84),(R (R Z5930 u46 46) u110 110),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3639,(R Z7021 u108 108),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1164,Z4616,(R (R Z7673 u46 46) u110 110),Z1164⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5384 u84 84),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2874,Z6280,Z2874,Z2874⟩⟩,⟨⟨(R u27 Z522 27),Z3860,(R (R Z7182 u46 46) u110 110),(R u27 Z522 27)⟩,⟨(R u27 Z1374 27),Z4989,(R (R Z7786 u46 46) u110 110),(R u27 Z1374 27)⟩,⟨Z2242,(R Z5490 u120 120),Z2242,Z2242⟩,⟨(R Z3099 u108 108),(R (R (R Z6630 u46 46) u108 108) u110 110),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z751 80),Z4180,Z7339,(R u80 Z751 80)⟩,⟨Z1516,(R Z5111 u120 120),Z1516,Z1516⟩,⟨Z2557,Z5737,Z2557,Z2557⟩,⟨Z3271,Z6794,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z6953 u46 46) u110 110),(R u1 Z40 1)⟩,⟨Z1044,Z4444,(R (R Z7588 u85 85) u98 98),Z1044⟩,⟨Z1733,Z5282,Z1733,Z1733⟩,⟨Z2753,(R (R Z6008 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨Z326,Z3716,(R Z7046 u108 108),Z326⟩,⟨Z1202,Z4676,(R Z7694 u98 98),Z1202⟩,⟨(R (R u104 (R Z2058 u103 103) 104) u120 120),(R Z5409 u84 84),(R (R u104 (R Z2058 u103 103) 104) u120 120),(R (R u104 (R Z2058 u103 103) 104) u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z6410 u85 85) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z588 u16 16),Z3884,(R Z7223 u85 85),(R Z588 u16 16)⟩,⟨(R u91 Z1393 91),Z5033,(R (R Z7833 u46 46) u110 110),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R Z5538 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),(R (R Z6665 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4232,Z7369,(R u80 Z806 80)⟩,⟨Z1537,(R Z5134 u120 120),Z1537,Z1537⟩,⟨(R Z2593 u98 98),(R Z5775 u120 120),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3291,(R Z6819 u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3539,(R Z6975 u108 108),(R u1 Z99 1)⟩,⟨Z1104,(R Z4500 u120 120),(R (R Z7617 u85 85) u108 108),Z1104⟩,⟨(R Z1817 u103 103),(R Z5329 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2797,Z6084,Z2797,Z2797⟩⟩,⟨⟨Z429,Z3786,(R Z7103 u85 85),Z429⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4710 u120 120),Z7729,(R (R Z1248 u72 72) u84 84)⟩,⟨Z2131,Z5434,Z2131,Z2131⟩,⟨(R u57 Z2953 57),(R (R Z6470 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z642,Z4098,(R Z7252 u98 98),Z642⟩,⟨(R u91 Z1427 91),Z5067,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R Z5648 u120 120),Z2414,Z2414⟩,⟨Z3202,Z6715,Z3202,Z3202⟩⟩,⟨⟨(R u1 Z842 1),(R Z4280 u84 84),(R Z7492 u85 85),(R u1 Z842 1)⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨Z2646,(R Z5811 u120 120),Z2646,Z2646⟩,⟨Z3319,(R (R (R Z6842 u46 46) u98 98) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3598,(R (R (R Z6995 u46 46) u98 98) u110 110),(R u8 Z158 8)⟩,⟨Z1136,Z4542,Z7640,Z1136⟩,⟨(R u104 Z1863 104),(R Z5360 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2832,(R Z6206 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z483,Z3823,(R Z7136 u98 98),Z483⟩,⟨Z1329,Z4925,(R Z7761 u98 98),Z1329⟩,⟨(R Z2220 u108 108),Z5465,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6546 u46 46) u98 98) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4144,(R (R Z7282 u46 46) u110 110),(R u80 Z698 80)⟩,⟨Z1500,Z5088,Z1500,Z1500⟩,⟨(R u80 Z2471 80),(R Z5702 u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3246,Z6737,Z3246,Z3246⟩⟩,⟨⟨Z916,Z4326,Z7519,Z916⟩,⟨(R u91 Z1592 91),Z5180,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,(R Z5848 u120 120),Z2662,Z2662⟩,⟨Z3378,(R (R Z6872 u46 46) u110 110),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38426 ok38426)

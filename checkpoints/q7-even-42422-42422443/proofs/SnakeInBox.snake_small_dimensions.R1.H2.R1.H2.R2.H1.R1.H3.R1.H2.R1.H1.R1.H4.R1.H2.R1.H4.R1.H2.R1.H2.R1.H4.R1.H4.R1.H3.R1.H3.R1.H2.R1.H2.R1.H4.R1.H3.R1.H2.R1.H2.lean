import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s33265 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 7674701301061115166742) (lf 90117)) (node (lf 11342749859) (lf 6862999539014284247086) (lf 11342749859) (lf 11342749859)) (node (lf 1035937878814244998) (lf 9372062999808240975958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 6493974566855176880140) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1646725) (lf 125353386082309) (lf 6789194540624220913696) (lf 1646725)) (node (lf 12685025421) (lf 8043618184630142189620) (lf 12685025421) (lf 12685025421)) (node (lf 62127843418129) (lf 140752723214348) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 6936651389728249266190) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 1116994970222804997) (lf 6789194543922755797030) (lf 1204243)) (node (lf 103916265447589) (lf 918836586081779770) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900403601495359512) (lf 1022408385615937568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956283577) (lf 1153049057485979662) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 120409073868947) (lf 1144031962022789206) (lf 7674728343549600366652) (lf 120409073868947)) (node (lf 16980091067) (lf 8486511192379956658252) (lf 16980091067) (lf 16980091067)) (node (lf 123709622460577) (lf 140754334236734) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 7969930269934786052116) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204357) (lf 3277149) (lf 140747555438614) (lf 1204357)) (node (lf 11745419427) (lf 8486340039101441851438) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 9372063002007264231514) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 7231916387398939181068) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 95666438012974) (lf 1153022670414479392) (lf 10403045515)) (node (lf 34637904994343) (lf 9298077846437966217268) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151171) (lf 124804099964942) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 6493974567954688507918) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1026932874287022156) (lf 7010591507102250238000) (lf 1220629)) (node (lf 12416508055) (lf 8265123232001670463546) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930329) (lf 1022418281489170468) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072827) (lf 6125039689778361270292) (lf 2072827) (lf 2072827))) (node (node (lf 103364831690892) (lf 1026943869403299936) (lf 8560181070686570725444) (lf 103364831690892)) (node (lf 12819325103) (lf 9372062994310682837068) (lf 12819325103) (lf 12819325103)) (node (lf 64328477483045) (lf 140754334384208) (lf 64328477483045) (lf 64328477483045)) (node (lf 3211543) (lf 1153006177068728342) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3285391) (lf 8560081968405024210970) (lf 303109)) (node (lf 11342766245) (lf 1135002771931119662) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 9298194966416557129828) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 855760901188861964) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758505101) (lf 98965106835508) (lf 8560181050895361425440) (lf 13758505101)) (node (lf 1450033) (lf 8265123228703135580212) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 1022431474555158548) (lf 14564237461) (lf 14564237461)) (node (lf 2072821) (lf 8560036925811680657422) (lf 2072821) (lf 2072821))) (node (node (lf 14429642899) (lf 117656670355534) (lf 882802290162434096) (lf 14429642899)) (node (lf 8120639541) (lf 9371981919621785370682) (lf 8120639541) (lf 8120639541)) (node (lf 6510305367) (lf 124805710577702) (lf 6510305367) (lf 6510305367)) (node (lf 14093884496544902529086) (lf 738671708923527188) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079631) (lf 125353251962980) (lf 1153049061915164752) (lf 4228079631)) (node (lf 1441185969646010400) (lf 1144034160575987790) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 108203214782563847118798918) (lf 7969633027961332547596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 7010501420816051503126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335879) (lf 3219847) (lf 6789140497428692369440) (lf 335879)) (node (lf 1400995) (lf 8486529190285791756334) (lf 1400995) (lf 1400995)) (node (lf 8707800064226900869260) (lf 1022395190134030348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 6051198666989325418510) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 1116991671687872519) (lf 828752497564123172) (lf 3288473613)) (node (lf 1466531) (lf 9371972909123995729972) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 124804636835862) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 7674701296663068655630) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 138547525812302) (lf 8560145035292481929272) (lf 14563877015)) (node (lf 105016045559963) (lf 8043744298613848326220) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523538511) (lf 936849884207251512) (lf 8523538511) (lf 8523538511)) (node (lf 141304291852512) (lf 7674674278363839266836) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 123156108083344) (lf 136348368306288) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758931139) (lf 139646433361998) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243881) (lf 6051207673089068548108) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473729) (lf 7674638250666331865110) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3260753) (lf 882787996511272982) (lf 90119)) (node (lf 15369314469) (lf 8264952088618760306734) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 1008926170815397978) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 7674566187574735667212) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1384601) (lf 810743599364210734) (lf 7305703374689027883040) (lf 1384601)) (node (lf 15906349221) (lf 837768494254080052) (lf 15906349221) (lf 15906349221)) (node (lf 101553901350691461298454544) (lf 1022405085873045518) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 7674521152677973508110) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 828753597075750950) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 963872580610670650) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384969) (lf 1022421579755667488) (lf 14564384969) (lf 14564384969)) (node (lf 141303956054201) (lf 6493929535256949604372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805797005) (lf 1026940568519524357) (lf 7969930291925018607676) (lf 10805797005)) (node (lf 16980091061) (lf 9371954907919625748556) (lf 16980091061) (lf 16980091061)) (node (lf 123709555343520) (lf 1044959921273897028) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293453) (lf 8560262109091584475156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3375461) (lf 6789122479731647971354) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9371783754641110941742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9298185957018279116896) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 792710506405560332) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 1116988373152940039) (lf 8560136014899087638560) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1008905279020580916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794259) (lf 1022399588717477908) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 7231844330904412749838) (lf 2007157) (lf 2007157))) (node (node (lf 1243022085866012676) (lf 112159112429644) (lf 8560118009296671146032) (lf 1243022085866012676)) (node (lf 12013854871) (lf 9298140900131284402234) (lf 12013854871) (lf 12013854871)) (node (lf 104576584816600607743361050) (lf 936838889090973732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072701) (lf 7010483405318030360596) (lf 2072701) (lf 2072701))) (node (node (lf 2214813711) (lf 123152819290119) (lf 1153049061109858372) (lf 2214813711)) (node (lf 139650796044462) (lf 1026938369496236110) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598382910851810972958756) (lf 127558583386204) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227941) (lf 6789122477532624715798) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3457393) (lf 8560117997202043240474) (lf 1351813)) (node (lf 11879653541) (lf 963865985285799982) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 9298276031209849946212) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 7674737324360576057356) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 981883683873701940) (lf 8560226086891635212320) (lf 81605370723237347941498886)) (node (lf 7583703057) (lf 9298140896832749518900) (lf 7583703057) (lf 7583703057)) (node (lf 118761350267028) (lf 140752723279892) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007221) (lf 7674638246268285353998) (lf 2007221) (lf 2007221))) (node (node (lf 2214797335) (lf 123154228576334) (lf 1153030368069730352) (lf 2214797335)) (node (lf 12416622745) (lf 9298276008120105762874) (lf 12416622745) (lf 12416622745)) (node (lf 6510272591) (lf 1022420481317765168) (lf 6510272591) (lf 6510272591)) (node (lf 9445881521099734106302) (lf 6789194534027151147028) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 188431) (lf 1135032459349426276) (lf 188431) (lf 188431)) (node (lf 13356277955) (lf 1117015860944044110) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 5903624713299868942348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522869) (lf 6494001593950499291158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335889) (lf 3441021) (lf 7305649331493499338784) (lf 335889)) (node (lf 12550791339) (lf 9371972905825460846638) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 1022405085738827788) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 7010429358823966933006) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 1135006071204577332) (lf 7674728330355460833316) (lf 5436219409)) (node (lf 1482805) (lf 9371981916323250487348) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1022407285701640218) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023639) (lf 7674728318260832927758) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 981902375437156438) (lf 882806688208945208) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 963882477960216652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 140752723574840) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 7674692292762348781588) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 138547525812336) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 981902374027870294) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227497) (lf 7674521151578461880332) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195205) (lf 1153018271696814102) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 8560181045397803286550) (lf 155659)) (node (lf 10846892702916925472774) (lf 9150395804158429397038) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028807) (lf 8486529214475047567450) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 6789140486433576091660) (lf 1007725) (lf 1007725))) (node (node (lf 1138699) (lf 95662746484741) (lf 1153018272367902752) (lf 1138699)) (node (lf 1062946280492531852) (lf 918833285265195060) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 123159329734856) (lf 1022418280012775438) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007267) (lf 5903651735997144842254) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 963882476215304197) (lf 1153025969352065062) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 102262098214970) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 1022435873407041568) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812229816) (lf 7674521155976508391444) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684845197) (lf 119855693824090) (lf 1153040264479834172) (lf 12684845197)) (node (lf 516155) (lf 9298185946023162839116) (lf 516155) (lf 516155)) (node (lf 827491) (lf 124807858061382) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 5903651740395191353366) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1153009475872096282) (lf 1335435)) (node (lf 3825541159) (lf 918829989012013102) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 9371981940512506298464) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7305739392490930634764) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 1144009971790233646) (lf 1153025968949411872) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 1135006070466002996) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 1022408384810631188) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 8560009904213916385294) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220755) (lf 1117004865827602439) (lf 8560136023695180660784) (lf 1220755)) (node (lf 855785096216887446) (lf 9150593969139103825978) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1126020317460381850) (lf 140752723410980) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050138345532) (lf 720657310414012436) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228128791) (lf 1135030260460388448) (lf 1153035867104346182) (lf 4228128791)) (node (lf 4228325425) (lf 1135024762163740750) (lf 4228325425) (lf 4228325425)) (node (lf 128108474179749) (lf 140754334580840) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 7305631311597431685142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3391859) (lf 8560172040397571784730) (lf 188423)) (node (lf 15637815465) (lf 981880383795314734) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 1144040757645934694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2072813) (lf 8560226075896518934540) (lf 2072813) (lf 2072813))) (node (node (lf 95667176464518) (lf 1026919677798285317) (lf 1044923081460252704) (lf 95667176464518)) (node (lf 97318457376912) (lf 1008905280094470196) (lf 97318457376912) (lf 97318457376912)) (node (lf 134154915709076) (lf 1022408384944848918) (lf 134154915709076) (lf 134154915709076)) (node (lf 8523800679) (lf 7231952417295469838350) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 126452897726542) (lf 1153040263674527792) (lf 3825410069)) (node (lf 1116994424494424216) (lf 981896874993238092) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 794703) (lf 124806381666352) (lf 794703) (lf 794703)) (node (lf 141304359002361) (lf 7305703368091958116372) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 270361) (lf 1144039658738401380) (lf 270361) (lf 270361)) (node (lf 8338874188302428700867) (lf 125351842578510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 6936642381429482881036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 7674593214670058078230) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 1153011675298037792) (lf 79791760605869320014184452)) (node (lf 11879669925) (lf 1135002771931398190) (lf 11879669925) (lf 11879669925)) (node (lf 100949364581849158054887438) (lf 1022418279878557708) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129454063665) (lf 8559955861018387841038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 981886979388424197) (lf 8560181053094384680996) (lf 14026940559)) (node (lf 31339638464533) (lf 9298276004821570879540) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1022424877887946778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 8560181040999756775438) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644179) (lf 1026938371710943318) (lf 936849883737489464) (lf 3959644179)) (node (lf 1548349) (lf 8265123241897275113548) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 124807186972732) (lf 6510288977) (lf 6510288977)) (node (lf 3547567) (lf 8560145015501272629268) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 139647037456496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 8486511197877514797142) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 1153003977374351372) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 7969822184643240591382) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 8560226081394077073430) (lf 548883)) (node (lf 11342766243) (lf 7896044228741662457902) (lf 11342766243) (lf 11342766243)) (node (lf 5973352521) (lf 1117012562409291866) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 738667310877016076) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 1035923578652311557) (lf 7305739403486046912544) (lf 9597722763)) (node (lf 1433647) (lf 8412634130898297126964) (lf 1433647) (lf 1433647)) (node (lf 123159329702032) (lf 1022425976594284558) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023635) (lf 8559982882616152113166) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1008918473160097799) (lf 8560262118987189125158) (lf 14161207443)) (node (lf 12416606359) (lf 8486466146488078221370) (lf 12416606359) (lf 12416606359)) (node (lf 15101272217) (lf 140752723378208) (lf 15101272217) (lf 15101272217)) (node (lf 1024123) (lf 6493947549655459119124) (lf 1024123) (lf 1024123))) (node (node (lf 12684796045) (lf 1144034160575987719) (lf 7674737351848366751806) (lf 12684796045)) (node (lf 1040447) (lf 1117004865827897420) (lf 1040447) (lf 1040447)) (node (lf 1892579) (lf 124808529150032) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 7231817313704694988822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3211625) (lf 6789194537325686030362) (lf 1597603)) (node (lf 7046766629) (lf 1008901980485697582) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 9298276029010826690656) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 1153022669072302092) (lf 1663147) (lf 1663147))) (node (node (lf 13758472331) (lf 918833288956182580) (lf 8560172043696106668064) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 963869283820683316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352197) (lf 1022421578950361108) (lf 14564352197) (lf 14564352197)) (node (lf 16712114405) (lf 8560027918612425900046) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147957909) (lf 1135019265344110668) (lf 8560145030894435418160) (lf 12147957909)) (node (lf 1107989974287171734) (lf 9371972912422530613306) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725718605901) (lf 1022425978204897318) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975676) (lf 6789140490831622602772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 516129) (lf 1035953265466703877) (lf 8560262142076933308496) (lf 516129)) (node (lf 4094107681) (lf 1035947767908483150) (lf 4094107681) (lf 4094107681)) (node (lf 9003056068993060733092) (lf 5903597691702104670220) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 1153009475603660822) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3408249) (lf 140747823874074) (lf 1237127)) (node (lf 3959808043) (lf 8486511175887282241582) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1135043453861691504) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 1153049057351761932) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 98963563118597) (lf 7674638258362913259556) (lf 2214731791)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 1153022669206519822) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155865) (lf 136348368306254) (lf 7231970454783723536440) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 112157702864972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 745559) (lf 140754334122032) (lf 745559) (lf 745559)) (node (lf 1157564759124410592) (lf 8560081965106489327636) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 6509830169) (lf 1135033558256893957) (lf 6509830169) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 1117019159478976590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 8559955859918876213260) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 6789194535126662774806) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 98965106622469) (lf 7305658338692754096160) (lf 1646727)) (node (lf 12684976269) (lf 9372080992216517935150) (lf 12684976269) (lf 12684976269)) (node (lf 62128917192783) (lf 1022431474018287628) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 6051207674188580175886) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879587985) (lf 102262098051077) (lf 1153035864822644772) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 7896125300132025040954) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 1044959918455324698) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956299993) (lf 8560226076996030562318) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14698111123) (lf 1117010363385823237) (lf 140749837140024) (lf 14698111123)) (node (lf 8389107765) (lf 9150566957436944203852) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800609) (lf 936853182742134846) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227913) (lf 1153029266679037972) (lf 3227913) (lf 3227913))) (node (node (lf 10773348921001831055364) (lf 1144050653250650119) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007083520195) (lf 1026938370301657174) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835915977) (lf 7674539165976971395084) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260743) (lf 7231970436092025864214) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 8560145016600784257046) (lf 155653)) (node (lf 12148056227) (lf 810743595673223214) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 9372081014206750490710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 6789122472035066576908) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1253521) (lf 126452897726469) (lf 6936768493214165762080) (lf 1253521)) (node (lf 15906349233) (lf 8264979113515059462196) (lf 15906349233) (lf 15906349233)) (node (lf 62128917192777) (lf 1022398488803180558) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 7010438366023221690382) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 1135009369000722437) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 101716973625493) (lf 9150503897146556252218) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 1022413883174158368) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 5682272796012252938260) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120409073868939) (lf 1144031962157006934) (lf 1153029269363392572) (lf 120409073868939)) (node (lf 16980091067) (lf 1008918474234003532) (lf 16980091067) (lf 16980091067)) (node (lf 141302345441441) (lf 1022425980218163268) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195149) (lf 936830092528189460) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335429) (lf 3342685) (lf 1153049058022850582) (lf 1335429)) (node (lf 127005338427555) (lf 837765195719196718) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 9372081016405773746266) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 7305703363693911605260) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 95665028186119) (lf 7231970441589584003104) (lf 11476787339)) (node (lf 26941189316623) (lf 9371864822732938641460) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 1044959917650018318) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 6789122473134578204686) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 1035940071326973957) (lf 7231952435987167510576) (lf 10182836929063844724740)) (node (lf 16577405079) (lf 8486484160886587736122) (lf 16577405079) (lf 16577405079)) (node (lf 9150593986187843141784) (lf 1022420480512458788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089211) (lf 6493974571253223391252) (lf 2089211) (lf 2089211))) (node (node (lf 103364428988556) (lf 1035951066443415559) (lf 8560226106682844512324) (lf 103364428988556)) (node (lf 17114325179) (lf 9372081008709192351820) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 124809066020952) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 6051252714582900473878) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3375473) (lf 1153018271965249562) (lf 565253)) (node (lf 11879653543) (lf 1144009971320078382) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 9371981942711529554020) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 1153025967607234572) (lf 8389501029) (lf 8389501029))) (node (node (lf 1679501) (lf 963869285229969460) (lf 1153030366995988512) (lf 1679501)) (node (lf 3288719377) (lf 8412697181293080428596) (lf 3288719377) (lf 3288719377)) (node (lf 16443449493) (lf 124804502618132) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 1153012773601722382) (lf 16980549813) (lf 16980549813))) (node (node (lf 963853893275631750) (lf 117656804573262) (lf 8560172052492199690288) (lf 963853893275631750)) (node (lf 8120639513) (lf 1116994970223247418) (lf 8120639513) (lf 8120639513)) (node (lf 6510305359) (lf 1044959919260631078) (lf 6510305359) (lf 6510305359)) (node (lf 141304358953151) (lf 8560027921910960783380) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 221199) (lf 125351842578439) (lf 140751984623704) (lf 221199)) (node (lf 1441185969645944864) (lf 1026943867054456910) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 108203214782563847118798886) (lf 639588119074684940) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 7674584207470803320854) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335877) (lf 3375485) (lf 6936714450018637217824) (lf 335877)) (node (lf 1532075) (lf 1026916380069101614) (lf 1532075) (lf 1532075)) (node (lf 1062963875027697804) (lf 1022398488668962828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927727) (lf 6493920524759159963662) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 8560118002699601379364) (lf 5435957261)) (node (lf 1466515) (lf 1035926877858742324) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1044959918186889238) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089207) (lf 8560145012202737745934) (lf 2089207) (lf 2089207))) (node (node (lf 10805780629) (lf 139646433083397) (lf 1153025970560024632) (lf 10805780629)) (node (lf 103916399648923) (lf 8265105227498765598796) (lf 103916399648923) (lf 103916399648923)) (node (lf 712783) (lf 1022431476971077688) (lf 712783) (lf 712783)) (node (lf 141304157634784) (lf 8560117993903508357140) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1335331) (lf 136348502524016) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 1135043453861691470) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 6493929530858903093260) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 7969786155846221561878) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 8560172038198548529174) (lf 155655)) (node (lf 15369412773) (lf 8412526041208705155118) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 9150593986731289870426) (lf 4899528773) (lf 4899528773)) (node (lf 1117020815994978472) (lf 720652912367501324) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1646745) (lf 810743599498428462) (lf 7674638256163890004000) (lf 1646745)) (node (lf 15906349197) (lf 9150422829054728552500) (lf 15906349197) (lf 15906349197)) (node (lf 101553901350691461164236816) (lf 1022407284896333838) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111830139851395718072385586) (lf 675618015605342222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 112155421147141) (lf 8560118003799113007142) (lf 5570256915)) (node (lf 9002857885867424759972) (lf 981886979388588090) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885015) (lf 1022424878290599968) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 6789077440436839301140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12684894363) (lf 1035947767908483077) (lf 936852082760745020) (lf 12684894363)) (node (lf 2072765) (lf 8486529206778466173004) (lf 2072765) (lf 2072765)) (node (lf 140752589619360) (lf 140752723673156) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326221) (lf 1044916484390486036) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3391845) (lf 7010483408616565243930) (lf 1335431)) (node (lf 1384489) (lf 918829986730311726) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9371972933313251541088) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 8560081960708442816524) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 1135002771930857477) (lf 1153024869437767712) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1026919677798498356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 1022401787740766228) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 7305631307199385174030) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022086067363844) (lf 112159246647372) (lf 1153022671488221232) (lf 1243022086067363844)) (node (lf 12819161239) (lf 9371927876426256826426) (lf 12819161239) (lf 12819161239)) (node (lf 137453652033738) (lf 1022431475628900388) (lf 137453652033738) (lf 137453652033738)) (node (lf 14020088513050675347548) (lf 7231844334202947633172) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228128795) (lf 123154362925152) (lf 7969930297422576746566) (lf 4228128795)) (node (lf 4228358201) (lf 1035945568885194830) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076771388835266596) (lf 17181728860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 6936696430122569564182) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1153024869035114522) (lf 1613957)) (node (lf 12416524453) (lf 9150548926545760272430) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 9372063007504822370404) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7969885229540465754124) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387275) (lf 1008905281503756340) (lf 1153035864554209312) (lf 96216999387275)) (node (lf 11216124826914795094032) (lf 9371927873127721943092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134154915823764) (lf 1022401787874983958) (lf 134154915823764) (lf 134154915823764)) (node (lf 8523817079) (lf 8560081961807954444302) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 123154362794062) (lf 936845485690978352) (lf 3825410071)) (node (lf 16711622837) (lf 9372062984415078187066) (lf 16711622837) (lf 16711622837)) (node (lf 8523620439) (lf 1022425978875985968) (lf 8523620439) (lf 8523620439)) (node (lf 1153061709118619838) (lf 6936768486617095995412) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 516119) (lf 1144039658134208517) (lf 516119) (lf 516119)) (node (lf 13624713411) (lf 1135030259721961550) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 6789149499130388987926) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598033) (lf 3473789) (lf 7674584212968361459744) (lf 598033)) (node (lf 11745452171) (lf 1035923579323858990) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1022407284762116108) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 7674512145478718750734) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 1144013269854748677) (lf 8560172045895129923620) (lf 9731956877)) (node (lf 31339638579237) (lf 1116991671688364084) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004270019068102) (lf 1022408385213284378) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2039929) (lf 1153029266276384782) (lf 2039929) (lf 2039929))) (node (node (lf 14563942553) (lf 1008923973201428566) (lf 8560172056890246201400) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 9150548943038434689100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321753) (lf 1022421581634715708) (lf 6510321753) (lf 6510321753)) (node (lf 3293443) (lf 8560136008302017871892) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 139646433361925) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 9150566962934502342742) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738633) (lf 7969669056758351577100) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 6936804516513626652694) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 1153030366324899862) (lf 286731)) (node (lf 88859811084653856798556166) (lf 9297969756748374245422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 1026940569324912730) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 6936714439023520940044) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 95666437734446) (lf 6936804522011184791584) (lf 1006739467)) (node (lf 1062952877965000844) (lf 7896125296833490157620) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1008921229187940496) (lf 1022420479036063758) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007251) (lf 6493947546356924235790) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 963882479369502796) (lf 7674728331454972461094) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1116994970222968890) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043033) (lf 124805307924512) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 675621314140225556) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805747853) (lf 1117012562409111557) (lf 140750105575484) (lf 10805747853)) (node (lf 8523341883) (lf 9371972922318135263308) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 1044959921408114758) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 6493947550754970746902) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3408231) (lf 6789140494130157486106) (lf 1597579)) (node (lf 7046766631) (lf 9371864819434403758126) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1117015860944175200) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 7674674273965792755724) (lf 1859755) (lf 1859755))) (node (node (lf 1207006482449645572) (lf 837768490630152197) (lf 7305793446681575456800) (lf 1207006482449645572)) (node (lf 105015240155279) (lf 1144013269854961716) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1022413882368851988) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 1153009475066789902) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 1117004866834595916) (lf 1153024870511509552) (lf 12147925139)) (node (lf 1107989974287270054) (lf 9298167921729048674362) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1126020317460381850) (lf 1022413883576811558) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852565098911132447113276) (lf 8560009907512451268628) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270359) (lf 1144037459580928096) (lf 8560262136579375169606) (lf 270359)) (node (lf 4228325409) (lf 1144031961552699470) (lf 4228325409) (lf 4228325409)) (node (lf 130307497435301) (lf 5460875833932270125068) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309863) (lf 7674566193072293806102) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3424627) (lf 8560226083593100328986) (lf 319495)) (node (lf 15637881001) (lf 9150566940944269787182) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 9298276032309361573990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 1153035863212032012) (lf 1941709) (lf 1941709))) (node (node (lf 95667109314694) (lf 1026919677798285319) (lf 140748226527264) (lf 95667109314694)) (node (lf 1466419) (lf 9150593965840568942644) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1022413882503069718) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7305739393590442262542) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 8926396494) (lf 140749300269104) (lf 5972893717)) (node (lf 1531963) (lf 1008918473160114252) (lf 1531963) (lf 1531963)) (node (lf 1040481) (lf 1044959919931719728) (lf 1040481) (lf 1040481)) (node (lf 141304359002337) (lf 7674638249566820237332) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6509830169) (lf 126451354222597) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 1117018059967332430) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7305577262904345001996) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 7969741119849947774998) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3408255) (lf 6494001599448057430048) (lf 1187975)) (node (lf 12685025451) (lf 1144009971320356910) (lf 12685025451) (lf 12685025451)) (node (lf 1712209) (lf 1022421578413490188) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 1153002877996924942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 1026922976333217797) (lf 7969930278730879074340) (lf 10805715085)) (node (lf 33538661720085) (lf 9372062981116543303732) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 1022425977399590938) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466033208) (lf 1153030365788028942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959644171) (lf 1035945571099918422) (lf 8560226100085774745656) (lf 3959644171)) (node (lf 4094124085) (lf 8412697194487219961932) (lf 4094124085) (lf 4094124085)) (node (lf 6510288929) (lf 1044959920737026108) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 1153025968144105492) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1135043453861691397) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1008923971792142422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487591464) (lf 6493947545257412608012) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162439) (lf 828744800982728726) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 1153035863883120662) (lf 548899)) (node (lf 11745435815) (lf 8043618181331607306286) (lf 11745435815) (lf 11745435815)) (node (lf 7047094345) (lf 1135026961187209306) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 8560027917512914272268) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 1035923580733145134) (lf 7674674284960909033504) (lf 10403029131)) (node (lf 26941189349415) (lf 8486421107193269551156) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229187940496) (lf 936826794463068174) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 1153006176531857422) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1008918475777507404) (lf 1044926379995136038) (lf 12013756563)) (node (lf 12819308711) (lf 963872582355566650) (lf 12819308711) (lf 12819308711)) (node (lf 16711885001) (lf 140754333990944) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 7674539170375017906196) (lf 1040507) (lf 1040507))) (node (node (lf 846764701211852940) (lf 1144034161180262490) (lf 1153035866567475262) (lf 846764701211852940)) (node (lf 4228341807) (lf 1135019264605814860) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 1044959922079203408) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 7305604289999667413014) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 6936768489915630878746) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1035923578652573742) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 9372063005305799114848) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 7674692288364302270476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 918833285130780679) (lf 1153029267484344352) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 9150548929844295155764) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352149) (lf 1022424877485293588) (lf 14564352149) (lf 14564352149)) (node (lf 2040053) (lf 1153011674090078222) (lf 2040053) (lf 2040053))) (node (node (lf 1482901) (lf 1144026463994478597) (lf 1153025970023153712) (lf 1482901)) (node (lf 1107989973884518550) (lf 1035930176393625658) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 68725987057741) (lf 936839988602601510) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606910140) (lf 6936714443421567451156) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1812127759) (lf 1035953267547095140) (lf 1153040265822011472) (lf 1812127759)) (node (lf 4094042145) (lf 119854284357710) (lf 4094042145) (lf 4094042145)) (node (lf 9003074083391570215076) (lf 6493893502061884063756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 6493992586751244533782) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1153049058291286042) (lf 1368199)) (node (lf 3959775267) (lf 1008901981559586862) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 1144050653250650224) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 5534689832924518449166) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 98964972896308) (lf 8560081973902582349860) (lf 3288473615)) (node (lf 12148170915) (lf 1026919678603984948) (lf 12148170915) (lf 12148170915)) (node (lf 5839052823) (lf 1022425977131155478) (lf 5839052823) (lf 5839052823)) (node (lf 16712130775) (lf 7674692289463813898254) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893333) (lf 136348502523982) (lf 7674692312553558081592) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 1117004865827618892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523571279) (lf 1022420481854636088) (lf 8523571279) (lf 8523571279)) (node (lf 141304291885304) (lf 1153018271562596372) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6509830161) (lf 1135033558995271782) (lf 6509830161) (lf 6509830161)) (node (lf 11953940559313576148996) (lf 1135033558256894030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498665) (lf 1153002877862707212) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 6936768487716607623190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 9060335621) (lf 7674593220167616217120) (lf 1187973)) (node (lf 12685025445) (lf 7527109350565335220276) (lf 12685025445) (lf 12685025445)) (node (lf 62127843434513) (lf 1022435872064864268) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 6124994650483552600078) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027071633) (lf 102263507779642) (lf 1044925280483508260) (lf 14027071633)) (node (lf 93091568025198314593222676) (lf 8043699252721969889338) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691900407449987498056) (lf 140752723329050) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456473) (lf 1153035863346249742) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627467) (lf 1117010364258517078) (lf 1153049060304551992) (lf 12550627467)) (node (lf 12685107381) (lf 9298140910026889052236) (lf 12685107381) (lf 12685107381)) (node (lf 53332555735073) (lf 1022431477373730878) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260681) (lf 7674737328758622568468) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 1144052852273938437) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 1135024762163953750) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 693631314603229196) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342663) (lf 7674692293861860409366) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 1153025968278323222) (lf 286725)) (node (lf 15369281699) (lf 7896017207143898185774) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575462789254) (lf 8412724223781565628506) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1049465172316979368) (lf 7231844329804901122060) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1384593) (lf 9060614149) (lf 7010555469509138186272) (lf 1384593)) (node (lf 15906250893) (lf 8412553066105004310580) (lf 15906250893) (lf 15906250893)) (node (lf 62128917192721) (lf 1022399588314824718) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 7231799294908138962958) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1153018272770555942) (lf 1812111379)) (node (lf 134702591025317) (lf 9298077849736501100602) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900407449987383320) (lf 1022418281220735008) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956185305) (lf 5903633724897170210836) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 981886983751221386) (lf 1008926172224684122) (lf 8560181066288524214332) (lf 981886983751221386)) (node (lf 1548469) (lf 9150593979034708475980) (lf 1548469) (lf 1548469)) (node (lf 141302345375905) (lf 1022431477776384068) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244301) (lf 8560226080294565445652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3318163) (lf 6051252716781923729434) (lf 1597573)) (node (lf 15503515811) (lf 9150422825756193669166) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 8486529217773582450784) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 7674638245168773726220) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 95666572230702) (lf 7674692299359418548256) (lf 13624270987)) (node (lf 34637904994319) (lf 963869282075787316) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107586579) (lf 140752723230734) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 6936696425724523053070) (lf 1728691) (lf 1728691))) (node (node (lf 1243006692703223812) (lf 1035940073541779532) (lf 7674674293757002055728) (lf 1243006692703223812)) (node (lf 12819259559) (lf 981886980865081402) (lf 12819259559) (lf 12819259559)) (node (lf 6241869851) (lf 1022424878559035428) (lf 6241869851) (lf 6241869851)) (node (lf 2056411) (lf 6789122476433113088020) (lf 2056411) (lf 2056411))) (node (node (lf 103364831641740) (lf 1035951068658057312) (lf 1153035866970128452) (lf 103364831641740)) (node (lf 140200551866543) (lf 981902372551442510) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 1044959922616074328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 6125039690877872898070) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3408241) (lf 7231952423892539605018) (lf 1155205)) (node (lf 12416524455) (lf 8043744282121173909550) (lf 12416524455) (lf 12416524455)) (node (lf 981896882577490058) (lf 1135032458745348196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693645) (lf 7674728317161321299980) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 963869285364187188) (lf 7969930276531855818784) (lf 1171471)) (node (lf 7583703087) (lf 981883682330198068) (lf 7583703087) (lf 7583703087)) (node (lf 16443285653) (lf 1044959918052671508) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 7010555459613533536270) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 119855693643854) (lf 1153029268558086192) (lf 1253401)) (node (lf 11511308765289616048152) (lf 1135009369001164858) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523620443) (lf 140752723427366) (lf 8523620443) (lf 8523620443)) (node (lf 141304358887615) (lf 6494001592850987663380) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 516123) (lf 1117018059967332357) (lf 1153049062452035672) (lf 516123)) (node (lf 1597507) (lf 1035951066443415630) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 1152999579327774732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 738672808435154966) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598021) (lf 3391869) (lf 7010501426313609642016) (lf 598021)) (node (lf 1400971) (lf 9150611976940543574062) (lf 1400971) (lf 1400971)) (node (lf 1062962225558880396) (lf 1022399588180606988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 6789068429939049660430) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 1135006070465789957) (lf 1153024869706203172) (lf 3288604689)) (node (lf 12550824099) (lf 9150620987438333214772) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 140752723296278) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1153025967741452302) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 139646903238734) (lf 7305793459875714990136) (lf 12416393365)) (node (lf 105015911276699) (lf 8412679180088710447180) (lf 105015911276699) (lf 105015911276699)) (node (lf 1040471) (lf 124806918537272) (lf 1040471) (lf 1040471)) (node (lf 3162371) (lf 1153022669609173012) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 138546787516421) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1144052852273938510) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642341) (lf 6789077436038792790028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 792716003963699222) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3178841) (lf 7674737329858134196246) (lf 286727)) (node (lf 8412526037914533249156) (lf 8486313017503677579310) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 9298167939321234718810) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 8560009903114404757516) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 837765197262700590) (lf 792721501521838112) (lf 1646761)) (node (lf 846773498378748044) (lf 9297996781644673400884) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 123709085556937) (lf 1022408384407977998) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 8559964868217642598414) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 112159112151116) (lf 1153022670817132582) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1008908577555464250) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1022425977802244128) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 6936651393026784149524) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094669) (lf 1035947770123173978) (lf 8560226102284798001212) (lf 10403094669)) (node (lf 1564735) (lf 1026932872743518284) (lf 1564735) (lf 1564735)) (node (lf 140752589553824) (lf 1022431477910601798) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162383) (lf 140747421220884) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3424613) (lf 7231844337501482516506) (lf 1597575)) (node (lf 2751782949) (lf 7896125293534955274286) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1035951067114553440) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 1153018271025725452) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 1135002772535476270) (lf 7674701306558673305632) (lf 1155085)) (node (lf 105015240155303) (lf 1035926877187457076) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728659) (lf 1022405086275698708) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 7674566188674247294990) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268876947) (lf 1117004865827602437) (lf 7231970450385677025328) (lf 10268876947)) (node (lf 16577454231) (lf 8486511182484352008250) (lf 16577454231) (lf 16577454231)) (node (lf 137453652033690) (lf 124805576359972) (lf 137453652033690) (lf 137453652033690)) (node (lf 14020088513050675347516) (lf 7305631310497920057364) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 270363) (lf 1117015861816655968) (lf 936857580318883910) (lf 270363)) (node (lf 4228358193) (lf 117655261069390) (lf 4228358193) (lf 4228358193)) (node (lf 130307766132933) (lf 17181925468) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309861) (lf 7010483406417541988374) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1153025968546758682) (lf 1105927)) (node (lf 15637749925) (lf 9298122879135705120814) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 9372081021903331885156) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941733) (lf 1153030365653811212) (lf 1941733) (lf 1941733))) (node (node (lf 783705509597364358) (lf 1008905279020367879) (lf 8560262115688654241824) (lf 783705509597364358)) (node (lf 11879702697) (lf 8412724202890844700724) (lf 11879702697) (lf 11879702697)) (node (lf 1098997070428668052) (lf 1022405086409916438) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147495) (lf 1153018271159943182) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 125353251864654) (lf 8560226095687728234544) (lf 5972893719)) (node (lf 16711622825) (lf 9372080998813587701818) (lf 16711622825) (lf 16711622825)) (node (lf 794711) (lf 1022431476434206768) (lf 794711) (lf 794711)) (node (lf 1153061709118554302) (lf 7010555462912068419604) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 516111) (lf 1144039658604183652) (lf 516111) (lf 516111)) (node (lf 13624729795) (lf 1144037459110920270) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 6124985642184786214924) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 7231871356900223533078) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3539325) (lf 738678305993293856) (lf 598041)) (node (lf 12550758563) (lf 9150620984139798331438) (lf 12550758563) (lf 12550758563)) (node (lf 5436465167) (lf 1022408384273760268) (lf 5436465167) (lf 5436465167)) (node (lf 17114718383) (lf 7969660050658608447502) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 1144013270325116980) (lf 1153029267752779812) (lf 10805715087)) (node (lf 33538930286629) (lf 1135006070466281524) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 1022413882771505178) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66527500640313) (lf 7674737325460087685134) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139161) (lf 1008923973335646294) (lf 7674737348549831868472) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 9298122895628379537484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321745) (lf 1022424880169648188) (lf 6510321745) (lf 6510321745)) (node (lf 3416479) (lf 1153024868632461332) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 139646903238768) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 9298140915524447191126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 675616916093714444) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 7231952421693516349462) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3293529) (lf 7969930271034297679894) (lf 548875)) (node (lf 10847144904496058220550) (lf 7527109347266800336942) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286981) (lf 9371972930014716657754) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 7231862344203410636812) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 95666571952174) (lf 7010591498306157215776) (lf 1812045835)) (node (lf 1062952877562298508) (lf 8043699249423435006004) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912656949392) (lf 1022421578547707918) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007219) (lf 7010456380421731205134) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 981896878013235276) (lf 8560226090190170095654) (lf 10403111059)) (node (lf 12819308723) (lf 1135009369000886330) (lf 12819308723) (lf 12819308723)) (node (lf 15101272265) (lf 1044959918857977888) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302006923448) (lf 8559964871516177481748) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684894357) (lf 1135026961925505114) (lf 1153049060572987452) (lf 12684894357)) (node (lf 516143) (lf 1035940071998275660) (lf 516143) (lf 516143)) (node (lf 811075) (lf 140752723689542) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 6789095455934860443670) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3424615) (lf 8560027925209495666714) (lf 1335443)) (node (lf 3288670245) (lf 963865983540903982) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1135030259722092640) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 828739303424589836) (lf 2056395) (lf 2056395))) (node (node (lf 1207006482650996740) (lf 837768495797583924) (lf 7674728328156437577760) (lf 1207006482650996740)) (node (lf 131404458762415) (lf 8043744285419708792884) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 1022418280415428628) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 6789140487533087719438) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 1135019265209892940) (lf 7305766433879904206896) (lf 12147957909)) (node (lf 1107989974287270038) (lf 9371954898024021098554) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332555817037) (lf 1022418281623388198) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606975724) (lf 1153009475469443092) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4228128783) (lf 1144037459110920199) (lf 1153049061244076102) (lf 4228128783)) (node (lf 4228259873) (lf 1008926169741606990) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 5534662810227242549260) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326247) (lf 720658409925640214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3252619) (lf 1153035864151556122) (lf 581639)) (node (lf 8560118009301034123428) (lf 9298140893534214635566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 9372063008604333998182) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 8560262104693537964044) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1035926877187244037) (lf 1153049058693939232) (lf 1187857)) (node (lf 3959857203) (lf 9298167918430513791028) (lf 3959857203) (lf 3959857203)) (node (lf 5973401671) (lf 1022418280549646358) (lf 5973401671) (lf 5973401671)) (node (lf 7986798679) (lf 7674674275065304383502) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 9060614222) (lf 1153049059767681072) (lf 3825475609)) (node (lf 34638710399003) (lf 1026932871938031692) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107619407) (lf 1130531061630828592) (lf 6107619407) (lf 6107619407)) (node (lf 141304358969569) (lf 7969786154746709934100) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 270353) (lf 126451354222599) (lf 270353) (lf 270353)) (node (lf 55530505150531) (lf 1135032458745249870) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 7674512144379207122956) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 747680007689912342) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3441023) (lf 6789149504627947126816) (lf 1253511)) (node (lf 11879669901) (lf 9298276001523035996206) (lf 11879669901) (lf 11879669901)) (node (lf 53331750412365) (lf 1022424876948422668) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 5682272792713718054926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 1035930177802911802) (lf 936838888621211684) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 9372080995515052818484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 1022431474957811738) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496542763149099064) (lf 7969930266636251168782) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6107389979) (lf 117656670568534) (lf 1153035866164822072) (lf 6107389979)) (node (lf 8389107771) (lf 8486484170782192386124) (lf 8389107771) (lf 8389107771)) (node (lf 6510223393) (lf 140752723607612) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761))) (node (node (lf 55528894308389) (lf 1135043454465704056) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 9150593984532266614870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 6789095450437302304780) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 8560117995003019984918) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195229) (lf 8560262110191096102934) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 8264979110216524578862) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 1144034160576168026) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 6789194529629104635916) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 1035923580867362862) (lf 828750298540867616) (lf 11476770955)) (node (lf 34637904994347) (lf 918833287546896436) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 6051252710184853962766) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1026932871938015237) (lf 140748629180454) (lf 14161240211)) (node (lf 12819308695) (lf 9150548933142830039098) (lf 12819308695) (lf 12819308695)) (node (lf 16711884953) (lf 1022408385884373028) (lf 16711884953) (lf 16711884953)) (node (lf 1007707) (lf 8559982885914686996500) (lf 1007707) (lf 1007707))) (node (node (lf 87971266199692) (lf 1026943869269082208) (lf 1153049060707205182) (lf 87971266199692)) (node (lf 69823216705583) (lf 1144026463994773580) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1130531063778312272) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 7674539171474529533974) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3359083) (lf 7231916395095520575514) (lf 106501)) (node (lf 7046832169) (lf 95665028448302) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 9372081019704308629600) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 1153024868095590412) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187981) (lf 918833289090400308) (lf 7674737335355692335136) (lf 1187981)) (node (lf 8781505959783715651726) (lf 9298122882434240004148) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14161584277) (lf 1022425976996937748) (lf 14161584277) (lf 14161584277)) (node (lf 16712114357) (lf 7305658328797149446158) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 1144026463994478599) (lf 7305793455477668479024) (lf 1237015)) (node (lf 1515577) (lf 9150620990736868098106) (lf 1515577) (lf 1515577)) (node (lf 1567305453124927564) (lf 1022431475763118118) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 1139548161054703804) (lf 7231862348601457147924) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4228079639) (lf 1035953267681312868) (lf 1044949469739319376) (lf 4228079639)) (node (lf 3825606689) (lf 1117012562409111630) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 7305550241306580729868) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 6789140491931134230550) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3449251) (lf 6125057710773940551712) (lf 1630343)) (node (lf 3959775243) (lf 9150593962542034059310) (lf 3959775243) (lf 3959775243)) (node (lf 1062963875027697860) (lf 1144052852273938544) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584210991) (lf 5682263785514463297550) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 1116991671687872517) (lf 1153018272636338212) (lf 5435957263)) (node (lf 12148170899) (lf 9150611980239078457396) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1022431474689376278) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040055) (lf 8560136005003482988558) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 138546787237893) (lf 8560136028093227171896) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 1135019264605536332) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 745551) (lf 1022421581366280248) (lf 745551) (lf 745551)) (node (lf 1157564759124410592) (lf 6936804515414115024916) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 15100813465) (lf 1144040758115811430) (lf 15100813465) (lf 15100813465)) (node (lf 11953940561512800755716) (lf 136347495825486) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642343) (lf 5682272791614206427148) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 7010555464011580047382) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253509) (lf 117656804573189) (lf 8560036935707285307424) (lf 1253509)) (node (lf 11879620749) (lf 837768491972378676) (lf 11879620749) (lf 11879620749)) (node (lf 62127843418185) (lf 124803965747212) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 6493929531958414721038) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 102262098051079) (lf 140748494962724) (lf 14027202705)) (node (lf 101716973740197) (lf 8265060181606887161914) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 140754333941786) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905775325369) (lf 1153040261392826382) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111115) (lf 1117010364392734806) (lf 7231979464182001549372) (lf 14698111115)) (node (lf 12685107381) (lf 9371927886321861476428) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 1044959920871243838) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 7969885233938512265236) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927598900822020) (lf 1144052852743716988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044291) (lf 1144031961552912470) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 6051252709085342334988) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440973) (lf 8560136009401529499670) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 7674728322658879438870) (lf 548869)) (node (lf 12148088997) (lf 8043591159733843034158) (lf 12148088997) (lf 12148088997)) (node (lf 1035945575395639430) (lf 8486511200076538052698) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150634525732254580904) (lf 7305631306099873546252) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646737) (lf 136348502523909) (lf 7231916398394055458848) (lf 1646737)) (node (lf 12684927117) (lf 8486340042399976734772) (lf 12684927117) (lf 12684927117)) (node (lf 101553310987325458780586000) (lf 1022401787338113038) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 7305586271203111387150) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 1135009369739460666) (lf 7674674288259443916838) (lf 5570207763)) (node (lf 103915996881045) (lf 9371864826031473524794) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272279) (lf 1022420480244023328) (lf 15101272279) (lf 15101272279)) (node (lf 141303956185273) (lf 6051207677487115059220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805797013) (lf 1008926172358901850) (lf 1153030368875036732) (lf 10805797013)) (node (lf 16980091061) (lf 9298167931624653324364) (lf 16980091061) (lf 16980091061)) (node (lf 140752589619408) (lf 124807723843652) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260685) (lf 1153035863748902932) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3514795) (lf 6493974574551758274586) (lf 1138823)) (node (lf 15503581351) (lf 9297996778346138517550) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 1026943867859796064) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 7969786150348663422988) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 1116988374025961518) (lf 846764697050382368) (lf 11476885643)) (node (lf 34637770711055) (lf 981883680853704756) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761491) (lf 140754333843470) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 7010483402019495477262) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 112157702848517) (lf 828759094633889840) (lf 10182836929063844724740)) (node (lf 12819259543) (lf 9150566947541339553850) (lf 12819259543) (lf 12819259543)) (node (lf 51133398278171) (lf 1022425978070679588) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056379) (lf 6936696429023057936404) (lf 2056379) (lf 2056379))) (node (node (lf 2214813719) (lf 123154228707424) (lf 140750642446404) (lf 2214813719)) (node (lf 17114325167) (lf 1008923970718318670) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 140752723837016) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 6493974572352735019030) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3441009) (lf 7674674281662374150170) (lf 1220741)) (node (lf 15637749927) (lf 8265105211006091182126) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1144039658134306916) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1153029266142167052) (lf 8389501005) (lf 8389501005))) (node (node (lf 5301985295) (lf 981883680853491717) (lf 936836689597956128) (lf 5301985295)) (node (lf 7583703081) (lf 9150566944242804670516) (lf 7583703081) (lf 7583703081)) (node (lf 134154915823812) (lf 1130531059751780372) (lf 134154915823812) (lf 134154915823812)) (node (lf 16443547829) (lf 7305703364793423233038) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910037) (lf 119855827861582) (lf 8560181059691454447664) (lf 1677910037)) (node (lf 12416622761) (lf 1144016568390123578) (lf 12416622761) (lf 12416622761)) (node (lf 794715) (lf 1022418282294476848) (lf 794715) (lf 794715)) (node (lf 1153061709118619886) (lf 7674593213570546450452) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 4228046863) (lf 1117018059967332359) (lf 140753058463836) (lf 4228046863)) (node (lf 4765294659) (lf 123152819290190) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 5534689831825006821388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 8560027923010472411158) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204817) (lf 3416479) (lf 7231862355198526914592) (lf 204817)) (node (lf 11745452195) (lf 9298185929530488422446) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027648652) (lf 1022401787203895308) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449731119) (lf 6936642382528994508814) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 1135006071070359604) (lf 8560145024297365651492) (lf 5436088337)) (node (lf 12550824083) (lf 9298194940028278063156) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1022405086678351898) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 7305793436785970806798) (lf 2023655) (lf 2023655))) (node (node (lf 14563877013) (lf 139647037456462) (lf 7674728341350577111096) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 8486466156383682871372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1040463) (lf 1044959920468590648) (lf 1040463) (lf 1040463)) (node (lf 3227907) (lf 7010609506107596963860) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 138547391594608) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 8265123247394833252438) (lf 13758963909) (lf 13758963909)) (node (lf 62129454227529) (lf 7231799293808627335180) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178821) (lf 8560081966206000955414) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 7969885235038023893014) (lf 548871)) (node (lf 1368103) (lf 810743597954924590) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 9371954915616207143002) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 1153009474932572172) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 8560081971703559094304) (lf 7379454317793767374980)) (node (lf 1062952877965000868) (lf 9371783757939645825076) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 123709085556881) (lf 1022413881966198798) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 1153003977508569102) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 112159246368844) (lf 1153024869840420902) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1035930175722340410) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 1022431475360464928) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445854497302812360888) (lf 7010438369321756573716) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684845205) (lf 119854284357637) (lf 1153035866433257532) (lf 12684845205)) (node (lf 4228341807) (lf 9150611993433217990732) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214162190496) (lf 1022435875957178438) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3211535) (lf 1153049057888632852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3457381) (lf 7674566195271317061658) (lf 1204363)) (node (lf 3288670247) (lf 8265060175009817395246) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 9298194964217533874272) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 7231952416195958210572) (lf 1958059) (lf 1958059))) (node (node (lf 1206973497100812292) (lf 1135002772669693998) (lf 8560145022098342395936) (lf 1206973497100812292)) (node (lf 97318524477583) (lf 1116991671688085556) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 1022407285298987028) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 720654011879129102) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147925139) (lf 1117004866700378188) (lf 7674692308155511570480) (lf 12147925139)) (node (lf 16577257623) (lf 1008908578629353530) (lf 16577257623) (lf 16577257623)) (node (lf 137453651968154) (lf 1044959919126413348) (lf 137453651968154) (lf 137453651968154)) (node (lf 14020088513050675216444) (lf 7674566191972782178324) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2214780943) (lf 1117015861950873696) (lf 8560226107782356140102) (lf 2214780943)) (node (lf 4228358177) (lf 1117010363385823310) (lf 4228358177) (lf 4228358177)) (node (lf 130307766132901) (lf 140753059471464) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 7231844335302459260950) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3539313) (lf 882790195534528538) (lf 122887)) (node (lf 12416589993) (lf 8265123225404600696878) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 1135033558256975974) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 7969930265536739541004) (lf 16980484301) (lf 16980484301))) (node (node (lf 79174434898054) (lf 1008905281637974068) (lf 1153040262600785952) (lf 79174434898054)) (node (lf 11879702673) (lf 8486511179185817124916) (lf 11879702673) (lf 11879702673)) (node (lf 134154513055892) (lf 1022407285433204758) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 6936804512115580141582) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 126450682937349) (lf 1153035865627951152) (lf 2214797333)) (node (lf 16711622809) (lf 963882476215320652) (lf 16711622809) (lf 16711622809)) (node (lf 8523620431) (lf 1022435874480783408) (lf 8523620431) (lf 8523620431)) (node (lf 1148555360443678910) (lf 7231916391796985692180) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 1144039658134208519) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1035953265466703950) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 6493920523659648335884) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 7305658333195195957270) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3359103) (lf 8560027928508030550048) (lf 598057)) (node (lf 12550758539) (lf 9298194936729743179822) (lf 12550758539) (lf 12550758539)) (node (lf 5302181903) (lf 1022413881831981068) (lf 5302181903) (lf 5302181903)) (node (lf 62129722499121) (lf 666610816350584846) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456911) (lf 102263641718842) (lf 7674737337554715590692) (lf 11879456911)) (node (lf 33538930286613) (lf 1144013269855240244) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068054) (lf 1022418280818081818) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 891790797719519246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1026938369496236037) (lf 7969885253729721565240) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9371909871923351961676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321697) (lf 1022431477239513148) (lf 6510321697) (lf 6510321697)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 139646433361927) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 9371927891819419615318) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 8559964867118130970636) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 7674674279463350894614) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 936831192039817238) (lf 286739)) (node (lf 10847144907794660253702) (lf 837765193437495342) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028805) (lf 9371981937213971415130) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 7674584201973245181964) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 1026916381478387758) (lf 7231952427191074488352) (lf 1812062219)) (node (lf 1062952877964951692) (lf 8265060178308352278580) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 123159329734800) (lf 1022424877082640398) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023651) (lf 7231817309306648477710) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1008918475643289676) (lf 1153035864956862502) (lf 12013723795)) (node (lf 12416606375) (lf 1144016568389845050) (lf 12416606375) (lf 12416606375)) (node (lf 16711950553) (lf 1130531060557086752) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 5903651739295679725588) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12684894349) (lf 1144034160575987717) (lf 882809986743828542) (lf 12684894349)) (node (lf 8523341871) (lf 9150621000632472748108) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1022435876628267088) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3457383) (lf 7674593216869081333786) (lf 1597587)) (node (lf 3825541157) (lf 981880382318821422) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1144037459111051360) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 8560117989505461846028) (lf 2056363) (lf 2056363))) (node (node (lf 1155211) (lf 918833285130780677) (lf 882793494069411872) (lf 1155211)) (node (lf 105015105872015) (lf 8265105214304626065460) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569875) (lf 1022420479438716948) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 7674584203072756809742) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253525) (lf 1135019264605519879) (lf 7674701315354766327856) (lf 1253525)) (node (lf 1107986675349635222) (lf 1026922977138868282) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725987057755) (lf 1022424878693253158) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 6493992585651732906004) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270351) (lf 1144037459715145824) (lf 972891874896052304) (lf 270351)) (node (lf 4094107697) (lf 1026940568519524430) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229092) (lf 5682236762817187397644) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359023) (lf 8560009908611962896406) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3375481) (lf 8560262112390119358490) (lf 1171591)) (node (lf 1400875) (lf 9371927869829187059758) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 9372081023002843512934) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 140746884349964) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 1035926879402246196) (lf 6789194542823244169252) (lf 1140973581)) (node (lf 1482931) (lf 9371954894725486215220) (lf 1482931) (lf 1482931)) (node (lf 5973401623) (lf 1022420479572934678) (lf 5973401623) (lf 5973401623)) (node (lf 17114800375) (lf 8560117990604973473806) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959257) (lf 136347495546885) (lf 7010609525898806263864) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 1035940071326990412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523571287) (lf 140752723509296) (lf 8523571287) (lf 8523571287)) (node (lf 141304224751841) (lf 792714904452071444) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 794657) (lf 126452897808486) (lf 794657) (lf 794657)) (node (lf 11953832472922519257092) (lf 126451354222670) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 7969660049559096819724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 1153012774138593302) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384583) (lf 3473791) (lf 6936723457217891975200) (lf 1384583)) (node (lf 12684976293) (lf 9372062977818008420398) (lf 12684976293) (lf 12684976293)) (node (lf 62127843434573) (lf 1022425976460066828) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 5903633721598635327502) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 1035930177937129530) (lf 8560226089090658467876) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 918836583800078394) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 124804905271322) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 936826793993306126) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12550627475) (lf 117656804786262) (lf 1044936275599786040) (lf 12550627475)) (node (lf 68723570860085) (lf 981896876469731404) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800657) (lf 140754334220348) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211529) (lf 8560172037099036901396) (lf 3211529) (lf 3211529))) (node (node (lf 10773132748219717271556) (lf 1144050653250650117) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821732469624815622) (lf 9371954913417183887446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608659625) (lf 7231817308207136849932) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227975) (lf 1153022669743390742) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 1044917583902113814) (lf 1138821)) (node (lf 15503532199) (lf 8412553062806469427246) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 9298276025712291807322) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 6936768482219049484300) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 95665028186117) (lf 8560118000500578123808) (lf 13624254603)) (node (lf 26941189349391) (lf 9150503893848021368884) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 1022435872199081998) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 6125039686479826386958) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1026932874152804428) (lf 1153049059096592422) (lf 7748434236364146507923)) (node (lf 16577454265) (lf 9298122885732774887482) (lf 16577454265) (lf 16577454265)) (node (lf 136904298930377) (lf 1022413883442593828) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007675) (lf 6051252713483388846100) (lf 1007675) (lf 1007675))) (node (node (lf 103364831690900) (lf 1026943867054456839) (lf 7674737355146901635140) (lf 103364831690900)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 140752723771472) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 8559982887014198624278) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3457387) (lf 7674638252865355120666) (lf 172037)) (node (lf 7046897705) (lf 1116988373153202222) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 9150621013826612281444) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 7969849200743446724620) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 98964972617780) (lf 891800693324169248) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 9371909858729212428340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 936830092997951508) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 7674593210272011567118) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777027746147745798) (lf 1144026464598868044) (lf 7674728336952530599984) (lf 10256777027746147745798)) (node (lf 3825639449) (lf 9298194943326812946490) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846489067596) (lf 1022435873809694758) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 2089087) (lf 7674584206371291693076) (lf 2089087) (lf 2089087))) (node (node (lf 221207) (lf 125351842578437) (lf 140751447752784) (lf 221207)) (node (lf 1441185969646010416) (lf 1135026961187029070) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731273252903) (lf 7674485122781442850828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 6936714444521079078934) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204807) (lf 3187075) (lf 6493992592248802672672) (lf 204807)) (node (lf 1433771) (lf 9298167915131978907694) (lf 1433771) (lf 1433771)) (node (lf 936861435992506508) (lf 9372081032898448162936) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735143) (lf 5903624714399380570126) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 1116991672560844852) (lf 7674674287159932289060) (lf 2214731789)) (node (lf 1532083) (lf 9298185932829023305780) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 1022435872735952918) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 1153024868229808142) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 138547391594574) (lf 1153024871048380472) (lf 12416393367)) (node (lf 105016045559987) (lf 1144026463994495052) (lf 105016045559987) (lf 105016045559987)) (node (lf 1040475) (lf 1022425979412856888) (lf 1040475) (lf 1040475)) (node (lf 141304291885280) (lf 7010591491709087449108) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 13490495683) (lf 138546787516494) (lf 13490495683) (lf 13490495683)) (node (lf 62129454243913) (lf 5903633720499123699724) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408193) (lf 7231916392896497319958) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384581) (lf 119855827861509) (lf 1153012774809681952) (lf 1384581)) (node (lf 15906250917) (lf 7896044232040197341236) (lf 15906250917) (lf 15906250917)) (node (lf 62128917192781) (lf 1044959917515800588) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 6789077437138304417806) (lf 958563) (lf 958563))) (node (node (lf 7674638256168252850316) (lf 102263641997370) (lf 1153049058962374692) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 8486421110491804434490) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900407449987498008) (lf 1022407286104293408) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956283625) (lf 140747018567694) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 1144031961552699397) (lf 1153025970828460092) (lf 14698373275)) (node (lf 1548475) (lf 8412724216084984234060) (lf 1548475) (lf 1548475)) (node (lf 141302345441489) (lf 140752723623998) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 8560181044298291658772) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599102173188) (lf 1144052852877934716) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 963880284776317062) (lf 9298276023513268551766) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899561) (lf 6125039685380314759180) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457357) (lf 1153024868766679062) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p33265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec81647738e321dca3a0c7190e814c36023804b26194c3e35886430e5b1c64396527d873249f2872d0e51eda0bc48af530d8a2e1322985c04500920a528ebd1d707811cbe38c872ea3d709648f5524984e618ea401c6bb0e1d1d0639692490e811f3e42588028ee71dcc3e7530990da1dc41df527d8e3249f439644dd89ba1a9a983c2d505e94c1614893038c72119297dc6bd25f54c063dc87d4a5ff3a8c1788e5ea5fb106496952fb808e012416b92fa8f6f21c43db52fb86960c3a97cc5a31b5d4bde1168d42a5a74b4c03852f580e24b4c05a52f3892e1f72978c0470096133a977c4a9099d4bb628b870ca5d701140258464a5d3142c275482f909620ba973c7230e4e0acc1d452e58cbe17023bcc8550ef201c295bc071256e07da971c6b10c861644187830d03e60dc42d3872d25c320b442e8868a5bf057c04742ad855a08a296ed2c310a21c42406c80d0f3f217c3cf52c18a42023a428c16925811a2e43388510d151dee3bd8070a5b7203c3cac8610f294b6629c8b88a5af0b5417b52d580e202bc969c7830eed4b4629c853712354b3e39192cf17ef2fdc2a085430a8a2eca5fbd2d1179a15545fb52d18aae156c5d352cf8e4a1c8c9678c0f17cf2ed42b08be6a59f1c9439192cb259b2fbc2a48bc0a597152c2a78ba4a593016402d833aa58f1ad4429c85d10a61a2a3e1c8670f85204642a88108f1b217c3c652c5900a1e0e4308782a58705ac960c0f9011d4afe1b9820b11d14af607d808ea5770de41ba8a84933b26744d0808ea57301c40fc92b78f4e1dda347c69f0d1e132a3bdc77b024a21043cc524580e2491440952b59022215440347a990aa1ea2959c9cd13a2023a958c16d011d474639091d0a55f12bc1e783fe89a308d40fb44c989921a4c26852ad879e0f2426352ab81f607840458498a5530b9c17286bea54f1c8c36f86690e91494e3929252a54b096c0fb52658e42494a41ec0f903c1187630e867324ca20f2948c0fd011d1f663f287d8906f212c41b486f8c46187c948474190de1f3c38d87410d0a0d5a950c49710c5483633a82c10571186e38f839102ea4a841ac861b24194a8e311861f0c054a861c891d8a53f03bc067529d8c621a84298529b87e2170294cc24f06a14a56215808ea39b10f48e651cf8e4e4a541b691cf05ca0b9c39e5297a48a01c294ac7270c7209b413791caa527093430447cd904a1f32940c50725014a463718746907f20fc30e528f895214aa8fdc17f23f54a36370874690cb1c9c0bf852f0a5a18e4352836e8edb1db4432528b88ee19da8fdc72723f5478639391e08ee71dcc431872ca5130fac22e52878e4e09a41d2866d06ce1a6c3a748198ca62062942c26306fe206606182928a6721c440c41838e4e060c22185330e4e09bc0c1836ca507219443387dea503129c277436b8e4e0daa93fc4ab095a00ea55dcabb0ac62aba279c55d155d13b6279869909d949f692c927b8e361b4432f8740a4f3159c55752778a0e162293ac3a70e9149ce12382410b6d49c62cc859d0451206e3b9883d0c391dbe3b7881a8e7b110c220803a8d7f10fc21d803a87030e0435f864d0e4e1cf2937c59b0b3a00ea3ffc84b0ffd49b633a926b90ca219c4225269a3aa210a933c4a709e149964388842a4c71964930c71b0e81497e2cb86bf0c9216da92ec5970c9a489292dc0c305214966924886e906b217441a525781ea0b4292ac0c30529494e3608734a4a30664265524f82da0d42926c259058a0aa2925c819249321c443147b990961ee2923c0710f964916420877aa4870b8c3538119066949061e484008627012412081e704190c2618486950625044e257852c8223044c08886a6a47f0b641b3523d8dd2050a8e4c6e7239148ee2108494a47348e4840823f211d48e611d823d213d48de91b90cd0836431291bc41d0832432291ac04702ca023a919c5990b8e18ea918c6c9061948ae02e922aa45f090c120828ea45348a485c8413219142ce859840d081642d2859d0bd082642ca916d22d2182102c85c522d8822105c859522b879a0ffa914c41b082e42d2913c41f08421172912c72704c618ea911c22f047a41f2910c05b048a023a90fc18d03223c9a90ec25f0ca610f431d521ba1aa19c486552198b321c8c36f86a6a42f10bc38386088f4f21843d34001802600040fb521582d20782909c0f501ee422a908c0f301f238723f9c85f0fe5483e246808ea41b1a24294520b8e42192435f8736a41310bc047460f8c1e1854345835710a621743e952078a2e162a24bc8710f9d12462488087092d14ce35285328fc71f8c628520585b20c42900c6c12401480e390873ca40319448ffc72107161cf22dac5970b6947f637486a6a3f712a429651f98e4a10f429851f78276067a3f1c54f17ad1dc63b887e2a3eb082c8f9c59707d616ea8f8c72704c60db28f7c72705be0d9a8f3c3590d06479a8f6c8730fa3219c3e851eb85aa0d5a8f4c6510d821cda8f3c35b0c2a1cb28f2c42b0c110dae131836aa3c71c9c0b791e184c60dfc16f836ca3bf1aac323872ca3bb13e436791db8d5e0d0437951d98e3a05d41ad51d78fba4756438886ea3a704ec18651d18d821cf28e7c5310d4a0db28e6c4a90a61472e29884b5096e00ea8e4c5990cd6089c2e84407879a101a301c6e30e9d1806300808d0c05) (ReplayFast.packedGroup 6 0x3b406847a1824e1e543d053d383763a9a9e8c7c505ed4f3e1788e02a79b08e494b53cb8f0e1e621acc2d506e60d629e4c08305a10dbe1d0826906dd20364068500a76b1b749da53c78c8e1cc29e2c11502854cf61a5933ca787098c1bf8366a7832c4423a8b00a77f0b7c35353b58d7a4ed29dec6c90d4d4eee218860aa7730ddc424533d85ae4cf239bc6c30e6d212e371866d10954ede1708228a76b0d2c38853b384be0a4a9d8c25f0c754ebe06f80b4a5db1b5c97653ad8cda0e943a753ab84160c421b4c37d06d148c609d9230a753092416853a78c8e2e0a9d2c6d70e954e8e04c803aa7431b642e8539f84160c229cec20b0b6d0da616c8368a737174c2e651f58d8a47d29ccc0c70cce0aaa9cbc6ab25c54e5631c8292a727021c0f053918d9204ec265538f8996132436283eca71b13042c4538b894e132a9c4c3e1098d4e1e09d81a4a70b0b6418651f186fe47c29c1c2890c754e063ca8774a6ff082c9bec64d0b75473e0bf91cea6f710f49b7537990461f4a9bbc2d90d4d4dd61c8935ca47f098c91f426f84de49fa9b9c43d251d494e947862524a54dc636f86690e8d4dbe32980c308c54db60c384caa6d71f94403536989ee1bba9b3c4a9098d496692c872ca6cb19ac2e5536381e20af29b0c2d506ee4d729afc3c907fd4d76396935ba5420d629acc6690dbe17442e582470c1509ae25384c6819709ac06582bca6af045491e53558fd60f729a9c3d70fe201c29a8c6ad0b49215e4048856a69f0284066534d8d76146c388534b8eda21629a4c2530c094d1e35685d70de14d1628b86bb0e194d0e1348366a6830b541ac533f8142034a92ac64b24a94cf635e830ca67704fc3cf8768a3d71b142da45138db60224289871523d61c4299cc3eb094e141c36284c6a513192c94453378142033a995c66d26371b5c3a35317887a14aa97ac66d25194b96336874ca5c714ec95fc6470e5549d632592748c9f193c93252a59d6606c4747529b84a2181293ac6c524ab0fac2da521f895e14aa8f5c6b90c09479e1288608a3bf03bc06851cb8792100a438c03d25e9219e38c92e28147015c05148618b2e4c6a308c7252395183e308860e90bf1c648f3485d8daa4a6a42dc375257d21562c9932a90a31c9498b484b8e4649d2424c71f23d521062c992e4855b016c156483f849e214241dc0412549134602084d09063194c92a4001846a0002415c189243d0d6e38f835a8b4b16442d245c18b2617020fec04103f907e602081f883f701040fd41f7808207da1ecc04307b10f5e02183d687b7010c1ed40b3807a02ca057c03d015d02c601e80b0816b00f405a413f80a204fa093c03f024d032602780c88427014c109421580a60852108c053042104ae01f812a87bb010c1ee41ff808207fa10bc053042d04a601f8128824b00fc09243f580aa0fd21fbc05507ed0fce02a83f28b87164c2e1482790ce20aa404c87110610076420801c8fdb21043f647ab90821eaa3c3c8410f0d1ef642087bc8ff3210440447f790821fe23b3c8550ecd1fae42a87ea8f6321543d8479790aa1e5a3f2c8550fed1f263f287c89003209c400482d909620fa412c84b1091208e42e885a8f8b21743e2481d90ba20b23edc7db10451fc63ed87f0902f1f6c40b480b8fb6202a3fdc7db0ff51fa6412883a8f7f20943df47b3904a1eca3d6c8250f591ebe430881c8eff21843f4476590be1d923bec85f0f5d01c63bf80708eef1df403847758eee01c23b4c77500e100763b4801c8ed71dac00e47678ece00721abc71f06ad0d6638f835886bb1c7c1ae472b8e321caa399c7190e651cc638c87308e3b1c648ef45298e3a14a22d3c5910b4d16a62c885a88b5716442d5532780ba4c9a991c05726454a7e02b929ea50b194c94252af80ba4aba946c723251948f602c923ca3d31c848f452738b2e49ca920c05d2481044e3928112a47f1c9c91f521381e6484a90bc253242d08a602d822888070174201440180ba10021ffc05d07fd101602e8404880f0174203474b8e461d2a3a4c7230e911d36391874c8e8f1c8c3a3474f8e461d3a301c7230c0514be392852e8a5b1c94296436f8e4e0dba295c7250a5514c63928530a51f1c9494747398e421ce20f8c59d03e10f462cd83d081a7015c06945d18b3217420a1c0590285034602b80d0819b015c06640cf80ae033a2dbc5970b6d16e62cb85b88b9f16642e745cd8b3217322e5c5990b950836024820c87db012c1f643678e4e0d9a1b4c72706d10db6393836c8b77165c2dd473b8e421cea39bc7210e6d1cd63908734a653015c99453218e324c8238dc7190e35473639291cca6270124989529d8e4a4a72938c05b24e11d963b2801ca66b1b5c401511f81ca03a484d40a5877a4352051c0cd0146029431d412380e2048c3ca8776a22f447c3389116a667100c2cd83cf0d4d4cc6353811f265d12c625884b300754cbe3198631015649ba996d0ab22be0ef4899532b8cbe170a994c0f126454c9e1e68400a64b1a4434b870ca647029406753218e3a1c7c594531f8ace15945d8471b8e3a1c6c611531d80ba13b298dc59d0c66083414851119dca0a8c8885315869e4c5298cc6db0d76142c388471784c60dfc0c482928e2b1c543468716a583147c96053178d7612a43535315869a023a989c07700560832988cea91f5e)) (q (ReplayFast.packedGroup 6 0x21762c9885ca98705740a1524ba49614a2a1fc239287d530643588250ce552fe25784eaa97b1b749df54bb8c9a0a4a377c5e50ddd4efe39393bea7ef098413293f6a3e71b148f947bb847a038405782cb0f061eeaa5cc6ef10ae1702a5bc6f1296b208c423530786824c1a345c34105aa1a2c42c86f0a96710ac1f654b18bea1c4aa57c17506b152b697983bea9571c8c37194a985ae1a9aa53c6e70d4d52963a9926484df1a94a3f826f06d947d632991f4a94710f422083eca927524c43b54a1841619341474827904e21129f4d3e910e949561f592550992133c218949f894e148aa4ec5e50b49526e4138858a93305aca4bc0fb03c1507614b829304065072a4ac4a92721524e4128674a9231a64389548f8d660ddc396548d87d6133a9cec64d27391f8e3f18c2ca9170a9c108548985e207daa43c70b0dfa0c842e654858232045c35354838efa1da2a40c16109c6050a9d0c103024d119e30293a10c15117e233862508bd51fe172826d06d951f620583c7024a51541eb547b8f5a1fba109c5bf042551e601c83ed0d8a51de10294758c9a16daa39c0df007a053c09587990f0e4a5c3fdc00901611ed63fd87b48efb1df41088299019951c606f803d00a2040c3bd546f8c4e18e4231546d878e0f5aa35c6690e9d1efe3bb87bf059551961c28350a8bf212c168544d81fa1262a1fc0530082079428982130efa1e943b485e703f1470e1eb90cf8fe21e2a0edc6090112148a060c0c103b60b14425855128c9076e8e181db088e11fc867943f2195433e2b484908e9b03f424d45738106148a0edd1c3018215a40ed874d0aea15cc2b7884b289a433c043808d085a0b448a750cfa19e022404182d122a551368a8943b2375433e29186bb0dae433c8a7933581ee1262867c0f505a20944127870e8e9b15a484880f50e9a432c2b890cf10960b44046808904a2093c99a85228e9b212ca1d41dba38615a4a2681db090a424470790cb01ae3acc3a6943aa89b470c060944d28be075c75981c3039240c47dc81151096050c9e4c089279151a607e9467885a1262a2fd1c30ad21d34a2f8e0f0aea50ec729545f81de1d3416882430492094411591c3016a1e14a2f90d520e241fca23c7a90f620794a23545f81de1d34168824f04a2023406093710ad207642ba8573266a517a3a6c66d05661d32a2fd1e7093210148dd91c12362148c02a841102da45d411f8870a89b470ca2652b981e212628e1c0c126e24ae4a2f932b2386021c07c80ed080a519c23c856d28ca0b148a954679df6453c8d882c508de51962a68a34a38715a48e1946382d60782a30c2d1049e094438a51c3a572470aa2fd2b9238603042b4945982d64e4ca2951c3a8b215c42b691c2a8bb1a3434c84caa8b71b8c3a35459a37615ac8df54578c3e18b423153b18ca64ec2a2ac7f10f39514e0b58522a883054ca00543d8dc61d2a95cc5692555291652285410a9228da522ca450a8628d2060c56901824aaca1e82c505824a34316862f0c3e4bd495c855128820a4c0618a2b237e1cec29d8a40a8830e2c52091bf26de14ec51552b9a87a0b14946862d25ea11e423f936f1455118624b87dd07810306a1e928d0c5e187c97a94530182510423045138082177c2ea92b888c30b1416090cb243611e423f824d24b628aa060d453287a0b1497a937101821184865921b08f215c44498895219e10c4a22808f0a261822230d45328810306a29943d058a4a34316862f0c3e4bd49b89441010e0b04865921b08f211fc3028a2b018211842d88290a8a750f416482c50dc21d2c97a85690922111c0eb9453093203c407b8eb31c1e024c05887810f1a15449fa5453885e108421690d509d6433c2768693095e1c3418e90a10dda294c2a18a3ea8a30234a27c085093151163858608a87b4bd42b49445287650f48a8842d093203eca26c1d721215116a229441289a432c2b690d2a89b4bd42b4944b81f20b44a24c08903c1511e0fc85d5042951168a7856d22a5510e2088778a88315d4a1fc56f237d50f62b4857325564242a1dc0fd093250e604682d0a86f18fc35983790e5950d6373866b044e1732a19c8250fc150c63128639051d1b0e32886c324050ce611b804100a2052c94b433186721a6c198542f84a610c4385860aa85b054c08184d9027d50ae3768344a853079403380690f661f343d68215068a175c0fd5427897212fc35354258ca61192a11c11b0d4d508601b83fea83f040c092541d84ca00eaa0dc6fb0c15506604880aea82f07ac10654158b62182a3c4c06d00d601bc0fb87ad0f361e24a09c127002202baa03c06d00d6004c00b9406a8234fe40fb540f8f321e1c05a540d86460c64353540b86521a9aa04c785015d501e0579405a7960492a01c1e503f150060828124a7ff1e5409253fd80da01bc0fd93f902554fee10a877d0f494fe63d6879aa7ef0b7401d53f5812603229f9c09901d6033a9f8c6a30d2e0cda9f7d26123db47b41ab53ed849208329f5c0f924294a56025929480334a5c03887a30ff604fc00c83f2a7d3208c37853e7a5c216929f2c0db01b2422a9f1c0e701ba3a8279ec03f0086010479e53e184be0aea9efc6e70ba14f760f28214a5cf03bc15992e701454f6e08f803a8557096415551cb883e472a9ecc1e503ed4f5e39382df23f90dbe16f836ea7ab) (ReplayFast.packedGroup 6 0x192c8f94217854e085aad2c0d70161568e3d1813eab430794108559f8086104c94b51c38846023a10bc5bf042d0a5e22591c32aa50a361468627052d55360b5954ca94f00d411482e3294d4ffe28093ff101d567621083feab3705b4abe5599884a100aacbc0ed019d5656a6e820c86471a34191830caaa7038caa95593889a55d604a80b08fcb201c40287e50f0655d420683f2ab23094c047558f82d6563607681e0ab1752140a1558982da4882ac3c327065a1a9aac2c44907ad560e0868142ab030c7c18a86a6aaef1e0c3bf9576aaff12a4296557d84a60d42abdc42d0b02148aabcc4bb09865032abbc44f07ae55d600a80b0aae70154a214021804200a40475571803e009c0474305860a0bf4353556f881a11a4243556d889e02c2ab5c083010e527aab4c42d2acf03ec249556587960fb2ab1c055078e4d4a3d4c06f280e07e43d487ab0f0a1e6405780110249558617e820caabf094c303555d829e500204ec09d013e18eaaadc77900160492aacc5b107d9555e07380dd1d451dee01f877aaaab00fc0a984190ef5554e22580b0aaa305849e2554f894e13d2aa6c04501e6023aaa5c42d0afe126a3fac40b078e0fcc1eb877f0fe955261b9838f1091551e355872c8d870e1c3615545820a0bc40935415885650520fbc1e50f5a07daaa1c053082216fc3bb95418f660852a9fc1052a7b054c09292db09f954ee11681e503f554e6253850b0d7613323fbc7f7252e001c1f95537883e4d7a904c0fd241135ae6ae83b31ad548be91782ad06693526a9a8d49077a356aa9ac3b90776351a6aec3b9075e3572a99c0a124dd54ae319952aaa630d2ca7c552f80b2016c9f85523aa4635ca691c05700e60afc1684d219a4634846ad82f3196954b606c8c9caa570a54a8d8292aa5319c468751ff8ca21a448ff55278896038c05a55258b7e2ab2a91c3b91acd2e5e2ea8b96aa33165c2cc8ad915ba177456d5517877232d26c4d5171b12104c6cd52f7aa324bdc697552185e64f62a8fc7990249542e075950aaa3b0254057551b8b2e16749f654fd81d2036c64e4ae5a9fa2b92691cd23196e0bb46574d2385de0bc46915519847208cc68e4d258086010469255178836105c6c25515808208e420d8053256f079495b5511aa221dd2a89c0df01ce31e2a09c7790eea1e143ca9412aa231e54095550f860653e2a86c04f1919542e04c80ccaa13541c6a9822f1a85541e11e82331a6554162cc8cc5198232cc6588671197a11a42df8bd6aa0702140418350aa030a8c65154ff811602341a848e180f62382a7ec5d515d553ee56d85d715c553e62cb859d281553dea7b8c250bca30b2a7bc5d70bba309a3e0c4970f8133a66778ce905e232aaa7ac5a31a1553ce02a805119b553c634b86a10b32166c20084f0a9df36bc6d386ed1ad153b634b86a30b32167411483a7066953aea75857d0af6368aa75cd990af2365aa74c5970b3a093410654e7849a0a42430c07b010a03dc07e8860a9cb165c2cc934925364d323f4c7e90eed538e21383eca9c317546d75245808e4912a6dc5730931536603887f107b9535e21380f708b6126a4d5c5970b3201e403b86049353359c1de8d529347344c6b283bd1aa126862cb8599134a26842ea89aa933f165c2cc899f134617544d4542b82da023c127942aa90f0c4c15c542b84960a42a05c24b04192f9e39f8bf717cd4e766828cff05e232b29a6cd191ad20ef46ab5245821e026c93749f98b2e16644e3c08b01121812470c08501f203cc43048d3885e5132454c17d02f200ea406c6590d9649822e4c6c72739171e1a886eb101a04fa194c05106523a3a197d24509f90ca602a80531de63b0c19785c50b8e17244fc83290e1a521c3874329994a329c0298ec300aa3bcc19785c913f2171446988a91dfa0ca4a1394dc9153014c76183211db20cbc1958ee5254e22a2469d42b00a63b0c1908ed9194a329c02a8ef3065e17244fc85c51e020c4c75d88d31dfa271c37688e105e239cc25e940a91a7014c761942b06263aec6528ca700aa3bcc19785c913f2171478083290d4e509c25d88d293f3015477980531d860cbc2e28f010b9250ac6538ca50d2a1b1419083131db23aeca6c8efd284e130c469ceeb13f239ca197d42b00a63b0c02a8ef300b2329c652832f06520c8476c88d309c613a498c8efd0d8a0c4ca6d8ebb29b23c02469ced900a63b0c02a8ef323963bac9a686bb0d8a0c4c75d94db1e0253642d18efd11a6130ca6b54db848e536a9a6c0551de6472c76c80531d86329c9998423084a4d3477e89c729bf0c4ca6ec64d0b69271e7808eeb1d7616e44e354db884a181aa6cc6c50d76271c3768eeb11c21314a6bc2f11ce550ae0298ec300aa3bcc6538ca50d9250ac19484e8a85750ac36480531d8601547798ca7194a0cbc19486a709560ffaa15c13b00aa3bcc2128f0108463bf417480531d86002c02f80611ce6049c3cd87cd064250ac76c49c78dda168c4e349f985e2168c46948a980a63b0c02a8ef30b8a089c78086ed13f20e5c45444e989ce13a435354d59d9a0ef476c54d3a47a502aa68c6b30d62282a172c20d062609342e6426d85ca09b41b354cf8b7609342da54cd88fe11e451543e38c960f8c2dd54cb8ca60a52a4ec6ad293953260798462a98f0e8c30154c58b321b949dec4a72779))) (q (q (ReplayFast.packedGroup 6 0x4876391866d24395a661a095e2ad2f0d0430856959dbe07247ff54af872252bab49c25f10310e0e1c19342ad2358fc232413585ae04d41a4830cad1f19a42e55621858a5882b46c38f06e60d042309548909f0e3c4228843109e1f443db87712cd95a2e162968aabcb0d04af2568b8cba19dab44c6e109d512ce0a084b3023d1f263e4886cad0f125c30c56858c621a9a39ec2db0e791a1ead186a68c33186434383568d7b1b7435e834b0e2520163bf8804ad07016c01d54918d265242b40c41b0ef159fe32980c32c0607cc148567d8db2172ab3dc6950d361c4ab3cd63b14a159de21a882caceb199c4165247a48e0d12b39c05b00ba1742b38c639052159be2dc8896acdb0b1432e835b055606a41e151578cae455ab35d63b14214b169628486acd30dfc8e7566783ce0cdab32c6e1297d598e0bf8112acc3177436686f0acbf0e54af1560d87465832b2ed6150ce9596e32d86748553164c154476b8f661daa133c2e104cd0d6e1c7825906b559661c280c328de2062b2bc4af0d4d5956171803aaca71b9c2e75651a86a305ab24c65b2c914c1e1b99306ac9f0c6c15e564d876e0ef4854564b9c661124717564988ee19ca9cdc8270ce50aa636a8852841f1ee441282a90cea083c9cd5647875a42baafdc2db2bf5591633486df0b99590e05b81a0ac833ac40e48fb6abf70984afd563f8c4a18e414a563d80920114146563b8cda0e9c30156398c8218f45c85637806e0612b1ac11d03094eae1c88395144d1b1e36393aaac6710d42295631831a0a52b17d027037e3e9ab16cea503923eaa222c3bb1d010f2e1e58444ac573abc0e48fb4ac530ee4740c1b3036e3a02b13d6251f5207247515625836606dc73f562381860692819d03303523ad291fc37b247d4a2e32d928aa2af177433a4c4598b231142eb8c4e98a717946295121a2ae44841dd9094ac43197433a561f8bea587636c85cca6870e849a1561b80e2202c243561980ba0ff401d56178baa315ab0ac809108545be0b081429fe33fc426d916eac271774621561185724a7c15f560fa99e18242da560da3de18bc301560b8d9a195c2ee85c310ae1bc23f2c44d0fc949ce93985b723ca16eab04c2d70406099a0afc15f0285581e2f295be84cf099c11081f0a55f50d48e48425255e48ac2985605a61e218c24b91d50d62190c9ae835b0d0a185c93056038c861ac42d3473d8d4a0b7439e8530ab7f1974adf44b7896a22a4296852f096e5806221803aabff08940f844b5896a110429555fd887a030ca1255fb840607c2afcc2d923e1483e247920eabef524c36583b72beb17949f4d3e91019524e32c863d101a1794a49520d8cd650d411385d3241957ce21283feabe3198c2ea95beabdf12bc98b54cb85be0db29f6c65329964fb414954b7a96e19d292cd25924c14ee6a4792a12771144e2f08512815318d40544003881e000a0fbc23703ed1f9607187e4a7ff054c9ff55638816558aaa1c2332a85348e03b8d22a88f08fca2352558d8a4952a0dc42928354cce02e9332a95b0dcca5643e3870a0f8a867c413219d576620e95d8ab7f18fcadf42178466085aa53d271294d55de06f9576a8e30524a3841db8862076aaeac41d2ba9574e0a895d2a57b016495e554582a25512a90c22d2a4135ae19e8d6aabdb053c09255eb881e51b2af4c14d2741084e1198212a91308dca44544584a651129a3c6cd268d4bb63aa92ecabb70934aed55c5884e5712abdc16b2af555861259560abcf056cac15415849a5052aacc42b2ab155a62c09568a7b308b49ec48e18c422382430c62110c1527631e949caa571884a95485d8cc221729fac0d727e94f9606e93e4a7c703a49f148558da22152420c6d110810ab612182ac8653013c194546b8dbe51aa9bfc6c726fd4c9e2109326a483107c92040a9823a02a40c255e586e60b14a5655e386f20b149849436ab8f0e8c8f755a385ba571a954c6bf255205dc1b653078d5e4c1aa56c38f295a552239bc7d910da1cba1f1c6c7041620c41f1826504c200ec16e812f06210e1e1c38736a563183430a93ee89ff093c95844fb84a2182a036c4fb00da13fa2dcc6c50b7118461b98610a19f038c22587f787ba131686780b4897b12f426286a680331b942e7400380aa136400c87f70006568aaf0c051029a1de2a01c2330b46500aaefc6b90b6d0f660378069016a433c1ec55dd80b6089401d55db8b620832aecc23f2baf05643bc55d582b21bb4282540780861fac3bc800f07ad1e26a038788aba70bc409555d1a6b21802ae7c61f0c5e0a3a3d4c06d00d61ea2ae6c02d07d9572e07880cca413094490455c98152029c31d55c785b600eaae2c4590b660fb2249c0f10925184616a95490f820bda0c0c611030200ea228c647086e14e422852bd82ba4af29bbc72726ed570e1bc8341261e4d2c9a35225a3e248940bd817724dd028e07780a2ab8349ac33b55bf858a19d2adec6930d321c42addc59b0b321a8434b84eb2b73108420055b7ab6e2ecc2ae8beeab6f158c2ac8bc08ae7021c2b955b58cda19a451d55b38bea50d253bca77239231529a1c2df268556c60769336ab5f187c3a7541f828e507a3f2d56f08d21f92281d2971026140aad6c7832ae956ae35d9484a84716040f05411a822049a08ec11d284556a622695a581265692ad3c60123e7) (ReplayFast.packedGroup 6 0x14e495f49e193c2316c2b38bdc93c312d4947957f02de12a4b668c59087a2e64323862d13c62784371874f0d0e0e3457583790d661cb4431849706b20e8c5a149af8aba2f724d6c42108051cf69008c390e7a18fc619473d935a26bcbab8c0b0e7a2b4c8fc817d02f249bc9008c3918765d6452e8b3095a75d5c2548c0a94bb514c90e8ad32d6e297239ed20118725d645988b850c8e1cf45698c3b2d6e5d4a39ec73d135a26bcbab8c0b02f205f493786c923da30ea343c6c90e4a18c422186868e7b30ec37189ad135e5d5c605873d0d9212a439296850a612f2661d975718162f24b58856317e95dae3349399844a4f7a416c59110594c0612c939926024762b43c4ad24fe1afc05cc0b908c959d638f872d10d6218cb4396748ee71dcc1ae5453a8a65d5c6055453abfa4dec2138385018604eca4a81a528a61434a4b57698b562074434930eaecf5524b899620aecb16642cb8606a3db12a4a5547418e825d9434191ecaecb498433e8740aec718fc39657618ba217341e695f28c9319243b1575fa4021d8abaecfff035e3b7a767cecf035e3faabadc3e5099d5d661bf960d187730ec2b38bc8aeaf15745e45719abf205ec0bb926f06f648fc16c86c90e4e5c6409d8311040649fcac05755813600eab2bc7252cad5d4eb1d8a5caea3218c39652cd97ee4b32ba7c5d12c6a17323b3d4330785017e3cb876700be049aba6c76326e14fee0f293fb27b14ade02992b6ad23194cb48525b8ca6496aa5cc6cf07e21984a5c46638cc61702b65c71f2d955d2e1648774ae9345142d190dcae8f15445e0574586e24c3aba1c37507264962a5cc5d729715d0632c86cb10d621a443188251046475433a86f107622032624c82518915cfe58095ef163559d612c9674ae7b021c04581e08f43040c0a387a0ae771eac3e5560587265812b9cc5d510b92a1e54392beae6f03f424a57058baa5c12b85c37506b64a84aa35635884a4c5e126860a98930edc33a4b418d261a34b8587469487196c32e8a42967f21ac41295be967b17742ea8c488fd3145c35d87108be71fa42f94b2d8846100a587c2c5251523d647a8b2d0aa22c3a59dc3d3098d2c8eae49634963306542654affa796507a543d26b2d152886050818491ef04dc26448f5967e2c3c58c88f5167a1d542b38b4091eb2cecb9b8b23161e12a43948b1911ea23dc375875b262e12d42958aff0c7211dc5108a8702761b24b8796f6944318fca1b886b104a5a2c5105327895214acabf85072cca490499384c9030e1622b9bc55d161d2886b1d8a20ae6b163c22d84c8ae671b141f5845f299e483a8fbc38523ed2c66b998b1916815646217959096332c3c2ae856316465ac458c57338ace2c3ab97c5d32e5d5cc61a086af0de15cbe19e972d8dba1c4ab95c6dd0e212cfe9008b3eae5348043ae5727858a0f0ab92c4a70a1613baa52c7530e8e187ca5257238dae1d3a95bc22d256d5c8635b8734ae3f10a4025805701de13fab8ec1e52a85458e1da91628247054c0828122a553194c131837f1062030c1f5820525521192b8dc6c906215c661be971782765c563649384ae2720943ea53f7870a04ec9bf970f0d8e0f949fb571182061deab62c5972d8958e631f9638abff0b84aff544588625112976c6bb25d95b363a996ccaac307acab0548380a6520a2e3c14d0b8d5c3e326838502764dfc10582950d8e0f9405b95a28c8b175c3229346ae1b053c3bd56cdae1a1cd4b66868d0c5a1d1ab86c61f0c4a1d1c34c852aae1718b429557098ca24992b47c6df2d1d5c1e2ee85d715b52e465cd85e5172152d631e85e50dde52d432d84790ce55c1632b8672ae0709641ab528b8c824a2a9adc37526b61cbaa4dc41d065d1916a4d8644ae030dcc17a539f82764e7ab7fc113243e0634b1f56fd87920fb2b7dc6c529b95be632c8672a6d31b1493a83eb0ba64da42635303a606206209cc6c9098e132c1f38138adef132c267851507d959de3239676adeb0fb426756f38c5a1192377c6ad0ddd5bc623c847f16a95bbe23f8a90addb10a426741398272023ab75c3d3099d191635686450b4d0e1e3288386add30e145094bed8aca2fb2b73c4a70a0e4e42b72c4ef0dca4902b71c5070b155b862ee885cadb7129c28396daadbf1b9433585cc84e309c413f863aadbb02e421f8462857b18dc15e54bb84c652eab6dc6e509dd4ac69589258ad9b5b3439a56d98496573ab6bc62d05755b5613095daac3358642e856d38c3e515c23296d1884e1262b67c24f24694f469e88868ad9b1a4c29556cb84b25b02b64c16f26b95b1e2ee85c0ad8b16643008daead871f0417c53ef873a199412c93eead535aa4316921ead83199c21a881aaceb10e4b3a56bf8c5e0a4ab00c4b52c0214aab5ec17d088614c2b5dc5e518491cde1bb8736905b18f441656b9833e069404d8184ad6f0e6c9dc56b5970e2f2c23b8c34ad5f5abc54b56b383d61a9ab2ac2e12ca942ee1dd90baad63487c316928cad5f2b4423b8aa8ad5b1b8435342ff85fe1a9a8ebd1d724f55aae024804706215aa6370874ead4f0e5cb5356a3ad462a0c1bc8b32ad4f199493056a58cb218fc92c4bcd979a159c2af8bb4979b303c2ae8bcc8e6f1cdc42456a386ea0dcc56a56a19dbe06dc855569fa1a645e41de9152ad3b02fc231569b8dc21d2aa1cc0872871)) (q (ReplayFast.packedGroup 6 0x1704207922ea667174c32b863f0cea21143b68d470b32165c30087051a9e353420c922f82b215a42cc85970c021c1437586a10d2250dc28288150f9a0d1411586050856131a8e9c5990b2e022435086912eda4a6a696d6c5096716642594c4b91524a7253bc9a91a2917660c7813103324cba259c4b30bca175462a44b38b2e1664b098c4a86fb19c46ab40898d2e1a448ff808909661c3a044d1ff011218cc310875b06fa176414781952699176604491ff0eb60df453b952f008e043493786330c42176405b8195052917668ff875b02f236bc044837d14ee54bc023810d24de02446b48d310bb2346414081d5076632046bf80af06561e14a238d4494ef1a5c31986a30c4216642ce833527e20ab414787c783320a421bec6a30d220c3c2cb85991b5e34c46b48cc905e2598a044c6970d461a742cb85990b3a1a441be820d06260234199833723fe022408a814126661f1c3ad91f1075236bc6b48d451b2a0a6453b47c78d2e1a443e3870e81130124a97859d0b2e0df48ff86970d460c4c19b8333041a022404685990b36050c696875b23a60a642008daf1ad235146ca8a77acc60d042df8a76a3a718a431886a30c4248941d44d2d8d2e1a442edc70f0e2614443af437d809254bc351869106fa0e141868d2d049209f48ff85db02b604346b9932f23a60b3c04786970d22061caf385d90ebe1d6c2878712a3a71a5c35185990b3a08a41d483329ae703bc6b882d08bb71a5c31986a30c4216642ce85da9ae31a5c35182b3055e0cca696c6a30d220e1418686330c420a4c0c989f19a92341c68283b71a051fa668a95291a051f1e34b869109671f1c389437d86fa18cc351869106da4e1425981870bb335d46b483b91a3112ce34893850d4618cc1b6810f00921a5c310859d0b3612cc38992030ebe1444af3817b2d064fc2259c6210d22480c3ad4307a3fe1d6a0bcc9ed02f22d1c4f886290c621a8c310922482f3165c2cc86970d2205e418385d90c0227e438884310c0a539404287e903c10c1e2cb8c47060e1ad40bc97530d2e1a8434891ff18ba1d6c25986430e5a1c4c43585d3198720bc59dcb3b0b49176e91793f089671f1c3ad430782f21a5c3488aef09660c1c2ec85db0e260e243e3c5170ebd176e1c4875a8bb3165c623859918a21a5c3489740860f2bbc0bc86910d4612cc183813b061d0c1e2cb85d3188e1a8c348830723fe219c62e44b38d2205e435191d282f35d4c2cb8c470b32314425981791ae62bba0bcd75323fe317417484b32a5653e44f889ed0c6616742cd8831016e2e7401d8d710a7230740bc929c896712ccbab834b2a620d3c8ff8597188e166462887c70bb2176c5778281049e5d4c4f889ed0c621a8462e8cc3032a062c41f8531183a5d64bb88d2d0b46361abb8c6a10d224f4621484ca9987165c623864305aa1ad419e89eb13e227bc4f686310b3a166c9e8816f031e22a460e975918fa1ccc6618d1301be218c0a784970ef20d743c2825d015d5d664f889ed2eb14f462cb8c470c861ad44f889ed0c621a840ce8531024230749e897598a6e14e461b8b9d241e4dba3e3caef0502093c19e89f113da1a843489759011e10243e3976d885610c426347c78b2e311c35a82d5067a5d4c8ff8c5d0c8627ac4f786310d42188463f8d2f03ea5dc468a976d198a4f4417b818f0f8e14c44178c1d0b4a14e41e9846517395dc631886a1031614c467c817518395db60a780df0ef24a5c3c28799015e57b600895ecaeb30b0416794ad14e55d5e2cb8c470b3231444d785d723fe5d62259c597188e16646289757096618044d785d72ed912cebab953113e227b431886a10c661a8c310859d0b360a440c880b7033214c401d8c1d09665dbe2ac8bfcaedb18c435086330c425db4a7c91ff0522317406181911b5214c45ce853918395db61a583892eb31d6cb625757aea6165c623859918a25d5c6b9c34b135e175c3008d72aea70dd4ba957578c661884a7c828eaea747fc62e5533822a54caba0c70f135e5cfe2eb8daeaa0310c4302421b8c5218cc10d82ba9a8754046a156a98dd20e8c3a553d78b2e4f5ab42c42f2ec9598e5798ae10bae2ba29ebc4a70d8a4f5aa5bd0d30aea46fa5ccc4a717314f469e88732a8a7142c38653e98eae49928fed65523f94bae32386ab0bba530495f51f99df647b623791b0a38712bc37484f498b71b842578c3a98b3175447a46df8cd21b7cb394c49835e42fc23590c697eb1aac31f86590d962fd462483ab075a52da624cbf50d5618fc32c86cb101a4fa4624887697eb18fc35597412a8d1d9e16287672d151f263e482f88d0f2fd4b3186869877016402e84f4987325544a9803a9833159c5e346878d0e2fd460c8c338aca159c5d64c199816598c5fe4c0b8ac62f825fac687168e159c5884bdd8dd20b84353468797ba1a1c432cb2f0aa22c42343cbdd11fe23ec432838d2d9a2d14588856316365cfc25786e1086a191cb588755135e1aac947850708821a1cb328a8907de0de41a0872d10d621b43e787710782073c0db85892c7611cc511866708e12f761d18864970b2cc43a3486590ca2e125ccc6bb27ad2e16b548b439636158c5884b318c5a4a3a575c6dd10a12b4e02e91c28c4f18e431392ea935f2f742a889ae93c3098c1bf95c6935f1cf44f089af18312976332874093c7) (q (ReplayFast.packedGroup 6 0x33825f3d2cb17cd32ee65d84d509ae336a65dcd8f09b6337a64bc15d278931d602c81152ea92dee3828600821f11b42378d8c815b5d5c65d810f015a33c2087c10f0386325a087cc7519b2015cbab8cbb021e33c40d38b7b1a1531d66ae8d8500ae5d5c65d81d91b0e5dfc2b48047021a49bc048809918ea4b5c07180b10f16202cab78d831adb108c6154d5d83b25dfc2bf8d8a96f7361cbab8cbb0c621a8431986a30c42064c0c381950a6211946788d6d1aba0db4bbb92d716f614941ba8afa96f72dec0ba8b04aeef5ddcbbf578d8d2e1a84bc5c05900ba13c2bc4d4f70e795e1e4c689a50a6e276a9d1c05727455e162df88f4af07059c2168522a9ef165c2cc94f6af030434937577faeae32ec09d977f19e25e04a958195035a342abc0cd872efe33c429286310d4214acbab8cbb0c661a8c3108691032606646858d6d06da480c2b78b2106ea3032bbfd757197602b6056818d18e902b6bab8cbb015a063cbbec13b2a555dee02b810e935b16642cd89acaeab16742cd80452ea90abe12182af24e15de62c281e0aeef16146c5577585664d3abb9c0e12a395db622680b4aeb3024c0575757824230c2b42c2530e165a12ba9c2b323bd5d1602982330ee95d0600980ae9ad715fc24c430d8d461a4413d830d2a35357631086912405323e06c80e5191d349631986211a49356e6ae8d6b1ab5273e02389ceae77011c2ec569d8bae17544d75683835e321aae1d5c32cc7069c0d48c84a4d719d49359762ac2f04acb09c05508224e02ae1cccd03763222087c0470b3a166c050810f007554d631f8643188d54c6a248d8ca88f511c68655298822103c6d254f581c221c2a70c6a1272151266cd85bf1a79511e68085bf1a2935166a28dae9a4f360c2d18d269a8b35142df8d94a7b7113c43852dba5b61412984cdaf1b16168c69849d193a2345296cc43104a25d9296bcc75089a3612928c341295948be1b98b4ca44b0de41ba8a8e8c0f165c2cc82530856181a6d3c307187933be6768cef077a339a6bfc6cd2b85353e319862105211f1e31986210f8d34de6658c87035e339a696c6a10c661a8c310859d0b360a440cc80b703224f6a692c0b705293476121927099cb0aec1d44cc3810a512262bc2370476347a625cd350b7e357a621c45b07d930c63508691099d30ae2cc859b09c6100a59dcd1d0b4634da574c6a10d22132a4efd309261d277634b86a30b32167419a82ad27e12746a7a8cfe939f064c0c3932e939b064ca9548e18a6a308a430d6171899170e36a85c2860f0c1c29b92d8860f303c29d8b7c817318c431080b8843710c423341798b3a166c62540898b2e166404481790c024d24385842b03b31a8434884c682f30224183834b03b205e434b85990d22218410d870d0eae23842ea8ae918ae0de4a1b88690f8a0d2c2cc85d515d21ad44ee89df067a18a431886a10d46188434884cb02420bdc16a922511e92386348869710c2086c38687570c7a0d2c350859911c22ba462b86b5286e330c43548e190c2086c34886970e1a18f41a58657139a238433a49cd8eae1a843488847139a207457a86b516752736423881d0d421a443588b3a936b03ac047421b8e12086c6d7486186960cf431093e910c2145c470c6212a621a84319869105820a3c928829090c316642cb8c4315c23134a1b88690f8a21ac41286b306f218fc32b867708e6165c4e889cd0c5218c435086a30c42166c348936f244a5bdc59c812125ad0c1e0bc83071a59140e16a837705e907660ec84b3a3fe1d7a0ecc0890b2e16640ec860126921c2c21784b31b4e367c2bb8daa896702242cc859703b21804a98934908563494212840906961bac38585d302f218cc3108c2b136a30c456b863d0cae369c6988d9503ea47fc61e8379286e35d443588250cea0b0416482910966065c68c44b382ae0ed42818d7f09b20c7467241d982f2165c2cc81d91856538461841d9811205e46d784b3264a05e42cc85970436310c2ef84b3069627444e695311a6208e40ec851b262907662cb89cf01aa23844308d191b3e076423f8871017a320210dc4b32a6234c41a586310b2e18842cc859b0baa168c4ef89dd1b1610a41f6931510c25a72044c6970b2e166434880890c0227e46a7821b0e2210c491781e129c94e166988d6905e23322917c5990b2e180434b86910e22144431886a10a5656da8e9c24724e1086e8ff821a9a9f165c2cc8a69810e0214302421b8b32165c04486010e0a474ca9781790d2e1a8431986a30c4216742cd8691245e353c53489fd058a086c53c4a6982f202248e9922f1a9e16642cb80890c021c148e9952f02f21a5c35086330d4618842ce859b0d220b149c289cd14d2086e26584c708561814126824704360a4419b8099021a00ea9c2c63f0ba61a8434886b1270a207459d53858c661a8c310869110d24c3c1b883b72a6a0a3c1498d0529d2064c186522f8b32165c30087050ba61a8431986210d22310c62b863d0d62131c1e9842b0b4a181440e824d10d25d141474d4f9a8e16642cb86010e0a353c0ac875f0dd6174c35086910cae48bc626863d0cea211c263881d106a0f4c2d285a90cfa1ad411b85c326670d14b9d93d8a45f195c6a385990b2e18043828d4f0ba618cc310863f0cea211c42288350eda4ccc2178605049a0a3c1b897630cfa) (ReplayFast.packedGroup 6 0x4e434b869109825dec68887130dda357413e827b034135763f489ae9a87345409c950f0c624b2a4dac057009618c42cb86210b3610a40b683ed136a118a09cc05700961a842cb859b084e03c41f68d43049653e4047816d0271350e682823f0b324904686841100aa165c2cd842707da111c6218c690ad61304656830d02a253d4681456b8b2e166c21383ed088e310c6348d130d421a4468884cb2ef6339c04a80b30f0a20442b595d4811303240448d189a13094c91a4cbb9886109c68f8c691a0603842cb859b07da111c2609685195a34140a880b50f0a1e5c09582e929d24e72625c10f07d90df61be8dae821f18c431080fb29910226056810f01112ea692084f4811302b40448c4b042f10ac10b4089815a02246529325042e0234a7094ff264a53bc4d78d9f1b5e19c46b98d5695cb16645729518842f18c435085970c42166c348821681134c9405680890d42165c2cc869109964904add95e719762ea45d5973f175d022634b86290e8e159c0444c4b884e03ecaec8c4a821f34240874d3f8b32015c02d8c991946328464685bf2f0d043e3188621021e13046c3846327e63292625c6a10d2207840b184ca821f18c435085970c42166c348810f042f0fb4265819308c5043e65293f3139e5dc2064c0ad0192085c0568c4b0b3249040874d339b3611ac6c94d1d885234ca625c0ad18961a8434884cb1a13109c07d8cd18b021262625c0ad1886273e0ca977c842f1664920846f1a19032605685990192085c9208d0c842f02b42cb859b042e109c62183ed088e342c63b80fb018a1a8434889cf19b601640ae8d8323a5273ead287850f2e06eca0f8cf3030e32f2153c05d0d2e1a84351869d0d224cbc09884cb18564cc210bc0ad018a1e3c9e880c31b0d05163c380ae819303140568d5d042e03240a282a70f1f064c6c242a7819205146cd841107de18a406286330b321e3c6bd89cf189654c469e82bf054e28ea625c321038e33724e7cd7b1ac6273c1d88d4c939f358c6608d9b00961a5c35185970b321a441868d2b061e0bc45568aab118251242eb8243155e1c4c21492c28f1f330435185990b3a1a443c782ad2a62273c6b1830d1a560c3c1788aac939f16644a8804b2ee220fa3c7cd9b009e03146a694fd047a1e3c4fc831d19b91e3e6cd823d007e18c42cb86210b36358c0a88071102e367c3c789cf085205ac1f6846317a703cc0f049cf9ac6366c34b85970b321a446cb87130dda2f64b4e8bd28f1f15a42c195d51b2d0516350869101f6051496b84ca8f0305ac07d9422828b058c26081450f1e165c2cd842707da111cad287810f1a4fd414c8c4307de03140258cd1139e061c098813b265e01dc07d86970d2207841a885850e19273e2cc8d471ace3474625813112a2273a668c4c12a521e3c2cb859b084e0fb422395a50f021e349fa82990f061e1406b803d009e012c2ce8cd1257a49c409d820d25ee1dd4684814b19bd334602780c500ee08ac3ba8d090296337c08689ce828b1e3c2cb859b084e0fb422395a50f021e349fa82990f0a1e5c3c180d7007a013c06285990b3a0a9415181451a8608a412282410456359c6978d092ba636942608cc4828b03ec3508691082208f43ba81452bae310c025975519a20164997810d2e213346621804b2eae1304098932f00b634fc0a68cd0aeab5d540c397578b3216746588ca9045209140a58cb4aeab061cb88ccb1065632e2aebc12123a7508c26549f9828e5c423c7cc430f1e070c633479182ba07823c7c6a10d221e3c2c0936c8f1f03ec8e940c98856032406b80db2bae310c68f8c6e8193165c2cd842b07da111c3c787850f225694aeb80fb1886347caec8c6f13f2032404b8c6723a71a8434881e1030e34d60b584ca93f30a6415191d318d91e3e31986211a6a1e3c04980972bae310c633818b05251e3e4fc85970b3610ac1f68447009e03243c787830162575c62187970b2e10ac2cc8605269208ac1268c7118d60104ae98d0918c6130463d55d98d2e165c2cc86910b0a160430093490e21575e2cb859b085634ce69983ec9a6b10ac68f49f98b2e166c21583ed13f234ce318936e93f30a648e9842b1886347c4fc803d18da0a8c6374d1f8b2e166494d49f993f203ec14c91d30856013c6998d1f1a6a08ec6848d3f25af1604a314d1f8b2e16649a449f98f2e0a8c4fc4d09881e575a4fcc0fb0b2e10ac34b85990d22181430089f926924a6c1268d471a3e574c65984c12ef21c4210bc5970b32166c687842718860fb46348447007a024c06b80b10f0a1e043c680c90532085c8e98d0105464a6c68142178f2e013c68a8411042e34442608cad283e33346848d0502a208fc3bc4d0986423404153831d1a11085e20887b1009e1a8434884f72bb2132c682950f19fe08e4af08ccd063a0c8468482171a0135766ae8d1325ae02b26d1cda309b2338296bc0c508e64b5c6c253d1818a361296bc63125ad357631880c508e6103405681c31aba361496bc19325974dbc6c34d8b84721dea6c3c6a10b2e166c34893d107d9361631885970c42166c23183ed00f25dc46c1c131139d35766738d5d01ba11cc31885970c42166c2318c6907da024c22680b108521e2c688880b0aee121a6aecc7503923332685c599248133c66d7837d1b3d310e2cb859b084e310a66ccd9109b6))))) (q (q (q (ReplayFast.packedGroup 6 0x32740d78cdc9897103494b42a788224a5a10bc0ad0112310c10b80e7054d085e05680c917e202240a7859d0b2e09f42608d2102561e5462184290b32356c15682a72536085a153cd63077235ba10bc0892a4602b406484c1042e106cba282a727e654325f8c0ad0192130407a84290112012c65b8bf100b213fca8b4bf1811202b406484c1196e32a4a8b8089015a0324260971f035e320a5e4d50904fa4bda574c0ef2ee92b96ad68774938757b405849ab95c60c84a794813820a1dea3e5c6290c6616642ce82450452488418d80fd26c51e3e26c84fc8c0f0164bc045d98832121c95a84fc819302b42cb8599019210ac2ec8c43102618122ecc0c90d424e44a7480ad0856188468f86330521032e1de8c708193032405686a10d22132c34b8599248213acaf340c9815a032421386a10d22132c09881372722165c2cd83ed1886012c319859d0f96031406593130bb24fb2065c08901b21664056842729e2472c5748ae529e6310c3c780cb18fe31ec63e8c6518ee31ac2bc84d904720cba065c0ad18861e3c04480d90b2e166c21383ed088e012c314859d2b4a1e143bc822b25ee181c02d803b011e03f406581af18ae0c6c66a47cb815a03243508691099604c409b939118861f2c0c7952a8f9702240568c43084e1a8434884cb0b3253c48e58ae91356012c2cb89c30f964c4c99749c38112037c01e8599015a109ca7891cb29e6165c2cd83ed088e310c025859d00ae03c401d808f012208ac4e149ab98c23194bbd89aa96eb039406f8c6e93872b944e14ae9aa52363c20e8d9295cb055c0a48cde93871dd43c180b118ca26ae0d38c668f971e3ca798ca3193e32846458c61190a326420e81570af208e406f84b389b20cba064c0ad10261f2c064804b0c62165c2cd936f07da361c03c81310bb2349493740c9811226ac4e180c909652b8e02a80531a7127566d18d90819302b402b80c9010e58ec06849c38112073c2c449aba9d6073c2c79325179253dc6d74813811a01dc06447cb8d42165c2ce939104191e3e020803d18d5181e115927125ed17ce3e583448ad7039ca9642a78b3216743ba92f71ab60ab46a44217807e010465741279a9a0ef46b140c980961a842cb86210b361a441f684cb2dba04c493740898112049c0648217054e06540c986a1272254aa278c44d10e10a9e574821781da04e20fbcce30822336a096c0990142068a087c5992a322b94b4e85e515c50326087812701120324056812d0d421a440fb8583099507de09681f70d421a4469a41f783c2165c2cd8087189504b602586210d221e3c0ca8187253a064c21385852406360c1538d3e821f049c096810f1356360a087c0ad0112049c574842b0b36165c1f6816b0b06043c0f0412d8112049c076812d027305ac2c181e0825b02b40938217024e03b404480ad0856161424c41278112032405686a10d22322409c812d0266049c65d84ca82671c1c3034127815a02240648c89025a04e421581272eca1c1457441279a0a32b40a8859b0b2e10ac1f68057009618c4310859d048e09346808cff273a118c04c803b0202049c0fb879a825b165c2cd813908560fb402b804b0c6218842ce84c11a2213c46878463083203ac04c803b021a04b40998ccd252a53a40a6822b048e094467f8d011a0601040f280e9290513c62cd859702721304688842b07da111c2cc8c432482485c68f8c690c0a34346828d0304560154207815929e904e602b8139084e03c427885f32d9e130468a856b1a0917ce09c842701e21a843488d6b099513c662189c28273345409c8cff0472010402b804b0c661884687841b0be6130468884f11a061fa407488132bc23334086926f01320a42409c0e90982344402b804b100e344c2bb8131091649bc226809918d113c62f98d0f00ae012c2ce859b1026038c6348099007604344ee85f300ae166c2ce804b1a1e204c0718c69013200ec0868ccd098234446898577055e03bc34b86a10b32093c91a841f1a1a511c27884d90b122fc2409c13919fe0abc68081e501de17cc2608d112ef63454687841b0472010402b804b0b3a166c4098c69013200ec0868ccd029a520a409cd0100a613046888d151a1e106c67f82390082275494b881316ea3414aea85771a252dd668a8cff1a0201044ea81e5049e48d420f95431a1927562608d1102b234141279235083e511c1f38ce70c621a842cc8d130a6211342928b748be73454687841b195a17cc63480e313aa34740a881531a0a5c7c6884d1d827233fc1578d0103ca014c68a823900821dd43ca8d1d2802339a68ec2af1a0203bc050948293ab17cc4e1c1391a9d17ce65685970b3617cc0a98d1d1a2117ce02b859b0b3a012c04c803b020232b46878d15027233fc11c85f301d2340c1578d0103ca50446568cff05e60a0468345f39a2a04e467f82391a1e106c2f980570b3616740258099007604043bd8cac8be71a84348805500a23434666841f1856132a09ccd1500ae012c31885970c4216642ce859b0272343c20d8d431a0a08fc6b98cad061a361c01f81511a061fa423180e901d6026401d81011b0a34442f986eb0ef62754b4e89c28be710a46878d0301d21fa468a841b009616646ae850b0a3a472c0478d0d04820154a2385f29b0b341468a86970d2213dc37687131ab935ce6a18d051a2a) (ReplayFast.packedGroup 6 0x4cc0b687cb2a1226ac3ba84111b2a15fc384873d0bd6178c6124133811203140a780ad019213040878c4300222dd4093803f1b0e111c0e78599019604cc63d850b19de472caa894f303a608fc1de87750822352a0e9c0c5002202246a38d5f19aa08f42089470826702b40878c430196032404481cf00224d342bf812716ea03140a7803f0b321cf492081331a8e357c11e805508221dd2099c0c5002202b406484c11b0e111c044823f077a0d046a5841128e5032e0088089019631ba093c089019200440e785970b32049c0998b7b269904ce0938089002226a2093c089015a0324087801108521a5c350816d2d0a354c1be83ef076a36bc6be857f0e120c7427a8522823f1e0c3ca89c2821f004405680c90982361c318862108c6043c0938133023e366c6a98c2b0476359a08fc1330022047c0e9823f047a351a08fc1330836047a0e9c621015a03242608d870c62118c2cc81d300aa013c4cf850723964fcc64c41d3818a02b4064810f011204cc31084c11b0e18c4231814f0022111c0e781d3102627e410b8a5919dd04ce3108127021e02b406484c11b0e18c423181f7136a04cc615c37d00aa103461549b58022032405686290c6616642ce822b2a1226d4b27822898570224062814f102627e467c8c7519c504ce0fb8133081a0154064816d0c420044093810f015a13046c3863108c60224062814f088e10a402580bf24422f2440989f9042e33b452ccc7519a504ce0fb8133019205b43108011024e043c05684c11b0e18c42318089018a053c2238429009616641be80bf24425e24a8382170a0e472c6a5437d815a032421480891b2630ac65d4217807e106c338848b100e1e5caad41f7826603240b686210022049c05684c11b0e18c42318429009616646a68d9b047a02fc9108d3d00a6074c2088d8d2396141cbc441d3811202b406484c1021e18846c3863108c603140a7881313f233d463a8cdc826703243848d9f0b3202b4064850b23961884384851702da004409384c11b0e18c4231842900960df461680bf24423512093c0ad0192022421481cf0b2e1664300870529c9047e0448011024d043e008808901ce03946a640c5815a166492080ad019213046c38089197a03140088cb30c4218c4231842900960ef465a8cc902da04cc05f92212a0903160448011015a03242608cb3018a3314b4283bd1969031605680c90982310c631803d011201540088cb301ca361c2238429009618a43198599047a10440878cb502da1f2c0628cb101e2123c2df82bb19065694151878514b2074c3bc410f802202b406484c119660ef404440c58822004405680c9098232cc11e8c4318c6022402a80e51b0e111c0e7804b018a320c02b8871033a0524a998ca8818b02b406484c1085205b40259221196216fc63180111966361c22386290c66166406295a505460aec3c2889d0f62023c109824b03ca32ba008c0ad019213046c38429009618c4310811f08c603f468f8011198a327465e810f047e08cc65a95891961043e0448011015a0324260810f196a055408f8c6301be00f421486211b0e18c42318d1f198a03f422395730f0a0eccad295751972320cbba8caa821f022408f80ad019213040088c6301be00f421486211b0e18c42318d1f198a03f4223804b2e3e13fc6418059009a0174ad28ca9197a1e140a494428023085c05680c90852130408f8d1f01121a8c2cc86910022037c06c8c7f18c24904157971f18ee31b4186830f18e216fc63582f1159e145c087401180221e143cb8089029e04ac174951b0c4202b406484c11b0e18c408f846301fa10a424c857f0a32145c94c9384802302b408f8599198232dc008924118ed00466608cb7195a02240a780ad019210a42608d871a3e111c0258c7b0162024400480110ef606cc0fb8059185649bc08a8cf283ef166492081f6998302b406484290982361c08f8d1f088e02240258c7f18f6569467c8ca300ae54cc65dc1b319c532de02a8089029e00fc31080ad019213046c38631023e118c07e84470852012c2088cad13f21dd43bd8795002204ac05882e918ca546c02c8c6b09fe574c6384cad8c4202b406484c11b0e18c408f846301fa10a4025823f046632b4638958918d932b605680c90982361c22393af0111327668580ac992715bc0444c7b81be55745f8d3cb2ae9085e2b48621015a03242608d870c62047c23180fd0852126208fc217032203d413e80ad1886032426084290112012c35086a317e2039c2b58cc11a5633d402b8099055e5c7caae926f1a7a358c3cd811f05e2058404782512852366a5f8c217032202b406484c101122fc465593f30352320a5f8c0f5015a03245f880992e3e35c40664bf1842e064407a827d015a310c06484290112012c5f884ff18f6324c0d48ccb04fa02b406484c101ea012c21484ff042e06446748c4319ea1a8c348830f0b320584615808f04a2090c6758cf319f211aca924c938112053c05680c9085232446438c9d1916321411b8c2b19320154206881298f7022409e8c7a97e3022402c8bf118f7598cb414bf1811232140d48cca842f03d413e80ad1886032421484c100961a8c348831117e2085cb8f84ff00b2016c02e8c7b1926336c6428ccf19ae11ac17988c099270224a0f8799035e1eac6458c8d2a42324a63dc08918af)) (q (ReplayFast.packedGroup 6 0x3ba42348ee68ccb31b403d807f05a21b4c33247e185de3d0a332c7e118da01ec024807f0cca0b444a090dc8ccb19944f382c512251f8633289e712260b144a0866513ce244c636807b008e0124025807f120a0b441cb8f5b25f6239c17982f1077e26143f089c9104a18f4ba489f8920b25044b2866513ea01f403f963d123e24141bd88e706a20d04895496598da01ec03f82d0928b113489f49418e7e1d7c986875a923f1b2c1b889130cca4fbc16a838511cd244e6368665240222b2369c38b2c79049e1768126873b0e7452e46658da61994394873f00fa01ec03f80811226111c24d891f0eb2319c362860b18e225044a2873c928314ec23f91be923f011c02586d30d7654e426784a912d1244e36980470096250448b891f2a72152c489491f8da6250448b80470096132427b866518ce24bc36286cb123e52d448649458bca26724a0c04b0da601ec022808118dd1b4e369897118c62502377c5b9123d1b4e36286bb0cca011c02584c9135a13dc36986a92ec60dc4636807b00fe0b44b1e46d38da625944bd46d390d2208c332873f00fa01ec03f80810d961bbc4a246659322236c35986651382269c971886323aa1b4c2a589748da731b44508047009654e436989ae938327044d68974938315844a949918d9227044b889909383269c2a78952932325d42ab8c6313211b4e36596a68ccb17c40238049009624a446d91f30ca627043218c770cca1b2c36989af2a7225d263bcc6d072e2282332c6b318da228433293b924b223ec1b882632615297612c8a5c91bf1aac35988de8be30e142f84c7586fe58f2639c4732df127e632c867493a345142258e2c930b012402589d092d701444fc4969930a25ac2a28968930b152c2ab898492e3011c02584a70a0e13324b2c56112b125164b2897092831cfc4a0894498e301140258e592352112c8e04c6f8932117a636c07d00f601fc04089b298cf01f4023804b0102319c9784c6b8d82133a634c591258d319e25385230991319616089c298c7011c02592ee98c318fc3984c43837e39da618d06105e6424a616c6a5099d30ae3468699099d309616a935c96f740ac9e98fac96eb08e459dc41728e1296683590c90b4642d24e8c6b926f9270e329829093770d048bc49818afe132237ad34b0de925969598561129925164b48561128925064a085570aaa25924a0c9810ab625024dac6e90d920b5cb2b49b389ea023cb1d89b51366159c2a98948936725942a889b2936b13d4047963b136a25942b189ad130126d62b28567128226b6023804b0a0e13221cfc39f05aa0ddc95845f18d920b5cb5544f5ac7613d44b3963b09ea17c24d5c05b00b21a9434c833a9353016c02b86390c5a0afa27ac4f5133f15942b3894289eb017402c86e909ea12bc41cc55f0ace251a2f8c05d00b215742b1899b2386260a2f5c0f10929178e12384250b8a18122b5c41f2df90df6a4493f92a890ab61cc8391145104be25d84c30d4d049e1788f6a821f11bc236919e8193049c06281d30326032468780dd06f90326062812703a6064c2b5818d0192570c67340c98b2e09f400883d3032603244e886a3031a18cc0cc836d1a0e188434892030b320abc156810f288e04bc47a8ad906ee31022b5c12703a603140c98d0301b60df66448131055b01142ce859b2745049e0ec837d024e038c0628d0f055a035490a812701c603844ee8d4c861b546c09d830c86fb0ab406a9466855b049c07080d701c6031400883d30c6218842cc81d906fa0ab42c089ad199a32246818d0d1a26032415784db089e511c2328b66855b038c06282ac86fb0ab434b86a1021e13d2156cd0f0b06367a10bc6310c4211920ecc01107a607620fbc4230801049e09381d380220f4c618412798ca049c63c80dd18c25dec0df8c66824f0314634801107a618c435086210d221194ab484c6818b037c09380c503663192062c0df024e0314a8980c918fe036463082af18da043c63b85bf03ee015ca9981d283ef00442cb8599009226ec2d18c6a83a7037c09381ad18cd049e0738127018a15ac1408d6f03a60ebc6bd41d38566542a093c59d018a03642cc812703a60ab464a81f718ea06ac64341f7992a06c464241d381b2049c0e9810f1932004406280c9194609f464585a300d601a406a8c8d0b7e07dc1be85f1042e20e21bec24f0c5218cc3758ca505a247fc15f83a70eb507de64f8ca30d2e165c2cc86910e2632443768c3e83a70364093810f1932004406280c91946165c13e8c8b0b46011406a8599085a0df40fb8c8d0b7e26f40e9437d885a004406c8127021e32641e380c50192328c13e8c8b0b46011403580d500b205840478243191a16fc1be87ef07b50df60f280692a81085e3d3940283ef016c0e9c4ff13b904ce00883d31a4e16fc59d412781324a7c062410f8b32166cadc40cb85660332064c42f1a3d03165ba8c8f00ae011404c926f015b00441e986a10d22022609884ce8023032c05680c9011213046c38447018a004463e8c7b19ee012c0878ce100b254cc0db8ca0821f06cc0444011815a310c0088089019615d46cc40cb9926004604480ad019213040878c4300222dd40628d87088e049c3ca811f283e31bc0658c65076a0c746394127811203140a780ad0192043c621801116ea327409385d3007e10a402585970b32) (ReplayFast.packedGroup 6 0x140e3598502934f0164b9d499d8c5a5d824c8c59d17b9261611693fa92931ab44a44981828e4e82065c0ef019525ee11695a092eb196452141358d9204d24b8c6c926ed25a636494aa86171b241854965873659b24afc62d2da5219e364886692b30b54b8049538e3259da39bc6b30e6d253635695f692931b2cafa4003829a000a054c631015125060219562927f016c6914935803e10c412892c28097112ca0387850162002400a804a925f039c6254929925242c40e68eb2925306e40db8ee4923f1db43e882d5291e18541ab4917803e57e41bd86c9027605ec902820324fd244e00f83eb2d0d0cee19d83330232057a486c6b72405241681081bb1dfd23ee253850b0da5237e02e80590db6142c933447591f626dc4b3920113fe11d446f893e88eb11d429d890491bf4dec46f4909828e51f2482c05700b2405c77b807500e601740f08c4891f7154c2b3894a8de7055c0aa86f291db379c226900691bf20e446f48e780ea01cc0f048df936e266c2a1896691b7007c05f808f1a120774b9a48cb864e1a9a1bec1e506f90c3e364830e9187540c0f048bf81da4852458c8b11c9e103c72448b1881a106472548ad88ca118c21392b891430b5c45048a7803e5642450c6e92779226e20882dc912f00f457243db878e102c1ed48938826010c07381550ee9223e1e39584911300f406b87688faf129c36d92e88f9f1c9c16c94c48edf021c04286088e9b12a49b6957e8e570cc49db83348ddf39a40e48f0e8da71aec2654665877a0ecc89a4627885a1d3230dc41308364682309c16109be148a2f8c03f007a3722238d2010ebd10d69008a78879b1b6c35d945286230c4485883b121410c461de91628177194c13280bb05210b7602093cc853f1b2416e8310853b11fc23b8b0c85371f5c3ec876f10da14a4309873083d30a3414981e90419043e29984970c35020600f808f09fe0944387407f803e03f490484ff0e1d01f61e6959880f7007c02c92de8097010c225841326a5012630f862f052901164358730804b37740d78db6804750cc1df401f8be21b4c00f8045004a174c00f80490096008c377801f004624344948c6d111e18fc444943710d62094b458479122e0b14012807b00fe0b44332804900961794ba48755125d009600f8025004624a2012c025003e22243698047008b24d4011cc6d00f601fc16880450092008a023cb3f286d0096636807b00fe0b4400f80450092223c011c6530c4e0a4200fc02318da007c44989530cba1b4c4af86470cca2224024804b286e0b1443588250cee19d423f85d312921d544ac96070b722532011cc6d00f60114025807f0046009416889d0804b007c4a98c6d058a224a011c01f12a631b444982c500f631b403f82d100f602042238495229d007e636829b114211dc03d8081088e1254332888900fa011c024804b00fe0a74011946b003e43a47ba82f122ce0d44383831b2c89007e332802328d631b414d88a108ee196c36988ad0c8e01ec0408447092a007c06688890092043c43588250ce6174c01296451d6e0cac0e48fc2821f191c359872d0e56113c21a402598da012402585d30b4659ba011cc6d0536228423b865b111201ec0408447092a007c0668023004a012c03f82290802226c087847108de31b414d88a108ee196c36988ad0c8e2224359807b0102111c24a801f019a011c0248eb71cd60a7c75f82f30e6616fca6044718da631b445686470d66011c02280491c923dec877844f05e61ccc975886b114e20944c286730b46225a14ecc6d0536228423b807b0102111c24a8665004a4dc420091ed18da007c03d80cd1df50a6e14e829b071a11b403d8081088e1254332801f18da03340228025009651ac200810f089611a46de429b85361b4c4f3864711124ee447d807b18da01fc1688c74853b1b4c14d89e70c8e222435987190cce01ec0408447092a199400f8c6d019a01fc0638c9b053e4afc43588632cee5b2c16888fb1d920e8c14e8ee0853701ec0408447092a007c63680cd009211dc14d8471018e3ada238c47118da01ec023807f05a20b147a94471911231b403d807f05e211c416882c5224911c623886d318da01f403d807f05a20d441628985229e272438385a3229911c6636807b009601fc16882c5227d0a6e23b864100f6020422384951112011c024804b0e321acc14d872d0e5610d422790e905e63dd221ac047008a01246ea82f31c2d0a7e022804b1dd2113c6df429b88ee1904333843500f6020422384950cca007c63680cd1112008c03f886b10c61f3c41286770ce6174c14f847119360fbcb60968f053608a475f429f88ee19040238049054a0a7c15196c11a7635e465f8d2906360bc46b046658cca27b4636888900f601fc168866518da22c436989fd286e218c24b954918ea242245cc63f2d6d222646d8c6d11120b1403d807f05a21b4c023804b010222fc45c88cb093211e48a787632a72152446148b9917e007c03d8c6d019a236c44482c500fe0b4433288ed004a020445c8ecd26e211bc200914891731b4c473866511da011c022804b0eaa237c45c898108bd22e645f88db18da2224162807b00fe0b4436988e70c7e011402580811172125423b913f1c4a113c54347c185aa55243e097008da731b403d807f05a21b4a093c12722ba0bcc7b1410f821e))) (q (q (ReplayFast.packedGroup 6 0x2f8caf288a11561083ea35838d0cd2531c9b885992c761c8c2ac855d041e2c245868a170eaa2c4c58888a105375a6453e420f8b321b8c391837502ea083c51c8a350eaa28fc51e86ab114218fc6128a02841f05d41ba866906b6083c14d87d90a7221b49878bc7175a2d6499c8bd0841f09641ba865d058a18fc10787d510d65c0c2d5c6832ec515f6374972485370dd41ad87d9053621b4340872e88a70f0c979884887c74804601437b80a61dac4bd42d986f657e413182d90d8e1934105963085f718fc39882ab90d6218c43687b9092e1dc44b24065818658fc9b74045808a42fc2bb90bc808b15e42be91ac800b0aac229800505f5001e29c93c6800b0f8c0028007137e221464e837506f223e44f388d8800f011449385170d720fac93a864b299e13242fe8885026e023c05f8c8a800b0f8c022863f0a2e1aec002882910c616aca1b800700ca21e445b83eb0c9647cc1f9c2051226131a032c385272204ec35286c6800f220448e88d1272204ec0038375122e23ca003c03d007e0e140618dd0800b0f8c021803d007e001c002875525da018c9a4842b1ef2391c3308199228a064c85d9182800b2024002855713965ce44b14005800a272c64e83790cfd00168ea8043002249ec00283930baa23cc5cc896e800f011400392ed24ea157c49d4007901201142e98005000e018c3aa85fd0bfe174c35d8517008600f4032885d10f6242c1f58b3f017e391a032c723008600440328911094e5604b4d4065807a010c1f593391c8e21f446d40638d76145c3aa86d70e21001e49d933912fe21744b1400590124754003800500ca018c368855b0aae5a9c42a884107e61ed41084045808a195c32386670ffe21ac2af9437100221342ac867f0eaa4bb499585d32c4219cc23b88908cff25fcb7388ea808b191c33387fd103a16ac0228379110a26fc64388d88cbf03dc24a439f884e125217dc45305560f8c17d839f0d76145c399439f8a2e52543aa867f13d6221446c86d10cbe1acc1cf8c7511f119fe28b94950e9a0dc41ba83790cfd1d3628b86bb26ce52540218011008200fc64e8aeb05a61d3435987c9286d1d3617088d110f20f944548c7b088614ba17dc6bb0a2e0f8c02180110e9a4e4446386b305f61d544cb898f0da2197c31f9743297a23c217dc8c706f21acc35d8517008200fc4c7943710d21f1417d833d2e551d3628b83e30e9a231c4c783790d66010401f86570c7e50dc435886910c620943e291d505f60cf4a4895bd0ba61d5433a8997076249ea3a6c87f0a2e1d344c486430b562074434930f06ea279c478474d82761324352834b0d7a16c418747338e9a481a33fc87918c622ca229c2ab07c619fc22989930e6625e42b189568e674c9c4fb44538556114c49686530186221c15583e3007a00fc39989c50c025a7464e8dd906f204ec46e47338d8a0fac645808b2c1d114e443803d0086191c29c843708a61ff43ff881d10d616ac4e28c8711ba1acc1bc87328cff19fc4c9855b12ad01163238539008a199a33fc65f0da2221c63a890106ea0e4c93088730fa21db442f816f0226255c2b08978855748041554661807a010402190ed04fa391a155c9f30a2e27cc1f1895d0cc20aac4f246618ace27ea155c6610eaa212c9da88ab11ca0b1406393a50746240caa487d50f724eac1554667807a010c21b853908a50f8e1f1920113b10f8e44183e311ea199c1bc89e711a9199e3338923193a26e41f188f511063222333c88313a60f8c47a8c9d1372199c46a86b3129e191c396886b0ffe325429c898a8ccf098c01e804106f6172410594a11c26094492b43e3929e274c44c866706ea09641c78c9d1372321446a83e30cfe1a0c1ab87d523ea254c49143e386ea32744dc89d31132321446a838f04b2253c3338883193e186464d886b12a60f8a64dcc9d1372220c64d4c9f86ea32744dc8c8511aa220c3ec886d19371cb432383e387c6248a642c375008200fc359954905aa5b0a4e9c041007e326c47a8375190a235435982d50f92274a642cc9b11ea0dd464e89b904be321264ec643261e4b842d54c85910632124c5cc751315326e1bf934293a70de4359976313a5325601e80432c6501163ff80448b57010402186b10b55324e1bc837514f5041e083812499234b4cbb947cbaa420bcc3d587991301007e00f87ca8c0f007c3034c8f803e34b20bcc01f02f12b4e00f8ad2991b007c8fe4c8b803e5cca644c01f2551321e00f93f6990b007cb874c83803e586263dc01f2ca931de00f960098eb007cb344c71803e483a25bc01f096d31be00f92bc87c7007c1f14c6d803e5772633c01f2b45060600f818089ff007c27f4c63803e473a454c01f1151312e00f92089893007ca154bdd803e5072137c01f04dd12c600f84b0967f007c98a4ae5803e4b02543c01f25b9297600f92c2907f007c41f46bf803e1afa521c01f24fd27fe00f926e93fb007c910403b803e00ea047c01f011d12ce0a684b2928b27f44a2914b089645024a2c44f128927f67148e25089238824fac6a12dd600424f6c7232d59279e00f971893a319b433482289393007c21692908bb34a940e381b51f7111ae0a684d908d6176202fc03f00bd24be02a892e918705a4461411f81be047a1cdc39b2601270602092b6936f15a496649ad8d5a52e244dc0551135) (ReplayFast.packedGroup 6 0x54dc5f387170e9a0ba46578cb317ae01142088cb51f6632de164896a996b00fc11e80e5029e585a022c04523552ec659f871719524e44253813b28ba1324a9b8be70e9a0ba45d88caf863a0d2c4dc4be78e2e16225d9cbb310fe37547c08f1117ce3dea5ebccaf047a03941dd918917ae3fea659cf2f19630eec7b44caf9f6642f491b90c502061364a9e4bb1976232bc01f8c9f029e1e6416383bb231a24bc8c24caf87763daa656c05b178932ae1c2971a9953039407490c8994b37c46128e4c993f04ac4c08153203932762f388989937055c20e92d2992b013c7434c859c1a03846274c7581b603846dc4717870a1c5a09fc103027d319e2f387a8989f41bc7db8e0d046a1e244b54c43836e396a612c41112d5301ea9b83ff17ef0f3c2674be7807a12ce02884b297b71c243b14bd9a04606bc7804bd7883a25aa5e7c09311c92f16633803b03ce5c6a5d9c41d08223df25d8d223219a4304207897e938b57ec05b8a428e2f1d344e280fb0e2e48525d5c13b01f65b44264471782761d344e28b2f034603ec0b482c10b0252549c884c90d4a12ac25684272e36092cae295710e2e0612597c0fb165e10b42c08abe965f04ec9c884c90956109c22d85c907d92afe061849a938b1d344e28abf02da04ec0d280f7085a27f457f8b2f167e08f41648bab215641fc7dc87cb12d641c4208824b15a6430a5d5c3bb174f06cc7ff4b3fa1aa0eec8ca4b2f8e9a04ec4e28f3507763db257fc34700f5271655f816d085a15fc384949f13892afe09d81a52722132435284ab084e116c36383ec956b0eec8ad42a780aa0a9a52dd09713e63ea251ec1031477135ca9e414582a6107409588990f3200240a24a3581ca038470149fb8ce20b047299773109127de6ef8e0513e7105c4b549e58bce07fa4f1c3b72149276691886a50d9204ec39980fb0931274e4fa87630ebe1b5c389851d11f61c8cac549cb8e8a57224e2c13b0d920694a6b84ce937f0eec8ae49b98ec61d84ad791d0936f017409d81a5033e1a9409d86c90136133c1e48c66931303844c4498b93161d8a4c7c13b0d921ccc4c749939bde5dcc7cf498faa9a4e423a6c2d70e99262e2c193909313547408287850f2e04a24bfcf3312d63eda42ec91f0f0915162a2885c92f7108c27181610a4525e62b4897912f615b46d6497b8ad236844bcc7210e461d7a4b7c5472e8d25961968327025d258e029804f1d3d257602a805320f1255e4ab895d047a08bc885495d92ae4404119912892af08c411f823b2205254e886822f2255253e119823f20e924b683e8231213d0a5e0498296924f51541ed492382c22b4a48fc23f2d0124760d881af1c822ba46e14911935e11fc23c8b5a8deb1aac1bc83410dea551a485cf97205606bc74a4903920607040d581bd1ced240e5bd81a9034e3a0a480c70f066e29a40f385ba9197137c46548f3835a23c647881c3188523c674881c91f2123ae0a481471e45239657f80ae8e73065439c48dd91ba239472b84491c8d2396225844d234d23768d28e53089e46fa46dc46d08d23bca39acefb2336070482a46b78ea21adc32887348ed709643b548d987c200ea46ac4270935234636485990dce52a2453c58b0b0e05a407d88a6918f097c45bc5970c9a18ea17fc6c905fd07f64c087990f0e1eac0ff81fd00d25d02459c6950d4a131a44cc03f2825057e08a815e9123136408193fe88a70e3c1b98452910f3a4c81381af1f2522165e2855d180d220e0a881551e092206077808e90ff21fc6ea80e11ea521fe07180e91b9d21f674e8fa30376409243dc87b1baa039c6e4487b81c6037c79748798baa2e02439c05b048e023a42fc65d0cb6195c51d454590be15142a58ab490bf2b042ab8ab690bb2b5c5658541157d215652d847714711706b2e85c0909b0a749e08b2e853b0a7457e847915ed212682190550ce2416a420c043008200f470a48398aa215345d9481b907256da400cbf71001202684a906505e23ca2400cbe7136e303a3fecf7105e245823e4c441088600ea230c46106b11ee61d1943c8f6b0b541b983568de3476c378841d047a0cba3b5c65d103509a633582690742089c1b7961101420afa187c24d04a60c3a3a6c38524611cceb7684ca8da3142c283873c80bf1ba437391ca801f093c125828c8017003c006800b0012017ca04468387da1b142654681807a038494b467f81c655d21bbc377123d199e02d81e7096d198609084ca85f71934aef420f8aba199c33082fb0a8e083c2ac8bab0cfe5aa43a98bda8cff23d4371963b2dce2ab4a528a6f2bca313a333c547041e199a330c547041e1984333c55d1789198617d8547041e1b8c33087550e8e187c2ae93e917b519862a3820f0aba2f6217dc547041e15642ae82fb178a2f64b1d8755274a2eac51d8bd7071a0e8c288863f11ea4ed49dc8aac85f715742a3820f2c761984a1e83a314762f5c17d88f48cc315742ac8547041e2eacb1d84a70cc2531c9eb86292b6a2f3c4b48bd70bca011c55646618e521bac3b188f517ae0e441ba81750d5618fcb85935d05aa5b9c50642fb8c7e0dd4b85852505f517fe21b89e30a72492a2fecb1f17fe2934af28abc841f4dc4334820f298e1664b1d87230ab215742fe8ba717962c3451c8751178e1cf4af288a1155117f639187530eaa2ec45208bdf162a)) (q (ReplayFast.packedGroup 6 0x445c2e797848713463c7c383df21f1053644c9390828b000407981970e2e004c160806f10921d340b4813b05d23e3c08281290f321eac3f68145029a470407491c7204619fc1258ad3236a1034447896b235208bc21483888cff46547c786c92e3643fc268c6a52a421ccc1c4c9fd222d05360a282e902761c5c0378f8f00260b04424810502521e643f687ab000203cc0cb874d00b205348e3838909a2092caa68923085246d444791a889a346547c790ff07bf548419091168713102457f414d8e2e01bc8e0414585d204ec38b806f1f1e004c1608849020a04a43ce8817000203cc0cb874d02d24e4426486a52e36092c5e281452382471c8e291b5204615dc0a984190f1d05163a6939100b20c844e2406f87be01bc000874d00261c5c09d82e903460e24180898b1132264c11e8671028a053465b841d0bce393c3d490f2829b014411e82c110fe3c6c6ea8f81007a10740a68c90828b08f47888de901c205121efc0010e9a134409d80010e9a0f7c079819700de08f4338801302d21c5c9c884c90d4a5c6c1258bc50cfe4804390803f028e507c3cc8a3b23562cfe16482a69477507c3ce88170206051c20e8a3b0ec61bac26b93fe947715a426b84fc8e4304ec0df8f1a8cff1d34000816901e604ec264819727221a94b8d824b178a08f433880130e2e3c447ce9015201a00fc0a9841d288201543ca974a80df01bc39080010e9a004c09d82e903460e24180898b113219fc4c9c58317b519fe0748a3b193e1e643c389930cfe25ac11a90352ee6386a33fc41908fa395433f9056947703a46ec8f8b1e2a3d0c7c4844d00a208d40a6841910e1262e9c887091315226625684a7298501be000874d09a21d3400080130e422ecc1ef80f3032e03a40b4813b2722132435284ab095a5c6c1258bc511322f5c037822f14762cfc88c4a3ba42a040c2b48a3a97af040c028896b2aaa10348d94899978a03a47cf901d020a404402a8898978b017420f808e97670f7c09d8f15037e3c72390c0130e2e04ec17490531f0a041409487990f0e1c84bb98e508e430b2438b874d00020f7c80c819709a21c825d8c5832ebd1c8609d8f85272213248dc84ab095a129c390896b045e445459fc0b719591c862079537235d0f7e07983df0b061e421efc169272212b4253814280271d3400081690e2e04ec364818913ea004c1ef8671047a3e1c7298da101c21e2480d896b11ca102420885e7012646c43d48efb00ba43e4076824b011d0f7e36489f505d239647c780e12382471c6d8844d016a1e143cb89810f12408a009c0010e9a134439080130ce200041ef81890e2e04ec9c884c9094e0b2411e82e9028a25ac20e84112a6e46aa0a2d015028a37a2390c013047a19c4000874d07be1c5c16084d1027606246ea803d1e2221fc9c884c91f02129c20e95e10f0a02bc0498e6b2a6e2ecc2b488be802700043a6801309a3160c5f340138e9a1c5c000801301d22cfc1ef8189031604ec1749391193e12ac25687990f0e134402881030e42395444cc2c72aa91c8607488e5016a0244226847d195a25ac117911a89a303a465943df8276325c44c84a711f61c844c54013967e06240c5816902761b241748d9d1ca246f444c80e12032507c47287990122004c04987870f56134477c80b521ee015c076844f0496023c8d184090e660f7c4b584ad178a08bc88a4b3f83120b0409d887f1bb2331c7c58f85089a02d43c2878b10221f6c44c8f15167e160c5ed87290ada14fa59fc13b1f164e442648f89094e053420c857709fa13644bcd5371efd2266364813b13ea1e264508c9680031c5c0008789058221240d6921a8f131c5c000921b01ca1d3409d82e911321e24338823d1f0e394c0a7812b0f321eac9c3830121f207fc0058c9c8f13486c1748b3f06021e2244cc7170002064459f415f82be25e4450478981ca39647c7814f058e002c44c878921fd2cfe59f921a800300048fb40458e46050c3a194848003011438b874d02762f5c65c800105d206941808bb10ce208f47048f2f1f6641ac0708c6712d500063a68717008a2f5c65c813b196a19c407282e9034a0c0465d814f02561e643c387ab036637a47e18001015d32ee33881b31e2132e609d81a507122f6cb739550996b03945eb80450e2e1d3409d82e9034a0e245ed96e72aa2313c658814f02561e643c381b3196737bcbb6901e996306cc78a4c4f836640625ebc74d0e2e01145eb8c4f0ce206446588fb303924fcc7564cb18e2e19c4852874d063a0eb48564c4f8d9204ec4fa81910e1205b48648f3321a2345c6278fb7283e1e643f68cb1196622842914cb38812108c21490c1111e42e2658c13b1e66507c3cc87ab032242a40b6851503923ac402b80eb011e27f4125907d2a4241ba657c24b2e35313e854831d2c8d2f5e0c880450e9a1c2438b8c4f0ce22f5c1dd81b31ff532a6364813b13ea06443a1811d060a12a4b0696b897af19c40c887170e9a04ec174831d195232d45eb897b076a4662654c6711961313e0c880450e9a313c1dd81b31ff9313e5eb8be7a4022f6a5ebd6e702bd2ec66548c4f1e650116022813b070a069259fcb3f0ce20eec8c74045a3ee1c5c09d82e90322026c9c884c9095612b42538cad2a6e2ec4338804524363e1c65a91b0808b2ec411e86712722129c09d945d0992) (q (ReplayFast.packedGroup 6 0x66103816b028a17241c286c9027627d400082db136e3d6c57f81a31c5a0784076874d19de554408a87892902057c19080191aaa2f3c3684aff840e27160b58bd2936f081c475c16b10791cce1c28cf885b70e14900813b267a1d8a103c1450b920e1409d81a5018602f41228207085a1252122c0b701860e1409d9391099212ac2568cad07da01e44e2420782760e140d2824500ae279c39985190a2a03ac1038993053e0b6c43fc057096e5ae2399c24500ae0e1409d81a5016e02f406181450b921b2468e887f1a42080c13e8a430e6603ac0b68d2490ff0e140a2800102760ba4103899319e626dc848914f21ba45247ad9155029e039c43f42459956163465585170a2a14641c2813b034a02f4061819f028a172490080010d921d6c39182451a42023c01696f70d4a48c465489aa848b0ba4115820719e60c245eb824515fe33a47848f531eb23d1479b88eb2a2932ae1c2813b034a02f406181450b92000468e8d1f1a4209f46558d25870a0004691d09122660ee48954d218d925c6c18486a502da345e26787331a2d347e1038cf319560c2268ec0bd01860e14900813b0d921d8c5ed851b0a3a48c418486a5040e133c68bd5cd011d2eae071903f01c606fc7f0489b9136470420891b09137106c20691b4800703ec0a2800102760ba43c084c9084e345c5d581dd0b0a19ec5e2805b1a3a3d547848f591cc63d447a2889b01ae08cc0014d1d9a121e4c3cf91511fd250b48a44d1780022eac2c28e2c8aef373c7158e291c4a389c6678d09083615dc0a985ef25b5344606b80e31d9133be67787850f2e507c7f44d0b883608fc4b5446b9eaa3d4c7ab857708d53426a0f812b02a63f8a683cbdb13a5340611f804a99ff05ac0f08e2b1c5a2f6c4e99211047e333a67cc2d7132533ce124824f0611333e6678dce99df3b348a795a922a532967298dc51cb203746524ccf9b7638ac7128de301ba333a676c0d71cd527664ec92310b021a949c84ceb99d6037c0738e2499d73804071908a99d333248478fa720e6417c4b581e50bce4ff237dc6fb1d42035c7004ce799ce33ac6744cc983663322675c0e301ba36e2674ce0901ae3ab2673c0df01ce03646df4cc199823d22671d08d204e337e292853c99b740c475981bb1f71335e72f81c31e2d0e26479838899a7422c8478fa7199f106c4b5485d809e00fc6ef8fb71f6a3ea4ad4815110b9332ead4841b00a2052c11f92d2999306dc73e4cc7a2520ecc89c4cc59fb20ecc7ee4cc187663d3265fcf2303663c2265ecf23036e398a65dc1030836362a65ccefb035e406a65bc03f1d463ab473b8eb102a201444c0823f08364e0265ad627036e32cc0d98db51d163a34226823f083651ca659c1b31d1132be0aa81491e1532ae51d831d125132762b78575229532467ab8f531e123d3c7a8889b0892136c3fa40eb80ae03ac047488791e6221a633cf190386398a5eec72302860114371924297af4f949f18ec8979f1774b5d4a8792221794b78446b9eae3d4c6e7844d08d5264e09d8caf2461226e731846f1ea121fe095889b0f311e3e75081c91f4d11ae7aa8f5310fe3c24731846b1ea11bee06f80d91b750c3e8478ecb035241020a2c0010276051447d838517ae06940d18c97061e1c2c21887050a3a1bec9cf83092462093435286050f1e24d404780d501da248e7ad8fe91c5a23940498ecc8f1f0e1403989230f1e0b42187c38502762f5c0d286c927221324a2e8bcf0d4a10ac1f5830f24624d244c98707150e03e43c7946097af0e1409d86c9018602f45e7870b086214749cf830924620934352808f099e00b4a594bcf82764e4426486a509565564b8d467b83ba077c04744d1a10a06a4762414582760e140a284d1285e0b5c36346798862148a306c67b0c1a19e204ec6df0cd2027401d4bb3a10a06cc7ee4a3f947e15745294b3f8c7e1aac9354a3b9d9a42440d78fe893f7410c0df8fe889a304ec364923106121a9426840018e9a0d2c0004993870a04ec9c884c90d4a12ac256842b2e361b1caac860501862064329862f2ce62f724c7ce0f1e6a23947dc45f588560f242b585f508010006000874d131e264ca1784b926fd264e00083850289263e16b800102761b2426794151955027604e95c90339262e311863508c5262698786b127cd248e09d86c9005a59cc31788192de922667b08e331daa2f3c7f748559eca3fdc71c8bcf1db11ea67858f25035e399238bc2c10e2d1e3e33596728e43415486581a720351c5e996867f87760edc85044d1a82a133a1efc58303490e2672e8f17035e3c0a1b4cf2f1e3606ac7b74355a99a2154517414d81b63ab20a2c13b2722132435294152e35048e30486df011d01be7f783bd1f65004e382876280030b0409d82e90e2e004c03788490002048c3388f87020a04a43cc878713f5048e1748e5913123e3a000c71700260b0403788490e9a00040b4813b05d2065c07981450ce208f47c3803f020a04a43cc87ab029a406c0a3812306aa092c5698b3f23610d568c78f870d925c6c26890f882470514338813b00de1c5c7c3814d2036014401f823d00260b0442482e9237610741648122829b0ba40a28671027601bc38b8f8700260b04424810502521e643d58001032e463c079874d00b205341c4824b063a248c4c78369233646c434c832106aa) (ReplayFast.packedGroup 6 0x2a1c209841b081a1ff4875953721e11ff617887fd03623fd2543c0e712d62a1c17883b31f812a1e073803f1fea37947e58ff32e8a113408f47cd81ce067c57482f312d6106c09381b121cd0bce5438fbd05e63faa3d4c0e7007e0914121822b01de04ac3cc85c1090615ec4b587f900a63f521a2ccb716760d143d480e312d63ea41788fa28f534f3c6fe43458dde00fc095879b0f2a1f341a280e30f510d161a28e0296771bbc1408c31167532de239922908361034a9b90c0986330c4656c2ef05e2418a59dc03f02561e544d987a992d625fcba28fa480db147437c87090a361c1403683a50f52069413d85f1195e32b465b8b3b0082332c7378e5b1b661134667c05110e1332e02787790f0a06bc78995a91b8d32de65b8f6304723ce265bc237047e3d0a656c41b1ce206bc78a4b3b9e8239846e5804f007a4b4cad445f1874a3cc42f88e5f1e0a37247928ccb1e651ea6375827d0502067c054822b04862cec41587a9195a3c1c1768f0c995b327c17681af1ccd20ae4158f2505da3c7a59dcb3b195a106c7b583b91ec532b659d8caf074a1ea4655cc9f19520ee47864ca9867217ca64fc3b91e752cee1d28f051e4a3ccc78f89630296106c16e85f2874b03740738e5e80db11cc28e87090a361c14377806d074a0694673885d04f60186030841b16760bc45e7cff5035e3b5a030cb2f00c22f145e78ff504723ef25e7d41f0f3206bc76b82dd1d692f1611b823f16773f1c0d78eb8965f00fc4b58aff05e23fcc73f8de52b52013c9694aff92d600fc6f08e791f8a1134027811f0ee921762398ce710ba507c3cc8787136e342c567d09d1c0656a475149b7a1a23ac4ad48e0c90bb11cc673885d1ced0e9607a827d0502233c4ec89b6815309f407a86bb13ea1c8c92b808f04ea0a1406182fb0cda24fc31d8d17074a12a40544a8785de0bc47df49d9ac5258924dbc207125e25ac20d812720dd24be7d18fa905da3eaa467c0dd2aae039c1778ea480db1c2437784730ea2147428d850b0a2e1c14000812b0f321e1c49781a519ce01b44db847f090615ec467827b016a386411b8e34936f0dc40958799007e233456a863f13564a5cacf847d0836262454b9275159926aeb128237047e09ec0db8eb880db11cc67386ef02561e643c38cb7135622444db847f2b4a01b24dbc0012d5e111c93a95a5159a17a470649ab88fa106cad28e0c925f1bbc0958799007e000407a89b31356170423f84830af6233c115808f018622f2467c03f252e25ac0278e8a8b830b0446788cd15aa2adc047863f0456090c94b892f2c8a106c56786570daa17024d5c6ef0002081c448869f88fa120c4d542078456081c34f49b38002121424089ab81862a5a4d4c0ed0f21264e7918f19034e3c224c7d08b207e069c7f0494f9c02069c6f1406980d23444667492da122069c7f445d98bb23b9485881af200910ae215856b08cd22c6225955300961e142f49354912325ac3fc8881809e39da40dc0e301ae3bea3fcc03f2a211e267919073211e08cc669474d950e1cce5e7873c8ddf05440a781471f511a7e4a7892c8bdf0ee470f412d9c3a373c7158e21025a378a2f0cf53229a44fc892812d1fc115de0a5804a8a0b17bc2f485e1187d12ce2d190ce88d7394cbac8efa815f549c05780931dd50b6e7598e0f0126263a158c3b91e9509fe0aa812b0f321e1c13f80af01263be47748e89047e2cea13fce511c8a04b46f4424580ae2202109c0d519ce015c04740199ea63d646e78f4900323d3a103c05b011d057e8a68417227d0516675908b210e48a48408f23247238040a8804a825b08fc4f9412987723b6a036ce0d047e380a00cc155047e105c02540059e5e48a47928f051b923ccc795814b1a01000e481890b036a06c473a4001828a17241c286c9027627d4103800101f62cbc4ec81a3001e05a43c0939109921a7c35284ab084e1e24b8d94e3011e26ac22a805700060b4415a82708003081c0a285c9070a000409d82e900324e4426482450d4a12ac25381a313265c6c9188c97040605a40af81df178a01b4002857708d659646888d0907da1e6403c87872832290a002c13b070a00649c886a52e36080c03684c9040e48c40b481450b9212ac0af80050b0d01b602b812d1485001610381450b9204ec00c84c9048a4e4425583850d4a264cb8d923102d2057ca2e81df178a0b449b2829904fe15a410184a70346325c256869f292a480436489f505d20b6c03c840913ce290c591809105620ad4336875b0dd6001409486ef042612cc0578785102207347368e5b09ae01b2259c0e319d9084e6eb8dc71baa37346ec8dd31b66037411984b28253084c282873311ca02bc3c287970f6204a464f47338902035c7448eed11223bd2282c74d0ff204ac3ce88170a0a38fc0e38dea85b70fb4ab8808f26de06144d483a51035084e16d8733016a1e143cb87b1193e507c094c12b0252054c00b900f04263f4a399c8b10e9a04ac3ce88170ff214143998e4e8ff336d46e088911b791d360a981471bd51cce09587990ff211b424342db80d6019c09587990f3a1e1c40b850505b656940718ef485b7393c06e8dc082bf20f4b2c939307d9006610380010276006428a858302be3d6c399867b00b2015c6778e2d031227ea0afc207003214540ef816b070a04ec67989b305a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c05480770b42133c35285c1948609840f845a1850207f400d851729ae06cc1a2c3b91ff507f600d86f90e12146c28b87050d761c8c00081fd0976130454385a1159e07f400d83450a36145c2e0944d1f65170626080010e461aec38286f909762a1c420851d0a36145c028814b0be617023b9c8890f1a4fd22e0c5c1289a41aa2f9c05b048609144e482131d5a431c85a92291c121de404987852ad91706a2690c9218e42d49148e0920f6168c22787ac83fb000400d8345034a067413d85170a3617043828acf03f9170638485a1a89a426a0fec6bb13ea1d4428e86f90e12146c38281fd099e1a9419b805b048625e44e480d51e5e121e914896b1f6507f60b783710a36142c28b8723284e0b4c1b1944d1e5e43248358e0926be3eccb4782f1283e07f43cc863d0b4217543d58ae711ea20ec3b943458a3a1c2428d85170e0a03d413e820712f20d14260818d033213c47d990c920d642d42d1909b20f60794852848705da02643be87a503f513c60618626890f40bc0dd8eac868b146c28e80f512f21c1438482070df2142c28b86bb068a133c3528336868b54dca6b90bd1f663cbc84d90c920d641ec208941f12d60bc4a14879a83eb01540298fce80db014c0278e7a800b11cc914897f000a1bbc4fb896b1851006e23987510a3a1be4384851b0a16145c38286bb0dd61c8c000806d0976130454385b9003607d4077824512f208acb2293f308be21041a284f1090e3fd448f8de4890f104c07380510292012cacf80711c6a2084405848689e311cc22f916b1c5e45a4226857b075f21e45bf434588e6117c07385b902aa0d143d3815501ce11cc8048fcd1bce402c47685c100a6106c44b818f1f310d160aa884101ce01441a284130096224c03887af1016121c0d3891d1bf50d161a285f315d20ecc8cb4345868a063c57483b3077245f21a2c05102aa039c0d390511bee106c27841f5803600043918a870b7211cc1a2845f075e2f142f481f510fa3fb22f4d0e1047245da0fac57b08922a5c5bf85e903ea438a1d7c47308be16e41d787ef1fea37947f6891f9f7a3fcc22685a30af62dfa3f7c84101ce11cc028814910fa104c02580711c2238d471b87f10b46592c1ee43af908211cc22f80e70b7205540d983af0f4f104c0258def1bc237b42d1857b08922dfa1d7ce851bce402c804804f075d17ce0d3904e890f104c073857b089214f42ae8486875f247c3c295a8868b006c0008723150e063407a83450456495c04782750cda0e9c49f434580020a0407a85b90be640cc1a28e7f03523e521a2c04112f25914073805102920d141d784130eea1e9c3f79109280645da3f7c0e72b3e20842bd84490a7e0de476743afa2d645643f79168868b0524028804112f2039c1d7882110fa104c3ba87a7125e44241a29176925f15ec2248ab70ab214f243ec1af1da11fbe2bd8b3a8be70a04b1445c187723fe21d7c0e70b82120c94b401b80021c8c54385b908e60ebc077820712f2591400d845f0be64274701909f20c2425c22685a32de22dfa2f9c5b9000217cc3bbc14b067e21f22f9c84108e6117c91485b9000217cc49787ef0eee377c614c04b1f5d24be6fe906701c6012a3bbc05108e6117c91482ed0fde2a643bb80710ef21ecc3f88785125e428c0c787fc925f012c2248dff07ba38342ea93dc8ffb3814ac9902c8fdf038c24284811c1a38142d18b7e8be711cc22f887d0be61f9e2428481152d006e07784732452066400d909d213e418483a90970b4611243d6c3dd0fde1eb4a01401b8f52052c00d47a988e648a47da8fb7125e1ff200dc09908e648a42dc87a9125e01443f3906d20de419c82e90630086112459d84852906006c9a94b3b967617541bc8c2e96770de461447e7813211cc91482ed215241dc85390a303ca168c224877d0fce0f723d4c473245226cc2f98fb71f463e947d7804103ca5d142d187a703f517ce02887a920ce567c2f947a988e648a465443af80021c8c54383af136e1ea4567c237047e41ba543d51b04925accaca47a9910216e44db8963067e1ea2440c051110126de2399229213a380c84f8acf20c2425c22687850b464d524b1c84108e6339c91480710ef21fc43c289b71532258c543804b1bf92a66705804b216d2a1e54389639c0a56a475447a9908211cc673922910fa1ea402889628f5311cc22f909d1c06427c83087a9212d258e0a5924690fb11cc22f8fb51bbe3edc7d18faf0f5311342d18a98875f063407a827d0502081c4bc83af125e21f43d4902890fb258c239922902961f3406e887d00820bb403890a9214e428c3f88a878b4611241ee47cd9d3a0bb475243af875e1f324bcc05b0486023a1d7c473245226cc1d7814b1f6a3edc3fecfa31f4a3ebc0f285a3089207eca3d83dc8f9b40a47d487a983763a8a1d7c96308e648a443e804119521ddc7db8fa51f5e1eb41a2c5a32a7501b63a8851d0e12146c28585170e0a1bac03682450456092412183450f521f341d78281033a2ba419843af833e2ba41d747cd8826106c20689791eed0ebe3e683af193e0bb41d98f668f9b32bc0738cab075f3d741d78f5e8f5311cc7828f251e663c7c790814b008207943d4887b000a550ca9b8f2c8f533c94140819f1e4e2ba41d58f28868b091412182490456000437783450f521f34140819d15d2) (ReplayFast.packedGroup 6 0xafc4ab823f064a331a15fc15501ce0afc6f18fe71fca106c226857b123221c215fc4c12a6e039c15f8f59228e10344b542bf81ce106c4b58cbe83db380491c8f231f4e01c4845849901aa03c447280931d4101c623980e319a5006e00587510a3a1be4384851b0a16145c38286bb003612ec260818d033201c40f682bf0b424cd455a42bf9fb2069c81c41ed8d761c1428b850b0a361c2437c851d0ea2002c00d84bb0982066403883bd03d90ac62ce86a683db1aec38285170a16146c38486f90a3a1d44005801b097613040c6819903da01c2120d4df12ad084e209841b228507b61dc903b034e3f6a094c237047e436a075c3b9225901c691c8071068a4cd484d407180e20afc99a89e280e31c8c7d38d03211a01440a586a703da423c84384170086000422480eb00e225049a982130fe242241e2905f07ba100c0f5859f0cd20b92075d083211e00049f1848501d604a412096451366082459d4129a10e423c2dc905f0b460bb4566401b80161c2428d85170e0a04a400d82b105a60d8c99a8f6086c70ef499a8f5285a70b4c1b180e5266a459c7f79173082e08f44b54363a66a4492169c3bd05a50ce67e190f713e643a2169d335067206444c742b1803604a400587090a36145c38282b1266a3cba158c1ed24720b2499a848683db422c9098abe803704a4005851d0e12146c28585170e0a1aec000801b068a0ecc07386ef09e219c47fa916b00a2040c209877b046a02a64ab94df21c5006e00d80a9077a3d6415893f303220e22054c47303da064414380a88037006c0fdcf230ce23cca00dc47305a6006a0f1c47312fe19c4669401b8dde133c91c84730152006c0c8809b00b632b4521812b03c61e643d582bf20be423c84385a303f504a600587090a2e1c14a6b812906c6426c0d98fee86c70d141b185a109e306cc7ec4363850e0ecc377834501ce0d8c0c884f10b4319c44df44f19fb2435c894805119750ece7a486711ec50d8e1a286ef06c619c47fa81a720910d8e0738fd921ae44a481c80510472106c4094345a10219c484f4129a9ae04a41a28363050e0ce21b1d08b050e278a1a2d4d705a60a1c0f68345056319c415841ed868a039c338841b047e07b2169c00124720a1c06182bf1e46420c66982ef0fcd04a6a6b8001025207f416983bd21b10b4e169819106730ee41de912e85a70b4c1de8f5285a70bc41de914b207e55fc64e8525158107f684592391f663cbc864906b05e2574c3cc82c90f56279419c4129a9ae02a40c8812901ce0b4c0fe834485a70b4c1a2d64d077244c2169c0e70ce2106c158823703db25ac1dc8fda8253535c094923903da0afe338964c83db3c8c17889b319a502a600080a901ce07b40fe8fc7034e40d20fec671083608fc79b896b1f7507b60f681fd077a3f9a0fec3bd034e41020f6c23702aa039c338841b03da3f947848f930af60bc4466881283db08dc4b58992815348e40548129a0be19c483740a9800202a407486711e6625fc178869e81533c8cae98cd30f3a121424087db19c5006e91c8255196e03ac9f187890ce225fa005c6f90e12146c28b87050d76000400d81fd0252002c05481ed098251347f7917322ce437c719917100a2052420b823901be4f6a0f6c0a90d761c1428d86f902521c2428b81ed289a090e7f78f6122e6459c86f8b751c6507b635d851b0252142c28b935f289a45b47f78f6122e6437c7198411047251c2054c6bb0e0a146c37c851d02521c2428b80f512f207b4054818d09e2411c0d38fee81530a0407a89790d76133c0cf86a5013602a403b85c083db1304a6b82811fde3d848ad91070f96437a094c72304fa07b454384bb025107b613e84c1025309ec0d2400b83fa006c3a8851d0df21c2428d85170e0a1aec375800b09761304094944d108216e40aa81ed1f8643d470b90e921ee014406f8417047e08a6abb877483db1c8c15f824312f253b4353824303da0b3c114832528d50afe0aa82bf0b4208dc0aa83b91ff601448c58e3b2302037c1b142bf846e05541b8818f06fe09cc15f9017200e40646f48fd1082e113c06f805310e10afeb2282bf034e414a15fc051046e117cb1c815505820d1406f83b3057e0b4a1d9c0111b320d8e227821285a7037c39182d30d4d0d160d38df885a70ecc0aa82d300a2217c33b88450fa20d140df9036868b0794a1f85132e0623d215fc66d059a091415f4129801607f400d851d0a36145c0cc84f1068a0d8c09445a1846e463488a82ed266504a6a8581af02510d8e13a80f512f219b416680eb057f0e9c15f42138082168c20b94d8801707f40aa801b0a3a146c28585170e0a1aec2d08363099e3cf4255944d00163f0c79f8e1721d243dc028810301be105c11f877a801708dc0aa8213202e401c78890191bd2105c22782f101be002c4384213846e0554028878d04860914109827f1baa3e0c7ba844f10e2105c7c2427f85e209fa3c6c3ff0f1a46f47c28e51234646bc081844f12111e363c6887b1e8e5c747bd478d846e0bc4ae987990f5607fc9ec85a322250d8e37c86bb13ea1c8c2d0819d023a0694384851b0a2e1c14a13836305f609cc141944d0f1a1e6e391956507da17cc31d8039048627423c6c1a5050606749bd96dd030917ce39195650c761d1419845a18a3a1be428d87050d7603d44bc8281033e)) (q (ReplayFast.packedGroup 6 0xa2c13c85b72aca18ea179c7230e860d7c35342dd85a642f47d98f2f184a4322169c67105a50536074814c813710a40048001013608acbaf851906a202f4103c22b0246081a075c0bd011d026e25f842909721304004800101d6002c28385190afe026c7918fa72116334ca0f896b282a55f43cc840d20be42043d5908905e215ac8e5859f0b8a54ec839409b81ea09f414089792532006c04d81ed84a2048a04dc0f5050a067c04d89792c8a16dc8e58d1705a60b3420d80cd023e3ea40a2c96b1e49047e08f8f0505e6220c448411f829625ac78f882b13823c82075c4290982002406a954b01d65054baf8519024621cc12890731e463e9c5eb905f03ca507c04c877d0f2503ae06a954b097e10a425c84c10012000400585690a3203ac791908d1f4e2f5c845941f09021e743ed8ce30a7e06448418c93250e542a075c0d5000209f4140929912f2067c04d82850b6e345c16680cd00360374240847b15221f34aab401b80363eca04ec0dd09021f3454f401b9e5e429483587cb20f5002ebaf800980021aec38285170a16146c38486f90016006c04e800901d602a408f81ed077a051416e841707650b7622f9275088e1c8c1e284c51fea3fcc66a82dd06c63ef40a78caf0976126c35343c580863794028814926a625041e283ff1c610516223916b1c5e3fb42628411028a4592262c149199d07b622f9275088e03ac39181ed212e3414701909f14b63c9425d86a705ba418424dd44f282d0b7620b85a30fed07b622380eb03da0b7400a8ddf098a0f761eb83c5078e0ffc7d84363a80e13c49ed4015808601440a5894126a6501c1e280150f0a02c41ff8e0683db111c7d781ed05bb051491641ed829601444388e04823f000435d87050e12002c04e80090152145c28d801b01d6047c0f640a9847a08d411d80a8823f1c2428b8705023e0b74209841706c6552c07883bd179d0d8e1de917285bb0b741de8fec85bb0b74aa580f1077a21f208fc11f06c612441de8ff50ce23fba1b1c491029201441b193db00960ef48b84363877a38cc114c6711c6d047e11483631fda402c0aa8671200e552c0788e85009e047a1b1c05102920b74aa580f1023e0ef476842dd877a459c15fc67122d508a61de8e2e83db145c04e870503da124491441ed80021c1428b870900360274004851b01d6002c91c81ed0df21aec3918229057e33347d48fb70ce23eccaa5808501e2220473b8093023e220c25d86a71f6a113cab687850fd60f742cf85a3282e3e8a15fd239057e052c1a2849121350afe028804b27b6431caa580f1023e3aba114ce0d0ce2124470441eda17219c424890b4823f024c01e92d481d7035407280e901c212647044009813a006c00587090a36142c28b87050d76000407582dd023e111c35d8001025200240f68145a4565092004c14502aa08a4021940712821e1400482bf26a5002602880090162378a15fc3c5002a02c41ff8e22845338846678fde828b38048438fa7211e01440a5841710e103ae04e801b00161c2428d85170e0a1aec000814501d6047e70e908122463f648949127007a01440a484172aee08a43ba40eb8a2e146c005801b028a047c04e87090e0a1aec0008129092203aa0afc1bf207903ae4a2812d02aa057c1098239031e03ac021940726a61e1400a80b10bdd084e0af80510012378c7f08fe711623f7a0afc21302bd08e60aa89450472010ca0393530f0a005415f80b11c490afe0aa804b129e37ca11cce21112e40f2096ce01210e3e9c91485772115047e04e801b00161c2428d850b0a2e1c1435d8001025a111c16e811f1e923f64894849b045308e41b1411f8d7604a415f8155023e3d647848f571b9e3d3c028803d082e08a208fc03f0936378c7f38fdf023e105ca03877509e31e143fd449b8d7625ac60381ec85bb117c06a8498825b027400d800b0e12146c28b87050d7600040a2812d1e92448c7ec91290dde507c20b80510f3225ac16e83638482435a096c00b00360274000812c83db07b48a1840b228d07b620b8411227900662398213003225ac0f68de2857f3c8c8438fa713e6423a096c6bb0e0a1c2409485170a36051409684910bc1051606a849b19d504b6239821319d60514096801902aa07b2094c241025107b64b5804b1fbd027600d800b0df21c2428d850b0a2e1c1435d872300020f4c2608011033a509c08e82bf03da0d8c51a848509e217041f282fb0c9a081404e91cb0b4117062b585a1892238cc7f791731ec245b401e8149283e08f4b0944f19e4a380c84d8fa911ca235404980f11d4512161a28671076706cc7fa43638d7608ec1b18491077a0ecc7d98f2f219225ac2088c0721790ece06a80e111aa38221b1c23b07a6004439180e90ce20ecc1f282fb0c9a081404e91cb06c50ece33880e9047615ac1b1c3bd05a725fc20690c083db000438285170a361c24005801b0982067437c872307a60044a1386bb023a07b415fc3d300221c8c93a83e10ca60afc0f5831326260cc44e5803a857f194c05d829104c251bc01d8073093107b615f87050a2e146c384800b003613040f6849103663f8215fc6bb0e0a145c28d87090df2002c00d84c1033a1c8c1e98011284e00040f6811d08e613c415f927528de194c9b7829103d64c4c35f42bf8df20f4c0088723284e1c2428585170e0a) (ReplayFast.packedGroup 6 0x3426184bb00120ed4005851509f617cc00d857f0982117c28c85072afe06841418061205e431c70490b514b214942278b7280c307bc27d922910821d1403088f101de25e41038777002a014c0288fa4840f425c84f90610966380a00aca990eea1e0c3bf87fd0892012c1ee80151c05018606492e719cd00363a1800b0a2a15fc1da801b00120f7c006820700c257442f182dd0a0e54da030c339033a145428c806103fe0064115895700b6023c07f80a1056e034a0ffc5e1077a090a00cc1ff00320ef42424061833a0d840e98723097212fc2f6811d144209440ff8061197a19c465840618672018465a433981ca33aa103c19d0a2a081c038860b010a4cda0fecceb01d20384704407180e2186c33881fd2135081e28a85190a0e03fc103827f2ba2178ca9b82dd878a0cda13fcce700e2121c16e84b9097e17cc8e5400d8016006c1ef819d06c2074c3a187450a2a15fc28383b500121c8c574828304e618ec27d85f10c9200349159358801b07fc27d8ae919ce101c13f8c4f0bce06dcb1389ab001a39c213fc1ff19ce14142ef96270d3e003413f8338801b2cbc33b800d0ff11a7e0d98c428cef2bfcae993f9291119261b087430e8a19222f8c677090f339c2f8885d2192426c11f8486800b339c30081ef0be200142434677833a074c324c723097212fc2f68b228be317c4797461ba0de427c8478f3305e232122fbc0332c6d04b691c8ceb025a42022f9d645064a48622f7c1ad03663e7a2f6d4a30a5516de95185ba876b16dc00485ee836317b40d882c9076906c62f68071036233121dac2c7076a0b722f6c5ed176517bea3586c50c9a49cc19845ed8bda17bc33881b3200117be0d990028bdb42bc33890ac80e348e40fd908b00e238022dbc6c50b6e13049be45b78e861d14362859700360024391819d26fa19341f294270b6e572463d80770dbe47922f4c6490b75179e206861a8bbf179c2f685df187d0ece2f48237047e43ea001c00307650f1634a8c2c874b00d40c242518bde0f120f7c601159e141484f41b5829205547f7407d8dc61caa00dc07d0012000400d94ff02da540c4fe92992b360d44b22822b04960e943b185070afe4fcc20281ef031a06440da8cc904a219c42f7c1b7196507be00d816d00120004a7f959b00fa0e943b185070afe4fcc94c81ef06fb0b4c47988870ce206dc74c41ef80024fcc0b683510456540ca7f89fd2b36591494c87230fd207bc26184bb033256041be41ef880a07ba1d2c6e302da1c8c36087530a46129c267819923a226e431095808037030c00d42d3835a0e9215fc2bf2245006e9f9801a828b3e9c3388fb6823f423433890d08037002400d85152ebd006e169819113b2006a04ed6fb0625006e03e809d001615fc1698519001206340a685a1032202f410388730246093400d85ef023e064484b8fa90826051208fc191031a047c1db8413214517be0c8818d210e4204209811e8b4316840fd406d80a201b22e2ce97035e3e62169c09d05a623c22e0c1b71ce907be0f7819e8b47409c0e18ea08b4348a491c81e383c6121a2bbd08b13c6426a128c1b71d8239c47468eb90f963b7204ec25101390e960d98f9c83eb01440fa42518502276204ec0f50012000403e92010ec614644bc82812a9609f410388f1031a006cb1d925704a2591491487a9028a037424083a52aae233c04e8eb10bba2a6a0a2c18d023e0512262c0e517ad0b4e169888687672dec4818e91038e3e420fdc1fb1e5d01f6061807c83df06441408cd7029a0b74669414d829a2f5a0dac1b505922f5a0dac2dd0f1101f6004800100fa002c28c81ef036a06cc1d9929927e658a4b1343b3898a0df61a896d90c0506d60f7807d032206cc9f981b484eb06b47c941ef8012130425c8429097e01f400580bd0a320f4c008872300021d143a186a706fa067c08e836504ea0c540f7887f13b107be01c81eb28f207bcb7b85ad051d0a161b284b7030909d61e9801104fa4a644bc8275050a17cc0f685b686fb02f421487230502064414383b310e6566c0d9837d077a13c60d68f9486fb3e4c7ec8f091f760df47e444c5998a0ef41da912089370ef41da8f5e88f71b84a358ba8836b240c48581b51ce90b4e1de962683ff053c657409b9d1219c4746407d88521304004800101360b0400585070a3215fc05e80b705a65054acd812310e6081c03e946b0c02472c2cf85ad093611ec0c8801b051e03a412f80cd03fe3c94796840d023d11ee20880e908f5126e7d483b11f5901f605e84290a3221cc05b850705820f4c00884bf0972130439187450e861a9c03e819f28620d9408e928f030901f62bf83d3002210a43918191051609e42f9863b0b3e17dc03e841101d211ec7d48f051f463ec47d2888305e210344e0447b92ba07fc7928f2d1e3e3c5c0a5840d09b60104084933a83ff25aca0f840d0f32426483487ab05e207fa208cfb3037e40ba169c009097210a425f809b0016146416083d300221c8c00082d306a25604301824b0822573a169c009098210a425f809b0016141c28c857f017a081c169946b2396104416e80e913c6447a208c72303220ecc336950b11e10b4e21484c1097212fc04d800b0a0e15fca3c83d300221c8c3a287430d4e0ecc0cf8365023a21fc0a6953705a60f167d981c91d590ece1e98011050e))) (q (q (ReplayFast.packedGroup 6 0x9540754145a7c614143388c670b46053c3bd8055009e3b1a05ec1ab00de51ac05e86010d8a16da05ec06f2ebe02f4098800302c2141c0a1412994ea29045338a4d135a29ba05ec0bd00de5d7a05ec1ab18561d3c316861f078a16e4a35806f0006058427b85070afe14543a9928f080a117404d82072c7251ac202874f0cda18bc30f805900024f0cae7829106e206449f980bd011e050c1158101028a04a418782c5036b28fc5058a03141a26b45024129836a04a4162839509a105160a284c503a207f43bd8055009e19947694207aaa207fe0ce8281033d06ae90081aa83fb126c66041fb9d5a11bc85e41ef825a4aec1ba8c58824f078c09387e121c5078e1bc812c836b04b40d8c129036221ac4318825092e0d6c47a95f1150906c6987954715b906ae001806f07a6004425f816117ba141c3b1415f8c7e530403641459012073497f8e9c825b2cf46298c408253282c2f28a10823f44dc84581ab207d01be00181610d76142c03797230c522f72066c46508ba02fc24c408995622b242aa8abc80df01bc28586bb0006058402281430d420222037c7510a2e1c1435d80030982341a036c6b32ec500ce58f8b150aaa2ca2005ca8114fa155453f400980aa014c0278ebc800700040048003001605b41258350803700c41d2400b8006002400080cd001651ac00c809d06610066218929280170334001801b00121c8c00087450e86002c26184bb02625d7c283857f0a2a0064189931300de0684a9586a703d6505c14282e50456092412680330142100c036809b13b2028c0968577068a047c0a28671029638349ed90b880df000439180030e86002c26184bb0012006c06681312ebe141c2bf851500320c4c3a2818f04f609dc14493f1066e18eca0b8085049a4c8c1be88f080331d0c3a287230b2e1a9c0f58019034253742d7824d0c12572436f828480331c8c3a185970d4e1d1413b8289116e583c192899c80171d14066800300360024391800b0afe14541ef81d3033a0a24ae48129262e067414481d30e465724094800104f6028c2d0831312ae00642f081b300dd04a6362960f040a133c36f8a4281cf5654a0b82b0819b000c00d8009098212e4a0a81a504f60334a35847b239606c4214857f29b5033600d84c1033a06941e98011097e10a425c80030e461d143a182f3019a17b41448b22819b000c0049415003613040d2827b033a0f4c00884bf0e461d0c08e84b9284e0c944ab81eb0e8a10a41f583e50b66572401d805700e630ec24a827f2c4e0ef466440a983ae1cca051c33903f9026e2ef85e7235e102c8d1407180aa3252006c00d216642f485a90c71c12426c7d983c7089e08ec0a5935280c3001414e835505aa197412c86752e260d72006c05500a24032002d6af08f25bba001c003001a0004004801b02da53fca8183510c0601dc002400d8002002400d800302da4a6414680010012000cacd816d29fe540c4fe964506a208ac03b801b001a58ec94c872317ce141c2bf8c8f002a06749a7806119ce10141288cc90bce19c465881b712d6026a030c1fd2452078c0fd4015898612ecac0400d82da1c8c1e984b9085212fc008950306a21b8cac080770e9e001630f862f1891000e00d8003051a001400183b500120034a358601001615fc00d8015067201840ff818f05a50186006800500c2002400d83b5001615fc006946b0006001400080150c02067411484c30152057c07340158c02000403881fd03de04b4914818f014610443388345023e38343bb8242800b000c1da8009001a51ac300800b0afe141c00d84c1239606c2001c00b0a321454006801500060014030804b13b101860c783c518560cd2001c04b0005009694393ad031e30aa002c015076a0024006946b0c02002c2bf81ef0036145428c8001000a01840c78025215a426c1d590a4804b009410340618a2a1464478804b81de091416680d0800b0054006946b001614542bf8519076a006c004819d000a009605080ef048a0b34066401589820ed4005851500360f7c006857f050609cc00a94570c0500561e980110f35003600585150afe0ed400d800909ee003426184bb0982009400a8061009502a60548505025244a20afc2130369012e3a9845f2c7200040d082b30ba6182c11582d3009605240aa84f08097012c209815f077a41140df8fec80970ce411c82b7009606b46fa42b7a08a069c7f642398672117c1de8945047224dc49886f51175057e0af8fde85670acc1694129815204a2159c2130e861c8c2f987c70d4e08a4073832512ad08a62ef85ee842705240aa8fd90ce23fd2073c33901ce0afc02582291c39039e1de8339042608e200ac0250036003400a8061831e0a3200ac009076a002c012800d09821454283801b000215fc20880150c165744042806111e1028e81681bf1f5d01861ff80332c76033200ac1fd245248e44208345028a1ddc0288014804b006c005857f001a130425d84c30a2a141c1da800909f617cc0308025031e2ba44ec402583420a0c16984fb004a14142f7402589f61d14391802505662774051402581ce10142f388f32c4e17140aa804b0049018600684c100120ed4005851509f615fc91484bb0986006c00085f303de01845748ce7040e431c704909b1f6642d40a58243889e0d8a103c881136e1ddc4b140618002) (ReplayFast.packedGroup 6 0x2d6a2f0d01b03923bea2e2c63f2b825d8a29accc90f1d121e24386fa8a431604a2b43df87be23748ba8f87236246940a8947c87bf237446d8b5d14562bdc9dc8a90878b11bc77b433583863bea13ac1b31f410336290851f07bd02ae00193710dae4e9498d85170a3602ac39181af0d7618b430f80cd12be0fac18a8a690e1d06be3149427084502ae000827500064c6c30f80ab274a5544932932b0dae1aec3148723023a145c3169371025206bc0d24325853a00141b985c4835f4cfc1b0928f030a02442488ce7035e0b6c192857b053a00141aa88db11722f2a13ac003263602ac0c5861f0a2e1474317883d052507b613a962e8157147400186bb03da133c256814309560f1498d861f2e4255fc28b84910c5a18bc9b8812926561b5c0ce94632b1e03e403980ab00762404385833901820cd429a44b9a9ce023a0f6c0010dae000c98d86290e46509c25c861f0a2e1aec31793a5033a518c07c829105c2576c0f645df885a117a2e2d75d215516de3ed879c8b67168c5ec874d09e101a6012820500d116be21895d08b4743543a690ca8b43383c869844d219515de16e8bd9147619c427840d981b2037c6e2453594be293c29c8a2e8a0b4cb433f8a3a835f434c77f81af204113c665c90ca89a310c4304824d2b4d13160a381511fed12cebc184c108bd126eae18d36890f039463a44858ca60a4a23dd0231fd219c480d44798ce24672231c0c30339117632982610521108e30f96f2829b13140a641e583ca0dea208c0a919b507b6ac0870e81eb03d40f64407875644ea202c403127214d44ca4403923626c429c8986810303d492b807701010f7e040807705a10f7677d90550376406a1e8c90520b10ed638b8d22874b03d4040431985ba21240d38721063219c481140158e461b8c00a874886fb38b472c86711ca50da603c80750a450276425809c868b0d147ad4363a49e0bfa1a2cf8f0ce23e1a19cd1bf22a619c48e3400d81460b748458e090e1600f4006433589220b144a28b5316c62e041f8914883534c442e281a9034e3a12198ccdb06623a6c0d78fa0866306a40d38e8e81df03bc0404325a0363e1c4728e52863324b482142ff85fe248a187c96b20450bfe16d83bd10a90bce2fd808e85bb486c84842bf836e06cc74642b783663e6a075c6210c621172038c6bf11b203aa028c05100e10ace25a85f684eb06cc13a42b1a8ce117a141c28324910a2617f80e684830584120428582aa250213fc64d2c1d01160b6804484ab1884319829484a312a425a93732de90916189833684871884319829284831c8c0a186e32909084e4b4950283eb18949ca41ab8c3e5afa034ca4300d105162f285dd171504a62118404817b09dc9c1409da79250e4291409b85e22702044c7232c8a5a3c915923280fb194c231406f83fa2aba009c1fd153d000e00080030b06004c38488c28027004c285809a80d31b14bad803a80430084ab88184804b1b14a3a4013800605ac2c180bd00261c8c0008025098612ec260819300d10096001816b0b0656340124069adf654ac04d86f903c220f43538085282e0a32012c1d32402000c0b58583017a004c0d587230002026c35d851b0df2301c0f0883d2556021403980d501e60a340d18145023a01f41e2809d00de090442881f500620614012808900d222641db82128113160c955816b017a0d5400285e702d6078407980d5107a0b1467f8945192221c44b5833f1fb101f61469427282e07ac32683e50076029c149403395422a5429b8a968027000c2c180332402004a019c00302d6160c0f08085010e062c1b881ab039e0004900837f0ec61aec28582452d1e01f41c6957f025258ec0198088828b49d49b7845f0452505ca134089811218fc3b38a071406155450240338066051211cc6bf26dd00ce3b3811f0c7e00ca0a2ca451472293c2aa8a468253000c0e785830356065c0ca816b107a078404280fb06fe48043b1850b010e1aec122968f00fa1be40e98723000258ec0948325284e117c0a2412980020cdc121941724ea00140008239282e49d4094407dac7601f2122c195180d090e000823984524dbc0a242298c4a59c2034c0690bc1084e7fd81c91db5081e162835483fb5c1c2f28ad8836b244439e41ab8006160c04d86bb0e0a142c35b95e713a505160028129909a0d5408fc2c508a5026e5d88002808b53fc2914003813601140018001023e1c8c18c86e3063a180c314812f0e1253fc5ed861318d5047e39183d3097212fc008940c8137000402280030e120c840b092990e4613dc283857f0a2a1d4ca81959b06a20c64371831d2c76180cb22822b0496187c3168629080a4a3ca13812f0b72117404d81432aa20344080800902520da408f82c90ef6053c75681cd215904a6b1c8145061e0b1451f81290dea06d2075c03b14860f4205ec7050cf101beaca86c5041901160018161008a04c405e8142808b02f4022800302c2050c08a806e817b141c285975e80df0674143819e808b000c0b0806f035603ac2188045098604c40a1850709c617a4ae84045817a06ac037800303fa03ac21880bd00de000c0b0850703a6050c02280370d8a0ffcae840eb80de03acbaf41fd82c2081c25381fd099d081e0e9804503fb1b043b140eb817a000c0b085070a2a050c0988115033a067c14080590656)) (q (ReplayFast.packedGroup 6 0xc9b8800d00260204af3816700a201bc09d83df0b1a49d42f1809b0662063cb48409b84924c4c4e4406f80a20024260800326e2003400980812f0612cc2f1836280a3002426184c100064dc40068013025255ec09d81950e72579c2f1845f11ba037412040138026030c00480030026063402895e7001a4dc4065806f06310146009801583260022009c0092bce130400680030026108c22f84b3042e55ec247801500a24cdc17f405188be085c21187230662034499493b08027000c0068009002604ecaf3809b085a014424a9503006e0cc204dc00326e2003400480130196579c2c6857306324cdc2bb4013801200340019371032a179c00694590ad200240c381950986000c39c957b0276579c260937106720df4424809b0232049c46e80f7002619c40f19132824f02548d4844f2ada1e2c3ed8cde8233000c004800d28b2145426184c126e209fa07bc1bf2035032e21881db0ede17c2028c42d0bd500360018009001a032c9958050819b0f148d640518dae059c26180508197000c004800d0196579c99594392636178c31493a50dae1c8c26084c30976145c21186a7289a0cc40c7813b06ca0c9427840cb82ce145c41e400d8012000c00695e703264fcc022c18d06610036004800d00064c6c317861f031e0a4a006c0032636011400495e70c524cac9d286d726e204a439184c1098612ec28b84230d4e124418c85d3027606841af800d019607b2006c2d30019032e426800506aa19bcbb3404580064c6c317861f001206541494037831e0ed2010cb1506e62ac2004c021001201140b0805900064dc4066943d0286554401b802f02322cb413e80cb0a5a5c24140829f03fe24d4abd9299004a03740938aa70ab22a92004c04501ee0334004957b2aa2118a07bc021001201be216865e8013033402281610042000c9b8916f287a4fcc18e832b006e0404596800900de16340a681db0a460d1416e895708125c32037c0450dc6000ca1e87b922de04643a3862912d200849f993710c3e554419380cd032e1cecae78019000621243a386290c3e4dc4391942723d6070c03740cd808a058400187230dae4c6c0a186292b55020621891e680a3146c0404045808a030c0104045800601142f180cd004201449b885e90b1a076c13e80250b6503d60db81b31d1d033600180210dae4cac02293c928721aec040404581ee10b40018021019a0144022937102524fcc24a8535088e134422d82bf0bde08f407280f481ef000c01080cd00a24dc42c681db27e615da07ac0f5032211142f740f5871223cc47881a9029e250415b40cd819a008407b842d0a2e1262066c00300424fcc02883310aee0644385850480a30084061802101e6000c02880cd049e517a066c003004203cc0b5937100a25114a318581068a062409493f30bc2226c28b800113f60d4433880e904560c3a028c003004201449b881290bc605ac079819728c60624066827d0b024dc48f4957f0a2a03d406e802506120f440938ab1152214e455340dd91b647e2066c6d72656147c06689790d2a0cda04ec3b722f50146010819701e60624a3185690b020374001937100a20064ae7945a80a300849f9800326e204a41a285e1109204144fd80510ce208ec8bd4051807e014444d84c50bc20274240877a81bb0084079851728c502ae10285ba813b236cb0d80dd01d23b32037cf0103de3b7a022c57301ee1632010c0030e4601bc010916f0dc6045c0d787468043011400185e300de02ac001937109a249d43279373008a0b04290809d0b1a145428c85d908e6123c0ce81a5000205bc1b8836100420b3442f81b1057d027600180ab013a011217fc5352c4e0ef42f74045808a01bc29080030b1a123c0ce9337090e06942ec83610ca610b428c9373004201dca2d862f18920bfa022c521015615cc02293370339011600180ab0a420004022847c8a4302ac001806f28b21484a2d41b1825a18fc0d886b30b8917c624a858c857f0afcb2045ef9f72072475945ed9d9a073489d45e9885a5cda2f1d75325ca477a1b1d6fb0b6501be1b1806f0156000c04e83df8b1a1454b9b436380de0f7c1b140a5a2f602948aa43638156178c216806f0006125404280d501e200041b145e3800601bc055858d0ae6178c0ce884b269d178e001937100de02ac2c681db0aee0f7eaa8819c813703845d5406f8156516400085e300064dc428a806f034655448f4957b0252068cad8816b2532077c4bc937123ce212c2f088db05a208ac124809b07be32946ed45e380064dc4094806f015655ec8f4800103465544ad885e30bcf006414645e386fa0ce41efc5e111b61134120cb5d15220de4b4a406f871605ac2f1883d0a2a000c9b880ab23ce000494c82c10316074c1b8957b039e0dfc13d804b004a58e4094806f29860904080884b287a12fc1c683de80df178446d806f1e02416c0dd902280df4dc4096806f286e21b43b883c3071a50f22f1c0030bc621bc93245e38156000c9b885e300321804001864d052218bca2d45e38006212c9ea800326e204a4055957b068a062c42481050002074c27b85e304821ee4a1e831d0d8a12fc1c6963907bd178e19c837d13f6178446d844d0ce219bc5ae8a910dea2d6a093c12721c911f624382fe8137178c240847d22f243f47c6911d02a2026a2f1ca911376) (q (ReplayFast.packedGroup 6 0x17e4179447da3fe11f2240c5dd0bca298223ec2630ca206ac0fa863a88f312a42654467a9f626ba0f4c65303d1116e8d684d9202d11162ea8c14885317ec38941298c7a04a2213c4270ab6155c5d64427977615845f444178ba6170a208c6d50d9e31521f9d1f317f10f7e35d851723e60fac1f943dd8cd659f21e2c8572cc10e2e9e48c4a825b04b462243898d32133210ec21d0bf658721bed1f326d208141ae437b892e0e3c30c96ca86c719ac11185d086bb194c4894345ac2a455a17ac5dd0d9a164c38f86af06820b54b9883452c16216425184a50fa21f0c1ae82f504ba096c1bd43458d5e1a2a19ac1f306690ce62ca84a110a50cd68f98c0486331a6c38843118e4a12a446843038db21ae4a5842dd8aaa2f1a158c04f0ee50906120913a854b2cb48e58bf685130a2424842a1846208ec88240d781b2035c7594289a43a50ea041c08b0106126213fc00f051a0c0c1a84097918e097ca434095812a025c6e242758992109c9c741db8dba076a100c63f274d07c610081f0848f290c9c4803a8157193405542458c861ac4bb442398ca607d440c846504ca098446c41ff887a12420f7c6ff0dee1a9a0f1c4a90da5076e36494a8838f076c23341c18d764d9a0dec261007506d6b3d86dd0d7a09120d8d40d2e5906be35d938880df01bc1ac414d8022113c2248c78823300441e980c3042d03d680990230b7e3f5a077c42d092502a621485de8103004420b840b1b2501be3e987c5260d01861c79702809735144de401987160062012c05701dd0066000850b0ec6143428480f500320b041b888eb009601bc97a928d26e20a0413d862d01020dfc03e80252c72168c05481ad00c24702037c01911d6142c28687630a1203d408c847512520d840374119803223ac07a957f02322f320a2c46d08d23aaa08cc1ef296d03de31f926d18c103d6a348018819709d4b1540bd8c7e5704630406f80de0ea2053d11105420a9476140a58396073474740a3814602940de81c11d1d029674d81c71f41028e77290050376413204dc7f307ed02161b188f103661702038c385062500660d780190b32165c0388cf10a161802038c01900220f4c0d7842d0a1601c40cb82172acd01c66d58d192d8a15bcbc4406981ea17ba00cc0a3003206bc285897b032e01a4272819127e609fc49488cb0d8a18042d791c906fe0ea2034c019032202f200cc50b01460584038897b09ca137c02c8069014a062c08a818f010a14ac25b862d04524e6400c40858a12029c3058601010a091c2e8861f0c5e4cdc04d40a78d8a4f5c2678a21030a16b4053809a814b142c051807100d202944bd81af0196563ca3180850ede4eec9b891c927ae0ea40f1829e8197000417f819d04fe2594188829e80d3029428580a300e225ec26f8059035e0ce405e818b022a0b742b780cb031e000428484f724a605f429584b700d218b4ab293992c7202a446e81b081970ce42b7873d000213945e6874726e21d2c30f8885063a49942ee8289238102f60d7807101460ce4285897b09be14b442485250712563c06e83350ada2ed2052c0a300e2030c27284df00b2117c4c584bf290a264411c40718922030c28580a302c225ec038818f014a49541e240a58a16028c4bd8071022a07fc000837f0036061408c80ba80e3526426f805901ee06740f68423021a130c4c880710d7e02f405d40a38a1606bc05280cb0146065cac79463032a062c00080d52a060f740da82b110a9028e06580a50a1606bc1c58145014606449f983308147000417f81af0026063cb4f84f7035e0bfc05185d3029a0a247dc85a12122428479a866f047625ac24181b0851313dc2bd873d05120ac61a08004851338e4895844d0cde06c20a6c14d219506c639e8b870dea2a5a0a2c0a5035e11ec2698319031e0d14a0f87930f3e04fa065c0a50a1606bc06581972b1e05aca31819503160004042950324aa4eec19c814507b9032e052850b0362030c06541b1814a06bc23d81b103220c620d8c4470146117c1be84c1068a503ca0f40a5a9321244216850b07be066425384c10262130c0f680a5078a192c8f982b108ca583c03986bf0dca5aca052c50b085a0f7c93a84c3098204ec253818f033206bc24c94510362540c052841103da1b9414481a887bf000423181910a1610b40d784990362540c23e43c5a8a24eea1c4c2dd035a212219dc6a506750d96740962c86c705bc479435f8c862622192c55310710c3e205888e86130dd4b02413f828e04fa17fc70b2b350b4e2bf8626857f057441e407f885a01fa06fc0df112d0ade32b92ea855b1b94641429fa2760714821427f9a3606b467e4275836606dc745424188f2466a104cbcd0aa625ba103c395055907feaf7849083df15b42b790ca83db188c31a846483c7081c39a41db849a07c20d8c0f128cd06be28580030ec106a63299304829b06cc80d4145868a21241be84c5280211340718bf082534e6c2d341278d8a523208cd451092249d4106400d828a003207fd26324d227e207bc4c129ae0672068c2090049032e329845f28de5054148409b81fe12e2037c2cf059a023a028c7c90a5d004e0099031037e3ee200ac0f1269d004e0d68274801b2e5c5c7400980a2030c02880030012579c009801527e613049b8800d010217a41ef8362802b0054028c0090982) (ReplayFast.packedGroup 6 0x2f0205cc55f17d902c632b96c6815b50d447a409f8c5a110c63685cc813700340d840998ace2eba048c00d2b0d020634a831880f701ec98c40558ca60f7a027c4ab035d007e32e801e809b1a6419d404b813e0f2a021c66b043900963258c8a803f0e3c926401180820792006c00d03a6064c4e7400d803e1664012800d00b6017425f80111a26511c4d291ff13b614ec08c892480230464008800d004a010c039807904aa012c24c814c80970034008802503a606348ff929d026500460068025003e0a1400884d306d1010e00f800d097e01cc03c80251b5212640bc4011803e12fc02e808100b2032402d804d0022010c6708d411b2236a40a48233078e16fc04d8768801b00441e9800d017202b44ff400d81be003401281d302760764a9580ef03a50036025804f01be0534006404f80960094008859d0b36074c1218d15018a04c409d803b0122013c63f844f01621e2c3ed856f003e165c2cc873d16fe2e0454b8d7f0a7d013e2ce859b009d012e0ec8025003e00441e98d1303a6012c22380eb042e5e0c9228cf700aa069c670405589a600446b686071b2202643fa846f1941012e0ec81d30b3a166c02581f700aa03320fbc2d31b5503360e98d4f2a1e268a025c1d9009600942628da9003e5e22025c01f0b2e166496c84312abe268a012c01f00220f4c012805b00ba12fc06681d90afe074c1578447042e34645e481f72a1e012a157c0cd004a0a5e039807909290a16bc6801f097e017402d80590b3236a46a08d9113aa130a12ac01f0b2e166449989250bae2482066c02500220f4c075805900ae03340bc800d0892315c687417980ae017400883d301d6007c25f8d9b19461124699890e819b009402b805d00b21a5c3508cd9019a30ec4a14025a3fe0764012857f1a32090c0bc81d9004a18c431085990b360a142008285091e00441e98217088e15fc31886a10a5610b42cb859903a614649228c71045607dca8789fd1a8a33ec9848254850b15fc2168011050a113c32f8c80850b007c00696c483ef03140088d95050a35a20bcc1d9004a15fc6d5402583b216642cd81f7048605e400883d301d6007c2cb8599004a34546878d0d089211a45ab8b550bae2d6a006c01f0b32165c0068b8d2d3a2e52012c24302f200441e980eb03b215a435085970b361a4428396f70a3203140088025029a11249228cf5034e560c66e40258c621a84295801107a63624075801f0b2e16640128d9b001a2da45ac855516ed009600f80110b2e1664012800d1b260f1cab7880507ad09562928c10804b007c00885970b3211240128b8d172a201cb4e87eb28da364a121c01f0b2e166430041f78a0e2cb20bcc1d90b32166c68980c502f216340fb8d911b3211a46d485690486007c28380090eb5090e00883c7003e165c4d783f50bae2f420bcc01f0b2e166496c84311aa2557c1de8d64804b1124245401f80220f4c31886330c42076400f8243004a05e423282d30525090e3108025121a090a099c403080a4b4429d8914803f04cc12a807300f20764668801e84ab1884b9082438266007c00883d301d613340bc81d3030e4a74121840525a2053448a4243826601742678057002236446508d9918fa0f1c14b417982f2007a099c24302660c3400f8133004a1a8c18589cd03a504ce0ec801f0266090e012801f048605e60c981d28267146c41f4025803e06540e9401f803e54bc01240e786e623a2012c1d302760094a9580df83a616742cd80558262013e05b803a803f013c0ec86970d221c240b6870b049e074ca878055085a03f400f807f15a6012e00883d30b2e1664984804a80ab0764384870b099a037c0ec870903a6543c012869102da013c34b851b00a9037e68c8daf1b3e36ac2bd89a080ab0e9412a404f83b2013c012870913e1013e01280551a31009600883d303a60ebc0e9830123fe076407381d3004a133413d85990b36142c596804f03321c2438282d30102037c0a6813b006605e413d83710b2e166448d8b7f17022d8c5c38b712e764c3c36a8719093e0abc434813318d2359c1758d2e81bf063c0088d131b3235941d98c7d19ee055422580de804b039c0e981d902ce1a5c348818f0a3600944d3849a899f004420584131b19039e00883d303a60ebc26681d303b2039c077c42d093203bc039973a875f066410b4301831e4a72073c4cf00220f4c07584cd03b2142c0738709134629dc1d7814d060247fc0bcc75f00122e6c495853702f22dda1d7c19903a50c062cb8599075e2e0a073c4cf00220f4c07586970b2e1a443878cf11b56039c0e98199029a0c045c644cf8b3207642cb9501049a1f1c0e944cd8a2e0762180c01125f234c2027c04f055e2b8a073c01107a61a5c350869d0b2e1a44125830101cd01566ab83bb1ae9013e02a804f193113166cc85751a25130e2df8972897f01e403b9764897357a4a2a95ea8967290c26542a18542254a244c1ab051a07d492e820c87eb10341fa936b09111296a5394d2894712a49c74493803200221c4c68d0711109614696d505251006913840080f715f41e687d7084a01ea243c4a72a9e2b4c277445784660a9a11bc237047e43fa06bc0d901ae383a1e5c45707950a2e2bc949a84f309e4145863a89071a3434984ee83f7138426e40cd819a11a42368eee828b05140fd42f3ac3a))))) (q (q (q (ReplayFast.packedGroup 6 0x44ac0a8915306560c9cad482a10f0a017c3bc40a1802a26a42f64097851a06ac0fa809680a702848958053032a44cc193840680a702848958d59021a057408a923d032604bc1958e2d22a2454c88282a102b2014c01e815d002a1e44a4b80d501da453c76692fd2b51045689d80a1225606541d591328143061c821831d038a44ea00ac1151fd20054095915102b244ac18e80a0825704ac050c0a1053d04ae00a81151fd2141caf3831d1eb6054489540a1802a04547f480a12122061c7ad815122560c74ad885ec8143055c00ac0a1002a454428381151fd2325c82194c3005e070cacb8ecc802b04547f480151eb6579c08a8fe9002a3d6c18284f709a6161c2b4812b09fa102420e8c6f22aa09340c98195051904ae08a8fe91ab2061c8a990430a4a056c0868569101e1ebc29e923d032638b42279145050a0c9c14f401589ee162c09584f7022a3fa402c85690b0e229c8aa841d027a134ca9f84fd20862054407831d0f661e54190913b220a08cc09280170422522c14c80151d9904f68aa841d022a3fa42b48c97208654fc26a914908425084a61412ba25604f4a209043060a04ac177818b226509d62538274860b13dc2c5413da25615a43ce88172baa1e643d5813d22aa04547f48037212210bc0ae80fb18de21cc126910521ba0bc49ec413d89ee161a08ac0a1022a06fc8214115822a061c7ad4115a2a604548a795b11d9a051c0818305280a56a208ac5690b02454409e9145082a0452182c1891c5904f618283c9027a4904b6d959c860b15a42c091512292103c08aca3d1eb606fc0c390428143424401bc03703663fa201bc1cf014206dc0d681b91d9a410c89d831d006e045418e81cf076a0d8451082b3251e132425493732646021c34140a1837244ec1828161036e06b47669043022a4f14a4084df27e6452426981b71d9a06b482180a1039e38b41da81d706c20614295915326521f948a7430583720c7489d41579ab2055c0aa8149029e45448958fe9060a3d6a173ceff1dd60c3c77d40af903611ac40d80ae84db098c1bf95c723c205fc104414d89ae3fc2054c26d06fe098c41892850492030c39382e701fa053405484c9026e023c9a1943885cf10b4173837f081a51fc01892850e4e4a7c131883103d6030c22f841f27d6112a20fc42d05ce1034018826306fe51fc9428727253e20c40f381eb0186117c2258187057e23ac20f444b834a04dc142935700d110b6173837f2c1a11c220fd45d066d02a605489c902ce29740d242e786fe098c41892850492030c17381dd0cf631c41f3845e85cf0dfc1318831250a09240619623026e31c49c6845e84db18b41bf840d04da4dbc94282b506fe098c418824901fa0b420bbc2e702ee47c2206c26306fe030c64493ec880b00044d74403872a5c9a1cec51100110aae1ba82ab2ec50d0e379834307810e0e02c931c8607129c3eb86eb0da21aec181809b0bea131a181c6eb0da21f5c253862b0d764ab4263841f24820fb418183212c3d0e06358976284d31904b24406180c22db41348b6f07020e4c1cb838315f10e060308b6d07021b0c549438180c22db41ce84030eae2dac5b4826916de203443a88230f8a1b2c35783412e6225242e98b6524be0e040f9895915f10e0e1c18a2c88070184b848b6c84d30e740308b6d2d9a100a030c269081a2dbc394806084d32da42068b6f073a09a42028b6a84d30004549943710d2208c21683412cc22d9c134965f145910b62068b6f073a1aac3598b6b15260d2c03144278d561b2cb52440d8ace2d3a1ced201073a2dbc4f08061ac7601821cec55316c5018657c8a2d071e2db41ba806116ca190c2138b6b081a4c3c1ce886d16de1dc420283c303ae2d8a213c64306ea551c43588252c0e2da2030cb6d145a2be40308b6b081a109c9288a92884f2dac57c8b6d06ea17242e98b690cba2cfa206c40d145901865168061081b0b145b4406180c20dd4206833d069652b4549406186ea174c5b495bf108a1f443b685ab00c1103635c972d081a2dbc1ce863f16d110360048b68880b1d544258a2d08065b345b487b916da002457c88b9276a2a4a201cb4f0aba2d821fbc6db0d76129c09943f58b22179430e40a7814e44ea1efc38d23dd017e20c840d082645448a4914500be06ba1e6c3cd2d3a29ac2f28a6c879b29942408a62837b09940de414d88b211540a640ef884e03ba1e5c5590ac62eea06fd5b701be157cadb43c586ea0de454443b38db612c412a43af872620321d2ca55058a306a1b4cbdf058a29021a2c4a72d1102662b2809881bf159c06f407b879a4c64129807a801b003425241fb801a07ea13cc00d04f10a26006828883b700340ed41ef801a07ba19dc00d2b150a0e0068282842700341094319801a2282138c00d04e10c3600689ec825f0034097430b801a26d2182c00d2af10c060068aea85d7003464642d3801a595a157c00d16450a1600684bc84ab00344b8411d801a0472121c00d060908760069580842f003427441f7801a4ef20f2c00d277d076600693b083a700344b441b1801a52f20d7c00d284d05e6006885082230034088414d801a18ea099c00d0d4d04660068b9881d70f1c1fb40b9817203aa077d76f183903ae60185591845037e2b28ba4819b1b342ee83450cc503261e280b18d9a02c2062cb7d08ee) (ReplayFast.packedGroup 6 0x3fd2065c1c12402015c02c820b12c2252c4738085042223bc0bf89470a6e032a108c05900ae02144a58029004e0d4c0c28c5b0a9a250a105c1c1041615444c38c5b0ac625b2105c1c100ba01642a1855512da1b84aa741c1a40207041c1850711be1d720e0c1c10ace07be2b1898283c712a4abf9373005a01e42c48187271d07064b381c1129606344cf41c18ad211d20d3c05d00ae46bc2378ef88323073c1e1418d8a0e0e0a02fc07300ee0a64162805e81374dcc25787250a161aec2be87d7013617d40e0415ba36e078c0e095e72a6e116a0acd45d2716132427586c50ad5055e2c3858b030e09d2006c4df0019052e2b3855d184505261df92830e3904fea1c91e68257175c9a3833d10cd03ae35786ad00022b7a073c52f0a5a18b434c874680472cc4a2d80210eaa4dcc0118be3173e2d244d7864108ee58ec53a8045909e5a2a011d373004201145468b45162a2c141a0864108ee58ec51393ab2d160b140114045a51e55fc0b79373004258ec9d58045068201bc1ac81f3092e1f741df82c128620644114404595da2ac45508a13109e2c3a010c103004204ac1b980450ac62af2022c12b027e5a8c08180e701d612dc01a803106e2487cb5886e10eaa141c99380452cc9051e2ea8128827f040c2a88020827b505c0f7412b82062c5408a85512d4504560818b1501d604ac37081148257040c075890706e204ac9478b45000612a43aa84b7006a00c40979327008a13aa097c115162904ae58a96b1022b158c58f40eb81d6040e081837506f222d41b88a7d022a12bc37096bd0aa25a8c25b921f2d6200d43aa93270a0e0114bb5411586f20dd453f856314f90426181857c820703ac1bc837514fa03ac2b3922481d703ac55880eb0ace027a075c373169a159c01040e1a44a48ba04fd22515e901161fd95ef095e12d4392938f008a5bfc04f86c52c69036606c927915e503662798ac701b25ac455d40d981b213cc56340d991c6480457884b724f22bcc4d7928f2afe000c0bf8a8b01b21aa4358847915ba063c0c682052c7d0366155966a81ab146447b40b589da120c25396e504d5014e196805281670e641c88b06815f075cb4640a187220d6204ac23b047e19d2022c6e92f160baa01fc4a903a500f62858008806f00dc76f80591d1e00f40c5812a807b01640344037807a3acc01f81931ce60164747803705d226043cc87ed00ba3bcc02d8ec3005a01e43e58ebb0416030c1f68eeb05ce01142644037807a3acc01f8189032639cc1b880371db2016c76180591d1e1f2c75d93132e120254050885b120d02861b5831523e1025601e8eb3007e062477f970901860de447488bd0a7255fc464403f807a3acc02e8ef31b8a00fc0c38e9b1dfe02540508eeb08160f1c22783d70fd61e1405940a1807e04ec02c8e8f007a3acc01f81871d36042401b8ed900ba3bcc03a8077025e130477e84d90b8d00fe6e2837100ba3bcc02d8ec300b23a3c0158e730f963aec01f80a12626576c9058f010b7e594c46b837913b5028602c8e8f00b63b0c73987cb1d7601cc016807700f2329c17489810f321e1c05083ed070e000422380b51036038422a801504e20b444f48375056a48fc47f40a19ce60164747805b1d861f2c75d80371db20bf41b886c6807f0164747805b1d861f2c01e8eb3007e0ba4050403f80b23a3c02d8ec30f963aec01f9312814301747798eeb0816016474781471b8a00dc4c087930f321e743f987870fda205c05780451dfa136425c850101d619141ed404580ba3bcc02c8e8f028e040ca3e84472ad100fe77580591d1e051c081805d1de6167c4938124807b0dc40e7803f008a3aec06a8dc501b2069401e93130b3e0164747814900ba3bcc02d8ec30652028477585b109823c0477f8efd0466136414540a180ba3bcc097803d06520f1c1ed877f0eea02841ec40d5808a3aec13e83bb0029011602c8e8f00b63b0c02280d50f9639ca06ac0591d1e06340d38e9a808b0114775805b1d8608b402080591d1e052402e8ef3065203643e58e73025e130477f8efd09b215e4197404580b63b0c11680591d1e052402e8ef30652102c0228dc501b221c4050c44f1dfd01160e780590142011473940a180b63b0c02c87cb1d1d00fe02d8ec300b23a3c09d8e73007e0364072801504fa1f2c75d403f85d20164747813b1ce626043cc8795007e05240e78371006e3b6402e8ef300b63b0c19484571e02028475d82fd01aa1dd4117801504fa069206ac05d1de601dc653840b081e3bac77e85b1283606ba050c2e900b23a3c09d8e7313021e643d5805b27b23b0a01bc0591d1e028406a8115006e39ca097c40b081e3bac2608efc822b04ec06a80a100b201d40398077118a1ba424340d581aa3aec08a828704fa3b7c1db8014822b0ba401580d51d76028402d80591d8608c4747814b00ba3bcc1948dc5007a0454739813f05de1e8c76f827b002a038434082a708163c04aed8eea822b016474781151d66061c095c1bf1d35045608a83b91dbd045606a8ebb067a09eca6a40d580b20bc41768e731dbe06540c7833081430164747805d09b63bca02fc2d1002900de3d0813e802b00dc848801513f600dc84880151fd20724ad88ecc80a70c9c097401580a63d6c01f815d002a35644d483291d9a02843c8949701aa03cc18e914f1c5a)) (q (ReplayFast.packedGroup 6 0x19e00b8fff00ce563c00b969480cf06cc8554053805e014c00b81bf1ffd014e0c3904a805f42ac5d38017802e42acb5081b9035a45fc825831d15d20ed200bc053232200bc00b918f0ae2019c0c3806b08d211b48c38edf09ce03b49ea93230a62212c2c38bcc80d7019c0c3904b00a6464400b918f083215c40c991931c7a113407192c52ae9019e02991911eda054c00b918f083215c401784d309fa203c3c1806720960624ad88e3d1dbe56a48c94067a3223db4269918f083215c4a9f401784ea00bc029815d00ce412c0c39357031238f48c88f6d02a613240ac84a708b211541f08447028a13ac200822b2b6216f410f8edf221e56943c287970f62049400b821480cf00bc0b78113232615a407d8053232204047b6806700f60434292802f02ba35dc0c996e71c7a48f403582852306113c5bc8a95038a0d048bf831d22bd01ae19382a080cf111c0299191005e15a48c981011eda1494269853d103e2084408878700ce55d40c98e3c80cf01ac03384fc82030484a20879d02b21f6c2238cde80a7014c8c98151192e412c2c0918f0ad235dca618101022e070c8c181af065a0a860e2917e8387579c7b68525089214f40e2881f22fe1e5c18e81c282a3141c029c9c51c7a014c0d180531eda00bc271918709ca35dcad88edf08de07348bf831d064e0cac15f915f221e0054150815105460ac420581af2305014e6bb8053030e45fc0e2904a805f05740178142838704940a8915e805f325c825802f2b2e070c76f43058416559a17ec6e125010566253815885e70bcc5dd854117590bce2a1854917d10bbe37382ed85c604ca0abc6db0bb5038608984b502ad027e070809e85d7064c232401d803a547a173c4a904390ade2a3855116150ad69008b32855b1acc355840501b1050608a8a1d02822864156854b14510ab61288115143a0bac0a08a192402289c1568a0123ba0bcc42c42ad807e094608a82e7143902fe05f8036822b04540a08a1902460ab409d86c9292a145412841158282286408a82ad9436155450b411585d60ab451496cd144e0454500814114321b3c9479373142e189431c8a150e3a21a441197310ba6288c13785e511ea287c04486c507d216d2156c1411432158450b414185da050450e82e705de050450e82eb0dd6288c394853b08fe0adc47a8a170a9e5d34514414185d6288c0a08bf50bca287c50b87290dd61cfc3ad85072672156c50d957f0566055a0a0ca1714460bac3558a29094e0bf4283968907de1bac06488f528d60ff41fd86690dc24a04391865b11a202440a0832b14021b140de9645056a0de42e984fb2bfe057c15684770176285217ec2eb0682074c50042f38eda4e5c177d37314290bae5128a1705d6159c51442eda402289a175ca1705d62874976806314460e743aa81ee85d70bac2a18a1a85d7026c50c8563142d0b9e50d8543142d07c610c81f085a306040d742b58cd20a9eb22963527bd07f60fe80d8853f0b141e642978cba09641fa419b87220f02088c111023a066a145c1a10346058ca4b428786822ae213ec2d70d92579c191833a84eb0574a4b427183ae0e441e083770fbd09be31f86ab2dc20fc4419883501921db44239763076e455a123c05903b108fe0738b410b16061c23c4027804e0df2054c027015106f601381bc8477009c1d94239804e12ca119c02705e5015601380548463009c1c5422f804e5b3a116c027048d0846013823880a3009c028420b804e19ea0f7c027114d078e013835c8383009c48b41bb804e279a0c6c027126901fe013807e804b009c0124181804e31ea0a6c02718ed05160138c708247009c64340f5804e12da065c02718c5023e013818080f3009c27f4077804e22a203ac027189501ce013826e80bf009c94a405d804e2b9202dc027107d016601386be80af009c521403b804e00ea01bc027011d00b6a609546805706cc75340298c7a5c12013c0cb031a267c01680270052009c065807512ce00ac2bf805d00b213b42aa8982805b0a5c03a4029a6e6266a013c07500e601e401393730929009e015807700ea032c2c28029004e015c02c8185010900ae065814d00ee06ec03a847302460dc41c2884b0dbe017402d805700b20704015863f10be00dc02f888b113a223435982d502be0e449ae85d301e900ae4258029004e00ac0168057114a051461c41238376212c0f181ef06ea048a0f7c9e900be22ba0f1c05700b25a520e0c02313d2265448388af12c20b141cd41bb80ea01cc03c864f092905360658967031a07ba065c07500e601e424c407580ea0534065805d00ae03744b340cb80ea13d4065805f0ace225207ac1bb01e9032e0658954829b01d40a641a78a0e00220a6c029004e00ac01680cb1872212c02f889480ef1b8c1d18076828b031c01b4123911a017c47f40cb80ba015c06e407785be4b2203ac1c10dbe032c0a6807513ae063400181e312e615544c640758382032c0a6820b03920704065814d0ac6015c02e81c10196053403a807300ee01e43aa8123034e11a4778820b04220e0c2c181b3028908464bb85dd12f9069e02e805b00ae069c75f85bf1dd9082e02b8059041611bc2348e888417017402b8059201a11b4743414d80ea01cc03b80790eaa048c36f805d00b225444aa895b0bba06340008003128623041a88341029a) (q (ReplayFast.packedGroup 6 0x1c8c18c8507020e1b1499c938b153a0484b4b41078c860dd456d9549254204f2072ca312672298a058c3752c7602441c88755135e002c391954710c6125c0588319141e0d640b78175022659e2058c09107221d544d7800b0e464ee4b8583190421024600589e10ea61d54048838f0162039431f93b9042a0362072c7550ea62784058963b004607f42ae81e68163002c391831881231c8c18c963b0dc61c8c07280d914261aac1ba84a705fa141c1a2976307de21ac41b80b1141a19a4a358a0301220cac2ae86c52e9e281c07a928f0c7257fa072d63b01ca141c0fc40e5ac76008c4558a7503fa05d408b820e801758ec4f087530eaa002c0cc8027020e080c072800903f31acc31f82d506e60e449ae816f02ea07e4abf8a5283f350dc431849707221ed412d861706e61acc31f82d526ba21b43b888690f8a0d0498383bf07820bdc11a81cf2aba16243cc84730f5600b42f281f8840728142b18a02820f009c08380d90406085635582aa84072af401185591591041eaa487d910da50dc072c5fd004615640fe40278ad226bc1c880e5004e008c5fd85591835009e355802715720a1cb5b87c10c8e190c0f983f300c1009e35583750d9e080c3238643020e5a34108802726f20d6a083c2030c86191c36786ab06ea073c10a835b0fa61f643e2882310da1bcc397802705aa0d0430782f7093e041c2db853c804f2a740138ada842b080c32386cf0d560dd40b7821105aa0d0439b860f0c22127429381210a5a118c5bb421182de55fc0ba8ac484075c2c9dc816f0ab255fc56240e594e2283c451889f14920dd4359834106ee1b3c3ef885906860efc1e0973123b6039411e841d0f7d0666005839103321d5400089af03a6002cb1d84a9040629242ac8a508407080c32182090aba15645d642098246304a101c2590d560dd4aa38863092e080c8ec8bba84070dd4b3a819f87962fa20ccc00103a61d4c25480b4827f2ca4b4c8a8080172784b1d81150ea61d54005933f16860b140cc820328d6180c47a862d251e0e54104819f0bba031c771813f1d89080e3aa875313c258ec08a81991686080c58985631639082659385591639080e1c6819f0ac62c7cb4c8a7e833f0a6c58a419993c200045a1400b93c255fc005812f964a1574588400b93c21d4c09789e12c761d54abf819900162c9c2ae8b128017278408a83952afe5a64005419993c200041e58b1a8097067c0ce819900961322071c46326de030c22f843f0876038a0fecac914aa307caf28b2883cf2ac45f18a412bca2c52016c63f0059071e32e865b1405012e025827883831b642e741b582da1c2c33c41838bf2022c043866b07ba08cc1fc8223007505a6185827c82a318ac15e413d86821aacbb1872d0e3a2e3430a8bd105d2030c0548b3705aa0e441bb83570fbe1f4c1df87c5058225640f98229251e1574609412da6de030c11440db81b65d62077c347069200da071c18105090276253830c812f29e40638be4811f4dcc251408184be0a4c311809680d7098ca65800f8312032cb06800f00d6082428880de80d7098ca5d828d00d655841b6817f06ce0c74007960d0afa037a035c06b01021624b0681510ebe0ed2040c0812bf2061cb8a408184c60204007828d090a06aca5d8313011e093437b80e30422061c039408fa92259ec369818706d90206040806b0b0d0206007960d04c605443af808106da56f40c386d280d7003cb068151011e027403587150b0a1d7a035c28d2976098c242809d01f655841b6818700d50276047800f0e4e0274b3d83f7001e023c04e828d297603bc0da409d801e583413194bb051a55841b6809d023b05fc06f409daac2098c1b3831d0af9023e13184850922003ca5d828d049a10bc13186050db207d4242960d013a162c07186a506da0474101808f02f608ec06f411d8e4e003ca5d828d049a10bc13186050db2121404e858b0dfe038c352870703560c4c24481c7066e085c077d5e70349038e126872704aa04f204ec42f049a0c12007c00f013a5c5413180e30d360db4b0681510eb6047204ec28d29760c4c07181ab025a027412694152c6a086c1c4409dac1a05443ad8015002e038c00794bb06a602749a186e90dce0a7c34380ee825b583413181510eb6003c071869b06da04760c383b481c7003cb06828d02a206aca5d816901c60474189974f0c021d6c04e8052823b003cb8b40e3835652ec14687270ba604b4ba785cb0626079c36495f904aa04741e780e2825b003ca5d812d2e2e07f2047c183096a023a096d60d02a252ec086812c82d352ec14681ab001e5c54189974f0c0258340a881690eb6027400b4169851a52ec0d5800f2e2a0c4cba7960d02a204b40fe810d86f21d6c00b400f84c652ec146956106ce003c393831f021a05a40e08350821b04340d241c18382090a0fec1fd08cd027604e801484231c1421584c883e31aec09984bb0e2507166d3830711c22e8a0e1c759002d06fe93a83eb0c964a24232842f266906ce2e895f30b9905961b9827082bb1c7c3b54153ad9a008a046c0c3042101ee046807a82071ca408141518e4e11f2092c26103e1045e1b982f4821b059413f41018a36147401b40e382f600ea05acc1b0aba2f7a03dc6c507d256542dc406b873e1322017c5070169005e01780171ffe5a540df95b12095) (ReplayFast.packedGroup 6 0x3a410d8a7b286e21b43b8810515f600840058afd03ae100c011410581d2002c57e854315ed03a60608afd073a4cac2c58141058a005407c9460818f1c4c0be870c818b031400581a7047d0316062843d0aa2031c57b40c5818a2c32063c1ff087a21342a882c30a76031c5848009236e056c27c8b12818f18b4946809b8136046a062c023088611040cc81ff087a2134221829901a6031c08d8efa802300440dd8aca816f0744008c24305d20de400880a906fe2df432380b7018a307400b810b0d7603a49a18a5681d3090ca1b886b104a578cb10833d0ba652440d840c580220dfc0868242816f0044131837f07bd004612183790d662cac0b182570c2a185c12c8a57183a50dc435886910da209441187710022308408d83412cc2305c0a4920d0ba60e3437a815f0782059427b8473039e163c607401184863074a1b88690f8a21ac412882f1656058c12c8a5704b6097430b861504ae0b541bc86b3132e26641758011018a02dc281833d067e03a408580170a1609ec5f7801507624d74082812d0ba6580c60a95b3182e0aa4250801c825b1b74401410b8a2e11c2074c0e9048619d4b0182c1077a305432682fb05220a3c382819720e102de0088243183a50dc435882502c6185c30a825706f207cc05b81f3183a2cac0b1825901d2295a062c01104863074a1b88690f8a21ac4128b2b02c6096452b86170c2a095c16a83790d660be40f980c501d3174ca1a82fb088a305a062c243016f057c33a82c124b62df423f8517181d00461218c1d286e21a43e2886b104a20bc595816304b2295c12d825d0c2e185412b82d506f21acc4cb899903264d740088c17286a56cc2e98c1502e2057c33a835f0b4e03a416082c7082607cc05b82f7067e1da43b283d524b62df205bc2c706f2057c074943710da1dc417883c102be0d7c209970c8023090c59582d502c61854359837903264d740b78c1d286e21b43b888690f8a096452b825b0c2e2664008833d077e0f0428182f70592073c0a781f30242144c133815f08e602dc2c78165181d02de380819d016e08e2008c243183a50dc43487c516560b541bc86b305d6004417c812111f61b4c5f7849d055100461218b2b05aa058c30a86b306f2064c9ae8c1d286e21ac41b886904b2097430b81f300222fbc12181630c2a0de460e943710d6209430b86bb02ae174c0af867508e60b0409680c480230bac154810b09421aec00884172e59064e1c88b2a82c72cac1218c1d286e218c24b83910f69014e0d69340806700cc2c1805301f7200400482dc80a7061cabf403380a6021c0b1803303be148a019c05301f603b428b95e7027606540c380f30982117c25d80f911ba005c29683d100660de41b9806b0435014e0c9813b032a061ca3184c100a655fc8f080df0b02117c2c1800911ba324c10f4053a8c6160c02942f38196008216ec2f318120b745f9402b839200aa193c65b105e20942d386732cb607cc23982c102590c8e32980c308ca117c02c8125028905b6218816d006d051e42f814683cf48040f341fda40207f2013d201004d04be900812e8173480405c4321a4024c7a0e1d20103850436900810c812f480404b4157a402055a075d20101d5027e900809e80434804010430fa4020e92186d20106d10c1e9008860860b4804b5a41c5a4020712019d20100650c0e9008b9085fb4804b7442f5a4024c82175d2010e35046e900811a85c7480462642e1a4022952169d20114250b0e9008b14857f480455842bda4022f8a159d20117fd0ac69008c34855b480460642a7a4022a32151d201183d0a869008ad4853f480461e429ba402317a149d20117950a1e9008a4084ff48045a6427da4022fea13cd20117bd09d69008be484e348045d14251a4023172121d201184508f69008c1a8477480457a4233a4022af2115d2011591088e9008ae6843f48045cd421ba4022c1210bd20117a908569008ade82fb05f4380870908f2063c028421185c203d20bec05101960acc0be8198841f0b84b33420380161d1a092c2e1024907e6005928d26e2187c3168507068a49040ef858709920bac91d40e181f20122017d2010ad257bc01785070606046c07041d1983a0004565419b8492505a0b0c54d0a8e2faa089c1610225012e347804a80a30c0417182e100a106660c08300829b0dcc0cd414b872211820a4d65114ad04fe1c9839704a1044e36e833a819b0f4c239949d104e1832048c113019a024208ac5d30bba02b60568114827b4f14af3819c825f052c5df855f17c9046e3ad800b0ec5045e1c28016820f0dfc00b40e5834e162a066c6a505c2046c0a640498cda4ea402440c98ace2a9a05ac2a70c0102c62b38bba81231ba41694023ac760502005c9e10ea61d54b1d800b0122045405880b516924eac0008507068a008c54683ef027e1abc1a080c9041d02d64f080910eaa1d4c00580b10c7e58ec08a82c500020ab4283834507de02d41bc810301b22a04066820e816b197416297630b8a21b4239877124ee073c20140b1ac76045426987230ad226bc5a288f911fa0e5435583190a0e2a241e2834101622c040ac871d02920484434886d05861f14411877105ee0f0434281d10de102c69b9812e8123002c4f087530e4602440588319004602d2058d63b0016024405886470c8603943aa89af0d56)))) (q (q (ReplayFast.packedGroup 6 0xb6a003c05900d60174026800715122784577400780ba01640268007003a2d1c2388106803b001c02e89e110c9001e02e801d000e05240a785591635001e026801d2ede0164026800710d21f1402e8b470a0e019c8f1844700661acc02c801d0bfe1a240ac812105ee0d0408c89ae80cf01340548b9c80bb0164026801d02ea01cc033839100ba05240038aef10c6125c1ac405d872201e400e817500b200cc55c86b305aa4d6c9ae853900b901e62ac801c80cf01ccb73805900ce002c08b407380f201cc03e4079803a02042a3807881030b5401986b3003a05d402c937480fb00742a38ad080e70164035c13b070a005c99e811a809b157c00e4007803a00cc98780070099014e00881c2809b2e740128c46803b0074026805301365ac2029d1fb00660c2c08180530d6601ac5a3839105aa57bcabf8073173901ae017855300d5014e185802f00a501ae60c8c3680a72bbc2a98ad0809b0074253804d03a602c460e404d803a0204592839100fa1f7c0198011158a1acc035886910c61f1424b9549010e26bc029814d067a4c64b3c8c1d009a11c2029c39100660044359806b10c6125c0294087aa920e441a09307019205341df82350f3207543de82ca810300cc00881190236041a00ec01d033d01ae019930f0e5a304c323806a80fb00cc008876d06ee4c3c1048ac480d700945bb401d803a01ac033807b8dc601ea035cbf30aa22eb200ec06b23f615945a38033002212a4392801d188e54d49878869104601f457782d70622076c09d8c51025626ba03ec03300224c3c431849707225adc1ac8a7302de014495789af1afe314200ec39113de27ac01980110e3200945ce864702462bbc35982d52d6e523c1bb935d14e621a443187df10b205bc0b881730f8a125c02892af06ae26bc208825b06820d0c19c801d05ed01ae371806b00f7002c5c240798066190c1008025184d01ce32396c880d715342b18bc680bb190c030802517f101660088032809b00bc0584025804a47cc10281e3024d009693a8025086202aa012d1f3040a49d412683eb0d8a01340f184c702ce0092026c13123e6081402c81be8067013411e803304f2156c2a1825102920ac2026c04d04a21a1c1a980330616054c158855104f101360198553005e0ac2019c2790ac609f2013c36f2686063c35d81190a2e0134265400fa61e01b4570400d80660174006806b001e160c00b8021004d00ce00681df006501ae02e800f001a01ac07c80790a1e147ca7f811d2bf10176006851702d65194006800f024a03d4013c50701bd003e013800d02ae1c8c2c1800f049e092cae787470d1a1a6410e4027801a009c07c8079049e0172013c197001a1604039824b045201f42c1818b070a039c1a6800d029e055c0fc80090b061c8c2c083152c761b8c0d7802711ba0392039c00d03be082c02ec38500ba53fa033cc3300f500ce28a80ee801f003428a820b001b1e0400694590e062f9c967816b03c2021c6618bd30102019c0198073107a003c19e8093180e0d2c37e87032ca659f418b82250c3e18bc0d795950521024ea2c958f259e044c0b5883d013a024c12081cb08f5027601982a481271f8c00a81cf01ba0c345f083990022475a040c00d17ce003ca2c86fd0e95019e0068be702d620f400780672b1e51640c581510e06044c0514067801a51641a5816b107a003c5e98080801b05ac41e800f2b1e02740068151063100360b5883d17ce027436482e900e6003c076838502d620f400a958f19862f4c03383ad002a05ac6c0919d1c863b9404980db0f761e140538797001a028c802818713023dca076c015003209041d68066813b142c461407382f6003ca2292a704a605b407681b5031a0bfc18c87cf1b020544103400f80e6003c38480670a16062cabf80fa80e7518c0399502801f05ac0f0800f00e703e436488bf06960c5418f831b28b255ac12a81f7013a18ac31b8ce4801f01cc007946301f20052039c15f0271003e1608371117e518c07995030e061bf418d819903ca003c039419986e206ac9f0931b0751064e08d801482f7094c0af816c82ef004408341698c725b5a082c64700220decba840d18022005a05fc3a702ad009605f80248183046c06040c985aa0d049a083c12aba0bda03dcc0b17f901361b783a12686063c0bd804d044208e201dc64d05b205dc8f580d100f60f94105803b02f6590a008c10503760de40b48193019200420c9c55f002304141b8960d037605a4082801106f205f62ae8ab282d304141b880ca826b1c9409a8168820b0dd40828b110d0e1574592410580020dd41bc8a7d0aba04120b1c6bb0361057e384956b04265ca2055c6c507d602ac0f184c68133057c04c41618016039a0afc15f00161cf42a88bae82bf057c58e816105660dd408b416181b2057c58e82b31096292c45c89ae82bf47ec0b0873d029e026604c8c0082b706240c581aa82af002ca1e4049809206aa0a7c00b0f71052600581f92dc504b6288812c8283000415f412d801607e42c5410582062a02072c0e5160e157c57d40e981ca2c1c2b38af681cb039403080e90a9a2bf2074c0e916060394030821b16021b8c0828af70cd209bc47a410584362c0400580e916061d241c6800114f65a64425814081cb2c04082800b03f20392082cafd0aa22bda074cb010002) (ReplayFast.packedGroup 6 0x1b44318497295e0114b1d8551146d0116b1d8a4e800b278403180110c7e0194022800300090196541855114f9018eb1d8a090aa2280a02fc47326f6001201ec03d000d016e005808702c1015e02b80598dae08440bc4057800e58ec4f0803d00b2015c149828703ae047c0a0405793c201642ae82ad03ae000402b4059856a1544161403d807a002c97681ef00c5015e18782e108a608aa027c1310471004e034933f00250126024804f0a8e012e2a88bbc80930124060873c809327840258b2700160124068838500fa0aac4258a52809f052439e404b8ab20262024c2bd0aba0a8a021c3a7267d00ae053802b1d0606dc7d6403b816228ca00ac1bb002900e68fd812e802b001c1bf89e10072043401c80a906fe098c13691fb002a47bc1c6803b0d96203443a882300865cc42e980370605010e13691fb002a0dfc9a180430abe0c3a021c64106fe098c8f7838d23f600ec4068877104a1b2ca4980ff2516174c01b82168077157c151401593c200e414d837f04c64d0c8f791e1023610d41a082c5002a4f245749299012e3b6201cc37f019600e41bf811b01a100e64f0804f045500de362837f28ee00ea00fc17f0751000e06180650d76012401c801f00060f4c22f81ed006e010c0258517091a0162025c47128d21c32021c0d5010500de03a80d511a5000e00f8039058200dc1b880a900ce18f400185d306be0a9c11d839313f203fc423867d103a1692001c0650072000c16682cf0202007c02486bb0e261c342388043069e0512021c039003e01240328003059a0b3c08086bb0e1a11c438980c308be0f9c02d8588800700e402480650d76030c32993c90096010c001807f26de117cb6e898b08760b42025c01f00720b0401b83710152019c2e9823126de10cc4ba804a8087019401c93c92872007c02486bb0e261c34127805b08e205142c4401f806e00e413982c100920dc4054806500ce1aec06186530e4600f40219439279201641e9801f094e23ec0968b19031e50ec071401f838e18f402b8675108e211442188350eda1edc98782a705a60afc119805f003e5ce44c2405988be22cc26480fd00ea08bc0f840578ba617543898089044623d4506833d071e01ca025c63d0b220d7c33a82a705a605744214043806e00e4032803d0e4609ec35d866d03b210fc021813104ce091a021c267047100e60258049006e0dc4033863d00ca0094061865300ae097c021866b05220834a0b81f300e200e4018803506c617340c185d300b20f4c12285a9103a211c0408723131631cc11d408187ee0ffa02cc0c303da0fdc0d940578096012401b837100ca019c35d80250186194c02b807100b2108c23281ed05ca17444ce81eb03f609aa02cc1f30d760f4c12282d3058a0054001805900be174cb0e81c10c560fdca9b405f8c7a16a4413962080b3505cab0842880af1aec06181a91386117405d83e10c6e06f402b82ee8097012403286bb0186012c0d489c308ba02ec1f08637037a015c176404b809200dc054806500ce1aec01280c30ca607cc038827700be012c211846508be57f40f68433087e10ec239818102660fdc256808100061c4c1a7832308e201641d382b880b3016417e94d1028e283202cc63d0b225a2c42288430eda057402c82a68007000c08540818d764d1438684930a89012e1f083d3006e09dc012807103e601241b880a900ca019c31e86bb0186194c12282230156195c2d4881d108e19ccb10847305fa4deca2b96dd13160aec0c081af050a565c025801b0471017e1268a69138e027402f842f08bd012636e8064806f4dcc03286bb01520124160803700ce030c0408a8104562b2c1ba805906120e4c436816f0ee206440d0408180ca00dc2af817c809f08ec2ad82be8093030c242808d04c20994a37813104721e040d240378d76009406186d7007a00dc04d828d03d2092c3894037810200f402786d70e4602a435d80c30ca603e40248037034611e41574037818603e439180250ca604dc0988187037a0a54124819b006e0a1422f848d0515020601e804f0dae1c8c05486bb004a030c32981a1022202340de829527da066c01881790309019e012806680cb00940328067a6e62b0c2ae8aaa80cb009406c80670152179431e80cd00ca02d40f985a7103a211c06d80d90236005c040809f027e253206dc0a90186194c9d9811b0582005c4fc809e819b18f406c85e5004a019c05480c30ca60dc408d80cd26a2169c1e981f308ca117cafe81a9086611cc17a82c10c1a21143b6872d054e0afc115829705fa212c2ad823a819b0dc431e85e5105220748ea884710d21cb4153962105fa212c1d7823a816b18f406c85e5004a019c061806503e60c4c2d3881d108e02d4239936f08be07d4a0a82c12c8a455cb2d8aac816b03642f2863d03e6169c40e8847062604a4014860d0caa197416080b52d26591450640658bca030c146969100ca0b0406640d786265d3a064c6570bba00b2058d5e3058a01cc57040ab8446175410a40a7805606e40e68e7681470a7c2a38242813b0934302409b8ca6030c212930281270004003408f8a2e046a043c18b0b1502061b882f280fb1aac35980d880f312d404740738022277a035c01124f900ae0e5802a80cf1aac075405d8e7e037a02cc011070101360088c608067002c5a0401d81ae)) (q (ReplayFast.packedGroup 6 0x14005800d005e1cfc097400d800a159c2a9829280170c84002c001000a0084005800f00322a3ca1b886b0ffe209458b800d08ee09a458785d300262ce436294dd28ee0f4c1f28451016e01dc02881151695004e58b8b0f04d2174c23b80290159003658b800d004a2ce400d84390025006e0068b170cb650dc43588250d6618fc38c882d04ae0c9c2e985e50baa2d2c47a86bb0a2e1b64389833d0036578c056401b871a483410340198032006c0be80b68037002400540198722003c31f800b0042027c35982d526ba05d4009c009016d003e0108013001e4734097400f80160084009827f072208ec04f816f01421f5424b87dd001e1aec28b805505c618f435a8275064e174c18386d9018e1c4c00d833d0032502c1df82c10175003e24b87dd0fa61f1413f839100260a6caf28341260e030c21a83bf03e6097c632400b8042027c007823b04fe004c14f81d7001611c401282e30c7a1ad400e816f031e062c050814b1e6a1f5419e834105e220bc14d85a70dba174c401401da39a028a007c02108e2027c005801d016e009c0128003001e218c24b94af0045009e0e28026803b18fc9b9800d2afe05bc0c5802b15ae2cd4359801c8057075c29d90d2804f18fc3988863021e008e2a38b3480430084008863f13c202a41bf801504c647ec00680b70a7210dc39888630a660b7c1b6816f0a5212740b1402193c200e200cc04f0459005e3598001154d004e002802100260f8c2a482748027004c006802108fe15a400284710032075c24890cb0616027c022801680330014010856908e20714006847f0ad212448df40138046142c0108569000a008c00c80130385008e00283250043001414f8021000a00bc0974021800a002405c40138002027a006c013001a001413840138042004c8fd80e88043004c07481bb000a003401081c5000e00ac08d86bb0a2e008c01680270056046c002800d154628cc01d972f008d00b6002800d1546001c01081c50056046c00980e9006e174c02380271465008e002800d00460e545194023800a0034015811b0042009c0e24021800a00345be8021004600ac08d80278026009c074402b802605dc07440238ad2001c006800514660e5449d893d002218fc02682c50cba03dc435886d017a106c4128771077e5c9c04a815503aa1574b0d4021800a00345c4854716f9004e002800d16be004c2ae8b7c8027007c1a98005002200345d086ab0166004c55182d5068205945c4802100c200bc5be8175295e4d743e98507094e190c3e28b9305ee1b143304021800a00345d0801315460d040b28b890ab200245be4013800a00341c280532dce0024030855916f9003600680090abe159c5a8400d8aa6159c5a9400b88e2005a004c00723f6002400f811b00f603d401895970042002c1d4826704425824009400b8012003400f811b01ea00c4acb803503ba002ca61923d04220ccc287821904150086004801f023603d40189597006a07740ef85870042002ca61923d2bde48eca5f40218012007c08d807b01ea00c4acb83a904ce088400080138042005c13d818b0025007e1088300803b0e449b0400b814a3b940e4900480130024374830b0e4a03d490f84b50122084431c862d07ee49dc28386c5297e56e406b95fe8013002400e80f50062007cae5802b010a05fc011858b00160ea2011c01d01ea00c400f95cb001215fc034401f8b1a002c00e80f5006200240698085003e00aa00ec01d01ea00c406780f10b1a023c2c4401d81ea099c00e80090cce02140bf802106ca09ec0b4928e803b002401587250d920b9c0048069001203d4133820f0dba046a009c1690a5d0026af380f5006a050c8b7808b00f100160048005003a002c011884b000e1b8c009802d02c2080c0c480e102b5004e4f0800b0066054c09a80128067001c016c0010059008e0048005003a008c05f8385005b001c4f081fd0aba079a004c01d0016212c00e81490022001400e80070c7e002c068838500fa1cb4436877100460124004801102ae0e34003800b26e2162c2c381cf08e65c9c1e080c906822832011c0070066016c0488008803b024c00e802d00460ab42ae82928047008c01680050e7a00741c8807d007a0d04b1d803f02ea4d8403786430c8e07cc020855d16a501068f9855d178500fe5da8a4f277204143e08643066a2dc2016c023003a0014b1d802d0a8e00fc2a88aa6807f151c0b28341009500b62a3822b05c202bc151401da6e6001408d802306a600fc00e81d70e7a001c010801709260e4424880412376466c021917506821bb41d382a1038e00b2021c1cf063a32e402187208083001c02f95e510960d5200ec00702360d4c010801709260e44020873d2d62007424880452196017c182834106ee1f7c0a640458952062c0ca8b190a5e1324362973d294501060608006803b10f48e6937b0186194c456818b031e020c09e801c8047001402280070002001c4f080c502361c8c01080170046124c14c82c503260a248ef943928964f24141827b05024dec6738329253219a414e91e722ea43e486591bb08d608dc8e08041193501160228005002a018a022c005002a0ada01ecac10aba2aa2002c059012600f402b8011000e18fc4f0800500da21b43b88045072a4ee4b9381d700c72c342ae8b20808b278401180050022) (q (ReplayFast.packedGroup 2 0xe64213801f0e790006000800b000a00342af863f000601ac2b3800f1771000e3598002801f00441cc84270c7e19642b3805d002e2a9c5858bbd2ec60aac1bb82d50e824d744358a370fbe095c0d6882f2b66089cb6f83c3176e174c160967e801b001400580110732109c2af85670aa601740848bbc8017) (ReplayFast.packedGroup 0 0x7000a000400a91fb02320172000c0010016001400885530012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33265 : (runProg 6 (evenMask 217) (s33265,get4 s33265 0) p33265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h91 h96 h103 h106 h110 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33265 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7259,(R u1 Z4 1)⟩,⟨(R u86 Z891 86),Z5194,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1814 u103 103),Z5815,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2713 u120 120),Z6781,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z167 68),Z3950,Z7423,(R u68 Z167 68)⟩,⟨(R u86 Z1116 86),Z5332,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2046,(R Z6026 u64 64),Z2046,Z2046⟩,⟨(R u57 Z2917 57),Z6907,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z387,Z4409,Z7567,Z387⟩,⟨Z1325,(R Z5528 u120 120),Z1325,Z1325⟩,⟨(R Z2266 u42 42),Z6298,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3091,(R Z7036 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z644,Z4618,Z7742,Z644⟩,⟨(R u86 Z1535 86),Z5688,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2498,(R Z6600 u64 64),Z2498,Z2498⟩,⟨Z3372,Z7158,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3746,(R (R Z7289 u64 64) u110 110),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),Z5230,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),Z5836,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z6821,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4238 u120 120),(R Z7443 u64 64),(R u65 Z212 65)⟩,⟨Z1134,Z5361,Z1134,Z1134⟩,⟨(R u57 Z2097 57),(R Z6086 u110 110),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2942 121),Z6934,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,Z4492,Z7634,Z440⟩,⟨(R u91 Z1375 91),Z5559,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2287,Z6358,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7069,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4652,Z7801,(R (R u78 Z702 78) u110 110)⟩,⟨(R u91 Z1590 91),Z5706,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2575,(R Z6672 u64 64),Z2575,Z2575⟩,⟨Z3424,(R Z7187 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,Z7341,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R Z5266 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z5855,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R Z6852 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4272 u103 103),Z7472,(R u86 Z270 86)⟩,⟨Z1182,Z5390,Z1182,Z1182⟩,⟨(R u106 Z2177 106),Z6146,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6969,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4518 u103 103),(R Z7663 u110 110),(R u91 Z535 91)⟩,⟨(R u32 Z1407 32),Z5580,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u47 Z2402 47),(R Z6434 u110 110),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3233 u64 64),(R Z7091 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4678 u120 120),(R Z7842 u64 64),(R u15 Z719 15)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5731 u103 103),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2634,Z6726,Z2634,Z2634⟩,⟨Z3563,Z7206,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3868,Z7400,(R u4 Z146 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5298,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z6887,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4303,(R Z7518 u110 110),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5407,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2223,(R Z6218 u110 110),Z2223,Z2223⟩,⟨(R u121 Z3037 121),Z7003,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4548 u103 103),Z7703,(R u68 Z581 68)⟩,⟨Z1476,Z5672,Z1476,Z1476⟩,⟨(R u47 Z2418 47),Z6509,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7122,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4710 u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u106 Z1743 106),(R (R Z5749 u103 103) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2673,Z6750,Z2673,Z2673⟩,⟨Z3617,Z7232,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R Z7268 u110 110),(R u1 Z8 1)⟩,⟨(R u86 Z903 86),Z5201,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1818,(R Z5819 u120 120),Z1818,Z1818⟩,⟨(R Z2717 u120 120),Z6787,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z171 68),Z4190,Z7427,(R u68 Z171 68)⟩,⟨(R u86 Z1120 86),(R Z5336 u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2055,Z6042,Z2055,Z2055⟩,⟨(R u57 Z2928 57),Z6911,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4418,(R Z7584 u110 110),(R u1 Z398 1)⟩,⟨Z1335,(R Z5533 u103 103),Z1335,Z1335⟩,⟨(R u106 Z2270 106),Z6314,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3097,Z7041,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z680 78),Z4625,Z7754,(R u78 Z680 78)⟩,⟨(R u78 Z1545 78),Z5692,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6622,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3378,Z7165,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,Z7296,(R u65 Z25 65)⟩,⟨Z966,Z5234,Z966,Z966⟩,⟨(R u68 Z1859 68),Z5841,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R Z6825 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4243,Z7451,(R u65 Z219 65)⟩,⟨Z1151,(R Z5366 u103 103),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6102,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2946,Z6938,Z2946,Z2946⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4498 u120 120),Z7641,(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1381 91),Z5564,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2320,Z6377,Z2320,Z2320⟩,⟨Z3158,Z7073,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z707 15),(R Z4659 u120 120),(R Z7817 u64 64),(R u15 Z707 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5719 u103 103),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2583,(R Z6694 u110 110),Z2583,Z2583⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,Z7351,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5281 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z5860,Z1935,Z1935⟩,⟨(R u117 Z2784 117),Z6863,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,Z4284,Z7477,Z304⟩,⟨(R u32 Z1202 32),Z5395,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6166 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6976,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4526 u103 103),(R Z7672 u64 64),(R u4 Z551 4)⟩,⟨(R u91 Z1423 91),Z5584,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2406 47),Z6454,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3259,Z7107,Z3259,Z3259⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4686,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u65 Z1689 65),(R Z5735 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3570,Z7215,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,Z7404,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z5302,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1982 47),Z5970,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2843 117),Z6892,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4308,Z7540,(R u4 Z353 4)⟩,⟨Z1288,Z5411,Z1288,Z1288⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7010,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4590,(R Z7708 u110 110),(R u68 Z589 68)⟩,⟨Z1496,(R Z5676 u120 120),Z1496,Z1496⟩,⟨Z2454,(R Z6530 u64 64),Z2454,Z2454⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),(R Z4716 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),(R Z5792 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2679,Z6758,Z2679,Z2679⟩,⟨Z3633,(R Z7237 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,Z7276,(R u1 Z12 1)⟩,⟨(R Z938 u27 27),Z5205,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1828 4),Z5823,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),Z6795,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z175,(R Z4209 u103 103),(R Z7433 u64 64),Z175⟩,⟨(R u86 Z1125 86),(R Z5352 u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6058,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2932 121),Z6917,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4477,(R Z7604 u64 64),(R u65 Z421 65)⟩,⟨Z1339,(R (R Z5538 u103 103) u120 120),Z1339,Z1339⟩,⟨Z2274,Z6330,Z2274,Z2274⟩,⟨Z3101,Z7047,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z686 78),(R Z4634 u120 120),(R Z7762 u64 64),(R u78 Z686 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5696,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6638 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z7173,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7306 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z5254 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5846,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z6832,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4250,(R Z7460 u64 64),(R Z250 u14 14)⟩,⟨Z1162,(R Z5371 u103 103),Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z6118,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z6944,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4503,Z7650,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1388 91),Z5569,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2346 u110 110),(R Z6398 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3182 u64 64),(R Z7078 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4668,(R Z7822 u64 64),(R u15 Z711 15)⟩,⟨(R u32 Z1611 32),(R Z5723 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2602,(R Z6712 u64 64),Z2602,Z2602⟩,⟨Z3501,Z7195,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,Z7375,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5288 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,(R Z5865 u120 120),Z1945,Z1945⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6872,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4289,(R Z7484 u110 110),(R (R Z332 u79 79) u103 103)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5399 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6182,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z3010 57),Z6984,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4536 u103 103),(R Z7681 u64 64),(R u4 Z560 4)⟩,⟨(R Z1446 u96 96),(R Z5655 u103 103),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6478 u110 110),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3291,Z7111,Z3291,Z3291⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4692,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1706,(R (R Z5739 u103 103) u120 120),Z1706,Z1706⟩,⟨Z2665,Z6738,Z2665,Z2665⟩,⟨Z3591,Z7221,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R Z7410 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1103 86),(R Z5308 u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2000,Z5986,Z2000,Z2000⟩,⟨Z2878,Z6899,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4389,Z7550,(R u68 Z367 68)⟩,⟨Z1302,Z5415,Z1302,Z1302⟩,⟨Z2239,Z6262,Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z7020,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),Z4598,(R Z7719 u110 110),(R u15 Z611 15)⟩,⟨Z1500,Z5680,Z1500,Z1500⟩,⟨(R u47 Z2459 47),(R Z6554 u110 110),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3339,Z7143,Z3339,Z3339⟩⟩,⟨⟨Z859,(R Z4720 u120 120),Z859,Z859⟩,⟨Z1782,Z5797,Z1782,Z1782⟩,⟨Z2690,(R Z6763 u64 64),Z2690,Z2690⟩,⟨Z3641,Z7243,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7281,(R u1 Z16 1)⟩,⟨(R u91 Z945 91),Z5226,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1836 4),(R Z5832 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z6802 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4233,Z7437,(R u65 Z202 65)⟩,⟨Z1129,Z5357,Z1129,Z1129⟩,⟨(R (R Z2081 u103 103) u120 120),Z6074,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2937 121),Z6930,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4487,Z7625,(R u65 Z428 65)⟩,⟨(R u91 Z1370 91),Z5554,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2281 106),(R Z6346 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7056,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4647,Z7776,(R u78 Z695 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5702 u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6658 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,Z7180,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3794,Z7332,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z5261 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z5850,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z6838 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4266,Z7466,(R u78 Z263 78)⟩,⟨Z1177,(R Z5386 u120 120),Z1177,Z1177⟩,⟨(R u106 Z2164 106),Z6134,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2974 121),Z6957,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4508,Z7658,(R u106 Z482 106)⟩,⟨(R u91 Z1392 91),Z5576,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z6422,Z2356,Z2356⟩,⟨(R Z3207 u110 110),Z7084,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4673,Z7835,(R u47 (R u15 Z715 15) 47)⟩,⟨(R u32 Z1618 32),(R Z5727 u103 103),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2610,Z6716,Z2610,Z2610⟩,⟨Z3540,(R Z7201 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R (R Z7394 u64 64) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z5293,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R Z5869 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2808 53),(R Z6883 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4297 u120 120),Z7506,(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u121 Z3027 121),(R Z6991 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4542 u103 103),Z7689,(R u4 Z566 4)⟩,⟨Z1470,(R (R Z5659 u103 103) u120 120),Z1470,Z1470⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6492 u64 64),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3311 u120 120),Z7116,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u32 Z777 32),Z4701,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1735,(R Z5744 u103 103),Z1735,Z1735⟩,⟨Z2669,Z6746,Z2669,Z2669⟩,⟨Z3596,Z7227,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3910,Z7416,(R u68 Z163 68)⟩,⟨(R u86 Z1110 86),Z5312,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨(R Z2884 u64 64),Z6903,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4405 u120 120),(R Z7556 u64 64),(R u68 Z377 68)⟩,⟨Z1313,Z5523,Z1313,Z1313⟩,⟨Z2248,Z6286,Z2248,Z2248⟩,⟨Z3084,Z7025,Z3084,Z3084⟩⟩,⟨⟨(R u78 Z632 78),Z4609,(R (R Z7729 u64 64) u110 110),(R u78 Z632 78)⟩,⟨(R u32 Z1513 32),Z5684,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2467,Z6577,Z2467,Z2467⟩,⟨Z3353,(R Z7151 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z887 u22 22),Z4727,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1794,(R Z5803 u120 120),Z1794,Z1794⟩,⟨Z2700,Z6773,Z2700,Z2700⟩,⟨Z3647,Z7249,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,Z7263,(R u1 Z5 1)⟩,⟨(R u86 Z895 86),(R Z5197 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1815,Z5816,Z1815,Z1815⟩,⟨(R Z2714 u120 120),Z6782,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z168 68),Z3954,Z7424,(R u68 Z168 68)⟩,⟨(R u86 Z1117 86),Z5333,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2047,Z6030,Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z6908,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4413,Z7576,(R u1 Z389 1)⟩,⟨Z1328,Z5529,Z1328,Z1328⟩,⟨Z2267,Z6302,Z2267,Z2267⟩,⟨Z3094,Z7037,Z3094,Z3094⟩⟩,⟨⟨Z645,Z4620,(R Z7747 u64 64),Z645⟩,⟨(R u78 Z1536 78),(R Z5689 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2499,Z6602,Z2499,Z2499⟩,⟨Z3373,(R Z7159 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3749,(R Z7292 u64 64),(R u65 Z22 65)⟩,⟨Z956,(R Z5231 u120 120),Z956,Z956⟩,⟨(R u68 Z1853 68),Z5837,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z6822,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4239 u120 120),Z7445,(R u65 Z213 65)⟩,⟨Z1135,Z5362,Z1135,Z1135⟩,⟨(R u57 Z2100 57),Z6094,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),Z6935,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4493,Z7635,(R Z461 u14 14)⟩,⟨(R u91 Z1377 91),Z5561,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2293,Z6362,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7070,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4655,Z7806,(R (R u78 Z703 78) u110 110)⟩,⟨(R u91 Z1592 91),Z5707,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2576,(R Z6674 u110 110),Z2576,Z2576⟩,⟨Z3427,Z7188,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R Z7342 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5267 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z5856,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R Z6855 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4278,(R Z7473 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u32 Z1190 32),Z5391,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2178 106),(R Z6154 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2979 121),(R Z6970 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4520 u103 103),Z7665,(R Z541 u79 79)⟩,⟨(R u32 Z1413 32),(R Z5581 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2403 47),Z6442,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3244,Z7093,Z3244,Z3244⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4679 u120 120),(R (R Z7845 u64 64) u110 110),(R u47 (R u15 Z720 15) 47)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5732 u103 103),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2635,(R Z6727 u110 110),Z2635,Z2635⟩,⟨Z3564,Z7209,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3873,Z7401,(R u4 Z150 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5299 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1974 u110 110),Z5958,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2819 53),Z6889,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4304,Z7520,(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5408 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,Z6226,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7007,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4549 u103 103),(R Z7704 u64 64),(R u68 Z583 68)⟩,⟨Z1479,Z5673,Z1479,Z1479⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6510,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7126,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z811,(R Z4712 u120 120),Z811,Z811⟩,⟨Z1744,(R Z5750 u103 103),Z1744,Z1744⟩,⟨Z2674,Z6752,Z2674,Z2674⟩,⟨Z3619,Z7233,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,Z7270,(R u1 Z9 1)⟩,⟨(R u86 Z908 86),Z5202,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1822 4),Z5820,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2718 u120 120),(R Z6789 u110 110),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u68 Z172 68),Z4192,Z7428,(R u68 Z172 68)⟩,⟨(R u86 Z1122 86),Z5337,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2056,Z6046,Z2056,Z2056⟩,⟨(R u57 Z2929 57),(R Z6913 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4469 u103 103),Z7586,(R u1 Z405 1)⟩,⟨Z1336,(R Z5534 u103 103),Z1336,Z1336⟩,⟨(R u106 Z2271 106),Z6318,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3098,Z7042,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z681 78),Z4629,(R Z7755 u110 110),(R u78 Z681 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5693,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6626 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3380,(R Z7168 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z7298,(R u65 Z26 65)⟩,⟨Z970,(R Z5247 u103 103),Z970,Z970⟩,⟨(R u68 Z1860 68),Z5842,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z6827,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,Z4245,(R Z7452 u64 64),Z225⟩,⟨Z1153,(R Z5367 u103 103),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6106,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),Z6939,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4500 u120 120),(R Z7642 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1384 91),Z5565,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6378,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3179 u64 64),Z7074,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4660 u120 120),Z7818,(R u15 Z708 15)⟩,⟨(R u32 Z1607 32),(R Z5720 u103 103),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2585,(R (R Z6698 u64 64) u110 110),Z2585,Z2585⟩,⟨Z3493,Z7192,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R Z7361 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z5282,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z5861,Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z6864,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z310,Z4286,(R Z7478 u64 64),Z310⟩,⟨(R Z1205 u22 22),Z5396,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6170,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z3000 57),Z6980,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4528 u103 103),(R Z7674 u110 110),(R u4 Z554 4)⟩,⟨(R u91 Z1424 91),Z5585,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2407 47),Z6466,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3260 u111 111),Z7108,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4689,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u65 Z1692 65),(R Z5736 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z6734,Z2660,Z2660⟩,⟨Z3585,Z7216,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,Z7405,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z5303 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z6895,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4309,Z7544,(R u68 Z361 68)⟩,⟨Z1290,(R Z5412 u120 120),Z1290,Z1290⟩,⟨(R Z2236 u111 111),Z6242,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3052,(R Z7015 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z590 68),Z4594,Z7710,(R u68 Z590 68)⟩,⟨Z1497,Z5677,Z1497,Z1497⟩,⟨(R u47 Z2455 47),Z6534,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3325,Z7135,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),(R Z4717 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1755 106),Z5793,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2680,Z6759,Z2680,Z2680⟩,⟨Z3635,Z7238,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R Z7277 u64 64),(R u1 Z13 1)⟩,⟨Z940,Z5206,Z940,Z940⟩,⟨(R u4 Z1831 4),(R Z5824 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6796,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4210 u103 103),Z7434,(R u1 Z176 1)⟩,⟨(R u86 Z1126 86),Z5354,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2078 u103 103),Z6062,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2933 121),Z6920,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,Z7606,(R u65 Z422 65)⟩,⟨Z1340,(R Z5539 u103 103),Z1340,Z1340⟩,⟨Z2278,(R Z6334 u110 110),Z2278,Z2278⟩,⟨Z3102,(R Z7049 u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z689 78),Z4637,(R (R Z7765 u64 64) u110 110),(R u78 Z689 78)⟩,⟨(R u32 Z1557 32),Z5697,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6646,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7309,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z5257,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z5847 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6833,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4257,Z7461,(R (R Z253 u14 14) u22 22)⟩,⟨Z1163,(R Z5372 u103 103),Z1163,Z1163⟩,⟨(R u121 Z2125 121),Z6122,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z6945 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4504,(R Z7651 u64 64),(R u106 Z476 106)⟩,⟨(R u91 Z1389 91),Z5570,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2347 u111 111),Z6402,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3183,Z7080,Z3183,Z3183⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4670,Z7825,(R u47 (R u15 Z712 15) 47)⟩,⟨(R u32 Z1612 32),(R Z5724 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2605,Z6713,Z2605,Z2605⟩,⟨Z3505,Z7196,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,Z7386,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z5289,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z5866,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6873 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4291,(R (R Z7485 u64 64) u110 110),(R (R Z333 u79 79) u103 103)⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨Z2189,Z6186,Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z6985,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4538 u103 103) u120 120),(R (R Z7684 u64 64) u110 110),(R u4 Z561 4)⟩,⟨Z1447,(R Z5656 u103 103),Z1447,Z1447⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6486,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3293,Z7112,Z3293,Z3293⟩⟩,⟨⟨(R u15 Z765 15),(R Z4693 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,(R Z5740 u103 103),Z1712,Z1712⟩,⟨Z2666,Z6741,Z2666,Z2666⟩,⟨Z3593,Z7222,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,Z7411,(R u68 Z160 68)⟩,⟨(R u86 Z1104 86),(R Z5309 u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R Z6900 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4397,Z7552,(R u68 Z371 68)⟩,⟨Z1305,Z5416,Z1305,Z1305⟩,⟨(R Z2240 u111 111),Z6266,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3075 u64 64),(R Z7021 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),Z4604,Z7721,(R u15 Z613 15)⟩,⟨(R u32 Z1501 32),Z5681,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 Z2461 47),Z6562,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3341,(R Z7144 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z864,Z4721,Z864,Z864⟩,⟨Z1787,(R Z5798 u120 120),Z1787,Z1787⟩,⟨Z2691,Z6767,Z2691,Z2691⟩,⟨Z3642,(R Z7244 u110 110),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R Z7282 u64 64),(R u1 Z17 1)⟩,⟨(R u91 Z948 91),Z5227,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1837 4),(R Z5833 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z6804,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4234,Z7438,(R u65 Z206 65)⟩,⟨Z1130,Z5358,Z1130,Z1130⟩,⟨(R Z2082 u120 120),Z6077,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2938 121),(R Z6931 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4488,(R Z7628 u110 110),(R u65 Z430 65)⟩,⟨(R u91 Z1372 91),(R Z5555 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2282 106),(R Z6348 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7062,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4648,(R Z7786 u64 64),(R u78 Z699 78)⟩,⟨(R u15 Z1567 15),(R Z5703 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6666,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,Z7181,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7333,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z5263 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z5851,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6842,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4267,(R Z7467 u64 64),(R u86 Z264 86)⟩,⟨Z1178,Z5387,Z1178,Z1178⟩,⟨(R u106 Z2166 106),Z6138,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6958 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4509,(R Z7659 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1393 91),(R Z5577 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2362,Z6425,Z2362,Z2362⟩,⟨(R Z3208 u110 110),Z7085,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 Z716 15),Z4674,(R Z7836 u64 64),(R u15 Z716 15)⟩,⟨(R u32 Z1620 32),(R (R Z5728 u103 103) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2611,Z6719,Z2611,Z2611⟩,⟨Z3546,Z7203,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R Z7397 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5294 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,(R Z5870 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2809 53),Z6884,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4298 u120 120),Z7510,(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z5404 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2207 47),Z6206,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3028 121),Z6995,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4544 u103 103),Z7691,(R u68 Z574 68)⟩,⟨Z1471,(R Z5660 u103 103),Z1471,Z1471⟩,⟨(R u47 Z2415 47),Z6494,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7117 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u32 Z778 32),Z4704,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1736 u42 42),(R Z5745 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2670,(R Z6747 u64 64),Z2670,Z2670⟩,⟨Z3613,Z7228,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3930 u103 103),Z7417,(R u68 Z164 68)⟩,⟨(R u86 Z1113 86),Z5328,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2040,Z6010,Z2040,Z2040⟩,⟨(R Z2885 u64 64),Z6904,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4406 u120 120),(R Z7562 u110 110),(R u68 Z378 68)⟩,⟨Z1314,Z5524,Z1314,Z1314⟩,⟨(R Z2263 u42 42),(R Z6290 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3086,(R Z7026 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z633 78),Z4610,(R Z7732 u64 64),(R u78 Z633 78)⟩,⟨(R u86 Z1531 86),Z5685,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2469,Z6578,Z2469,Z2469⟩,⟨Z3355,Z7152,Z3355,Z3355⟩⟩,⟨⟨Z888,Z4729,Z888,Z888⟩,⟨Z1799,(R Z5812 u120 120),Z1799,Z1799⟩,⟨Z2701,(R Z6775 u110 110),Z2701,Z2701⟩,⟨Z3651,Z7251,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R Z7264 u64 64),(R u1 Z6 1)⟩,⟨(R u86 Z897 86),Z5199,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1816 u103 103),Z5817,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2715 u120 120),Z6785,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3958 u120 120),Z7425,(R u68 Z169 68)⟩,⟨(R u86 Z1118 86),Z5334,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2050,Z6034,Z2050,Z2050⟩,⟨(R u57 Z2922 57),Z6909,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R Z7577 u64 64),(R u1 Z392 1)⟩,⟨Z1329,Z5530,Z1329,Z1329⟩,⟨(R Z2268 u42 42),Z6306,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3095,Z7038,Z3095,Z3095⟩⟩,⟨⟨(R Z651 u79 79),Z4622,Z7752,(R Z651 u79 79)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5690,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2500,Z6606,Z2500,Z2500⟩,⟨Z3375,Z7161,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,Z7293,(R u65 Z23 65)⟩,⟨(R u91 Z958 91),Z5232,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1854 68),Z5838,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z6823,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4240 u120 120),Z7447,(R u65 Z214 65)⟩,⟨Z1137,(R Z5364 u103 103),Z1137,Z1137⟩,⟨(R u57 Z2102 57),(R Z6098 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z6936,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4496,Z7637,(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1378 91),(R Z5562 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2299 47),Z6370,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7071,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4656,(R Z7807 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨Z1594,(R Z5717 u103 103),Z1594,Z1594⟩,⟨Z2581,Z6682,Z2581,Z2581⟩,⟨Z3488,Z7189,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,Z7345,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z5277,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u103 103),(R Z5858 u120 120),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2759 53),Z6857,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z4280,Z7474,Z281⟩,⟨(R u32 Z1191 32),(R Z5393 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2182 106),Z6162,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6973,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z546,(R Z4522 u103 103),(R Z7666 u64 64),Z546⟩,⟨(R Z1418 u27 27),(R Z5582 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2404 47),(R Z6446 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3246,Z7095,Z3246,Z3246⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4681,(R Z7848 u64 64),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1659,(R Z5733 u103 103),Z1659,Z1659⟩,⟨Z2649,(R Z6730 u64 64),Z2649,Z2649⟩,⟨Z3566,(R Z7211 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3874,Z7402,(R u4 Z151 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5300,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1975 u110 110),Z5962,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),Z6890,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4305,(R Z7530 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R Z6230 u64 64),Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R Z7008 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4550 u103 103),Z7705,(R u68 Z586 68)⟩,⟨Z1485,Z5674,Z1485,Z1485⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6518 u110 110),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3317,(R Z7127 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4713 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R Z5752 u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2677,Z6753,Z2677,Z2677⟩,⟨Z3620,(R Z7234 u110 110),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3725,Z7272,(R u1 Z10 1)⟩,⟨Z914,Z5203,Z914,Z914⟩,⟨(R u4 Z1825 4),Z5821,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z6791,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4200,(R Z7430 u110 110),(R u68 Z173 68)⟩,⟨(R u86 Z1123 86),Z5338,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨(R u121 Z2930 121),Z6915,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4470 u103 103),(R Z7587 u64 64),(R u65 Z415 65)⟩,⟨Z1337,(R Z5535 u103 103),Z1337,Z1337⟩,⟨(R u106 Z2272 106),Z6322,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3099,Z7043,Z3099,Z3099⟩⟩,⟨⟨(R u78 Z683 78),Z4632,Z7757,(R u78 Z683 78)⟩,⟨Z1553,(R Z5694 u120 120),Z1553,Z1553⟩,⟨(R (R Z2504 u110 110) u111 111),Z6630,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3382,(R (R Z7169 u64 64) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,Z7299,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z5249,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z5843 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R Z6828 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,Z4246,Z7455,Z228⟩,⟨Z1160,(R Z5368 u103 103),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6110,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),Z6940,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4501,Z7644,(R u106 Z470 106)⟩,⟨(R u91 Z1386 91),Z5567,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6386 u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3180 u64 64),Z7075,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4662,(R Z7819 u110 110),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u32 Z1608 32),(R (R Z5721 u103 103) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2598,(R (R Z6700 u64 64) u110 110),Z2598,Z2598⟩,⟨Z3495,Z7193,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R Z7369 u64 64),Z88⟩,⟨(R u68 Z1012 68),Z5283,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z5862,Z1939,Z1939⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6868 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4287,Z7481,(R Z328 u79 79)⟩,⟨(R u86 Z1209 86),Z5397,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2186 106),Z6174,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3001 57),(R Z6981 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4530 u103 103),Z7676,(R u4 Z555 4)⟩,⟨(R u91 Z1429 91),Z5586,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6470,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R Z3261 u111 111),Z7109,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4690,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u65 Z1698 65),(R Z5737 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6735,Z2661,Z2661⟩,⟨Z3586,Z7219,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R Z7407 u110 110),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z5304,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1986 47),Z5978,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2847 117),Z6896,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4310,(R Z7545 u64 64),(R u68 Z365 68)⟩,⟨Z1299,(R Z5413 u120 120),Z1299,Z1299⟩,⟨(R Z2237 u111 111),Z6246,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3072,Z7016,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z592 68),Z4596,Z7712,(R u68 Z592 68)⟩,⟨Z1498,Z5678,Z1498,Z1498⟩,⟨(R u47 Z2456 47),Z6538,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3331,(R Z7136 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),(R Z4718 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,Z5794,Z1761,Z1761⟩,⟨Z2683,(R Z6760 u110 110),Z2683,Z2683⟩,⟨Z3637,Z7240,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3730,Z7278,(R u1 Z14 1)⟩,⟨(R Z941 u27 27),Z5223,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1833 4),Z5827,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6798,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4212 u103 103),Z7435,(R u1 Z180 1)⟩,⟨(R u86 Z1127 86),Z5355,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6066,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2934 121),Z6923,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4484,Z7621,(R u65 Z424 65)⟩,⟨(R u91 Z1368 91),(R Z5540 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2279 106),Z6342,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3103,Z7051,Z3103,Z3103⟩⟩,⟨⟨(R u78 Z690 78),Z4644,(R Z7768 u64 64),(R u78 Z690 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5698 u120 120),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6650 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,Z7177,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z7318,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z5259 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z5848 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R Z6835 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4260,Z7462,(R (R Z254 u14 14) u22 22)⟩,⟨Z1164,Z5382,Z1164,Z1164⟩,⟨(R u121 Z2126 121),Z6126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z6948,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4506,Z7653,(R u78 Z478 78)⟩,⟨(R u91 Z1390 91),Z5571,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2350,Z6406,Z2350,Z2350⟩,⟨(R Z3205 u110 110),(R Z7081 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z713 15),Z4671,(R Z7832 u64 64),(R u15 Z713 15)⟩,⟨(R u32 Z1614 32),(R Z5725 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,Z6714,Z2607,Z2607⟩,⟨Z3506,(R Z7198 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R Z7387 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,Z5290,Z1018,Z1018⟩,⟨Z1951,Z5867,Z1951,Z1951⟩,⟨Z2806,Z6876,Z2806,Z2806⟩⟩,⟨⟨Z334,Z4293,(R Z7488 u64 64),Z334⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2194 47),Z6190,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3013 57),Z6986,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4540 u103 103) u120 120),(R Z7687 u64 64),(R u4 Z563 4)⟩,⟨Z1450,(R Z5657 u103 103),Z1450,Z1450⟩,⟨(R u47 Z2412 47),Z6488,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3296,Z7113,Z3296,Z3296⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4695 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1718,(R Z5741 u103 103),Z1718,Z1718⟩,⟨Z2667,Z6742,Z2667,Z2667⟩,⟨Z3594,(R Z7223 u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,Z7412,(R u68 Z161 68)⟩,⟨(R u86 Z1105 86),Z5310,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z6901,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4402,(R Z7553 u110 110),(R u68 Z372 68)⟩,⟨Z1310,Z5417,Z1310,Z1310⟩,⟨(R Z2241 u111 111),Z6270,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3078 u64 64),Z7022,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4606 u120 120),(R Z7722 u64 64),(R u15 Z615 15)⟩,⟨(R u32 Z1504 32),Z5682,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2463 47),(R Z6566 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3351,Z7146,Z3351,Z3351⟩⟩,⟨⟨Z879,Z4722,Z879,Z879⟩,⟨Z1788,Z5799,Z1788,Z1788⟩,⟨Z2694,Z6768,Z2694,Z2694⟩,⟨Z3644,Z7246,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3743,Z7285,(R u1 Z18 1)⟩,⟨Z950,Z5228,Z950,Z950⟩,⟨(R u4 Z1838 4),(R Z5834 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z6818,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4236,(R Z7440 u110 110),(R u65 Z207 65)⟩,⟨Z1131,(R Z5359 u120 120),Z1131,Z1131⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z6932,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4489,(R (R Z7629 u64 64) u110 110),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),Z5556,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2284 106),Z6350,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7066,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4650,(R Z7796 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨Z1568,(R Z5704 u120 120),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6668,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,Z7182,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,Z7335,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5264 u103 103) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z5852,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z6847 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4268,Z7468,(R u86 (R u78 Z268 78) 86)⟩,⟨Z1179,Z5388,Z1179,Z1179⟩,⟨(R u106 Z2171 106),Z6142,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2976 121),Z6964,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z493,Z4511,Z7660,Z493⟩,⟨Z1394,Z5578,Z1394,Z1394⟩,⟨(R (R Z2370 u14 14) u42 42),Z6426,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3209 u110 110),Z7087,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z717 15),Z4676,(R Z7838 u110 110),(R u15 Z717 15)⟩,⟨(R u32 Z1623 32),(R Z5729 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,Z6724,Z2613,Z2613⟩,⟨Z3548,Z7204,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,Z7398,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z5295,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1971 u110 110),(R Z5871 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2810 53),Z6885,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4301,(R Z7511 u64 64),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),Z5405,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6999,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4545 u103 103),Z7695,(R u68 Z577 68)⟩,⟨Z1472,(R Z5661 u103 103),Z1472,Z1472⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6498,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R Z3313 u96 96),Z7118,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u78 Z797 78),Z4706,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1738 u42 42),(R (R Z5747 u103 103) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2671,Z6748,Z2671,Z2671⟩,⟨Z3614,Z7229,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3938,Z7421,(R u68 Z165 68)⟩,⟨(R u86 Z1114 86),(R Z5329 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2042,(R Z6014 u110 110),Z2042,Z2042⟩,⟨(R u57 Z2914 57),Z6905,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4407 u120 120),(R (R Z7563 u64 64) u110 110),(R u68 Z379 68)⟩,⟨Z1316,Z5525,Z1316,Z1316⟩,⟨(R Z2264 u42 42),(R Z6292 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3088,(R Z7030 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z634 78),Z4612,Z7733,(R u78 Z634 78)⟩,⟨(R u78 Z1532 78),Z5686,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2472,Z6594,Z2472,Z2472⟩,⟨Z3357,Z7153,Z3357,Z3357⟩⟩,⟨⟨(R Z889 u22 22),Z4730,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1805,(R Z5813 u120 120),Z1805,Z1805⟩,⟨Z2706,Z6779,Z2706,Z2706⟩,⟨Z3674,Z7255,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7266,(R u1 Z7 1)⟩,⟨(R u86 Z901 86),Z5200,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1817 u103 103),Z5818,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2716,Z6786,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z170 68),Z3962,Z7426,(R u68 Z170 68)⟩,⟨(R u86 Z1119 86),Z5335,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2052,Z6038,Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z6910,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4416,Z7582,(R u1 Z396 1)⟩,⟨Z1331,Z5531,Z1331,Z1331⟩,⟨(R u106 Z2269 106),Z6310,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3096,Z7039,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z679 78),Z4624,(R Z7753 u64 64),(R u78 Z679 78)⟩,⟨(R u86 Z1544 86),Z5691,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6614 u110 110),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3376,(R Z7162 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,Z7295,(R u65 Z24 65)⟩,⟨(R u91 Z961 91),Z5233,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1857 68),(R Z5839 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),Z6824,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4242,(R Z7449 u110 110),(R u65 Z218 65)⟩,⟨Z1146,(R Z5365 u103 103),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6100 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),Z6937,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4497 u120 120),(R Z7639 u110 110),(R Z464 u42 42)⟩,⟨(R u91 Z1379 91),Z5563,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2302,Z6374,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7072,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4658 u120 120),(R (R Z7814 u64 64) u110 110),(R u15 Z706 15)⟩,⟨(R u91 Z1597 91),(R Z5718 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,(R Z6686 u64 64),Z2582,Z2582⟩,⟨Z3489,Z7190,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,Z7347,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5278,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z5859 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z6862 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4281,(R Z7475 u110 110),(R u15 Z301 15)⟩,⟨(R u32 Z1200 32),Z5394,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6164,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2981 121),Z6975,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4524 u103 103),Z7671,(R u4 Z548 4)⟩,⟨(R u91 Z1422 91),(R Z5583 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6450,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R Z3258 u111 111),Z7101,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u15 Z722 15),Z4683,(R (R Z7851 u64 64) u110 110),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),(R (R Z5734 u103 103) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6731,Z2658,Z2658⟩,⟨Z3568,Z7213,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3875,Z7403,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z5301,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1976 u110 110),Z5966,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2822 53),Z6891,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4306,Z7537,(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7009,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4552 u103 103),Z7706,(R u68 Z587 68)⟩,⟨Z1495,Z5675,Z1495,Z1495⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6526,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3321,Z7128,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),(R Z4714 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),Z5789,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2678,Z6756,Z2678,Z2678⟩,⟨Z3632,Z7236,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,Z7273,(R u1 Z11 1)⟩,⟨Z917,(R Z5204 u120 120),Z917,Z917⟩,⟨(R u4 Z1827 4),Z5822,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z6792 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4206,Z7432,(R u68 Z174 68)⟩,⟨(R u86 Z1124 86),Z5339,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2071,Z6054,Z2071,Z2071⟩,⟨(R u121 Z2931 121),(R Z6916 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4472 u103 103),(R Z7596 u64 64),(R u65 Z418 65)⟩,⟨Z1338,(R Z5537 u103 103),Z1338,Z1338⟩,⟨Z2273,Z6326,Z2273,Z2273⟩,⟨Z3100,Z7044,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z684 78),(R Z4633 u120 120),(R Z7758 u64 64),(R u78 Z684 78)⟩,⟨(R u32 Z1555 32),Z5695,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2506 u110 110),Z6634,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3384,(R Z7172 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z7301,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z5251,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5845,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),Z6831,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4248,Z7459,(R (R Z249 u14 14) u22 22)⟩,⟨Z1161,(R Z5370 u103 103),Z1161,Z1161⟩,⟨(R u121 Z2121 121),Z6114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),(R Z6942 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4502,Z7646,(R u78 Z472 78)⟩,⟨(R u91 Z1387 91),(R Z5568 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6394,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3181 u64 64),Z7076,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4664,Z7821,(R u15 Z710 15)⟩,⟨(R u32 Z1609 32),(R Z5722 u103 103),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2599,(R Z6710 u64 64),Z2599,Z2599⟩,⟨Z3498,Z7194,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R Z7373 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5285,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R Z5864 u120 120),Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z6869,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4288,(R Z7482 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R u86 Z1211 86),Z5398,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6178,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3002 57),Z6982,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4533 u103 103),(R Z7677 u64 64),(R u4 Z557 4)⟩,⟨(R u91 Z1430 91),(R Z5654 u103 103),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2409 47),Z6474,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3263 u111 111),Z7110,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z758,Z4691,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5738 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6736,Z2663,Z2663⟩,⟨Z3589,Z7220,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,Z7409,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5305,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1995 47),Z5982,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2875,(R Z6897 u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z366 68),(R Z4380 u103 103),Z7546,(R u68 Z366 68)⟩,⟨Z1300,(R Z5414 u120 120),Z1300,Z1300⟩,⟨(R Z2238 u111 111),Z6250,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3073 u64 64),(R Z7018 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,Z4597,Z7713,Z599⟩,⟨Z1499,Z5679,Z1499,Z1499⟩,⟨(R u47 Z2458 47),Z6546,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3337,Z7139,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),(R Z4719 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5795,Z1765,Z1765⟩,⟨Z2684,Z6762,Z2684,Z2684⟩,⟨Z3639,Z7242,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R Z7279 u110 110),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R Z5224 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1834 4),Z5831,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z6800,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4230,Z7436,(R u1 Z186 1)⟩,⟨(R u86 Z1128 86),Z5356,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6070,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2936 121),Z6924,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4486,(R Z7622 u64 64),(R u65 Z427 65)⟩,⟨(R u91 Z1369 91),(R Z5541 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2280 106),Z6344,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3104,Z7053,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z692 78),Z4645,(R Z7772 u110 110),(R u78 Z692 78)⟩,⟨(R u32 Z1562 32),Z5699,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6654,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7326,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z5260 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z5849 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z6837,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4265,(R Z7464 u110 110),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1172,Z5383,Z1172,Z1172⟩,⟨(R u121 Z2128 121),Z6130,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),Z6953,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4507,Z7654,(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1391 91),(R Z5573 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2351,Z6418,Z2351,Z2351⟩,⟨Z3206,Z7083,Z3206,Z3206⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4672,(R Z7833 u110 110),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u32 Z1617 32),(R Z5726 u103 103),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2608,Z6715,Z2608,Z2608⟩,⟨Z3536,Z7200,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,Z7390,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z5291,Z1023,Z1023⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨(R u53 Z2807 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4296,Z7501,(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5402,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2196 47),Z6194,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z3026 121),Z6990,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4541 u103 103),Z7688,(R u4 Z564 4)⟩,⟨Z1469,(R Z5658 u103 103),Z1469,Z1469⟩,⟨(R u47 Z2413 47),(R Z6490 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3302,(R Z7114 u110 110),Z3302,Z3302⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4696 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1734 u42 42),(R (R Z5743 u103 103) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,Z6743,Z2668,Z2668⟩,⟨Z3595,(R Z7226 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,Z7413,(R u68 Z162 68)⟩,⟨(R u86 Z1107 86),Z5311,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2033,Z6002,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z6902,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4404,Z7555,(R u68 Z373 68)⟩,⟨Z1311,(R Z5521 u103 103),Z1311,Z1311⟩,⟨Z2242,(R Z6278 u110 110),Z2242,Z2242⟩,⟨Z3083,(R Z7023 u110 110),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z631 78),(R Z4608 u120 120),(R Z7728 u110 110),(R u78 Z631 78)⟩,⟨Z1507,(R Z5683 u120 120),Z1507,Z1507⟩,⟨Z2465,(R Z6568 u64 64),Z2465,Z2465⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩,⟨⟨(R Z885 u22 22),Z4725,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1789,Z5801,Z1789,Z1789⟩,⟨Z2696,Z6771,Z2696,Z2696⟩,⟨Z3645,(R Z7247 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R Z7288 u110 110),(R u65 Z20 65)⟩,⟨(R u91 Z952 91),Z5229,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),Z5835,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z6819,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4237 u120 120),Z7442,(R u65 Z208 65)⟩,⟨Z1132,Z5360,Z1132,Z1132⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z6933,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,Z4490,(R Z7632 u64 64),Z436⟩,⟨(R u91 Z1374 91),Z5557,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2285,Z6354,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7068,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4651,Z7797,(R (R u78 Z701 78) u110 110)⟩,⟨(R u15 Z1569 15),Z5705,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,(R Z6670 u64 64),Z2560,Z2560⟩,⟨Z3422,Z7186,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,Z7337,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z5265 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z5854,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6851,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4270 u103 103),(R Z7470 u110 110),(R u78 Z269 78)⟩,⟨Z1181,Z5389,Z1181,Z1181⟩,⟨(R u106 Z2176 106),Z6145,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2977 121),Z6965,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4512,Z7661,(R Z517 u27 27)⟩,⟨(R u32 Z1406 32),Z5579,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2374 u14 14) u42 42),Z6430,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3211,Z7089,Z3211,Z3211⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4677 u120 120),(R (R Z7839 u64 64) u110 110),(R u47 (R u15 Z718 15) 47)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5730 u103 103),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2623,Z6725,Z2623,Z2623⟩,⟨Z3550,Z7205,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,Z7399,(R u4 Z145 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5296,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1972 u110 110),Z5872,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2817 53),Z6886,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4302,Z7516,(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5406,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z6214,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z7000 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4546 u103 103),(R Z7696 u64 64),(R u68 Z580 68)⟩,⟨Z1474,(R Z5662 u103 103),Z1474,Z1474⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6506,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7119,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u78 Z799 78),Z4708,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u106 Z1740 106),(R (R Z5748 u103 103) u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2672,Z6749,Z2672,Z2672⟩,⟨Z3615,Z7230,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3942,(R Z7422 u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1115 86),Z5331,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2044,Z6022,Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z6906,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z384,(R Z4408 u120 120),(R Z7566 u64 64),Z384⟩,⟨Z1319,Z5527,Z1319,Z1319⟩,⟨(R Z2265 u42 42),Z6294,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3089,(R (R Z7033 u64 64) u110 110),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z635 78),Z4617,(R Z7740 u64 64),(R u78 Z635 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5687,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2497,(R Z6598 u64 64),Z2497,Z2497⟩,⟨Z3359,Z7156,Z3359,Z3359⟩⟩,⟨⟨(R Z890 u22 22),Z4732,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1813 u103 103),Z5814,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2707,Z6780,Z2707,Z2707⟩,⟨Z3675,(R Z7256 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33265 ok33265)

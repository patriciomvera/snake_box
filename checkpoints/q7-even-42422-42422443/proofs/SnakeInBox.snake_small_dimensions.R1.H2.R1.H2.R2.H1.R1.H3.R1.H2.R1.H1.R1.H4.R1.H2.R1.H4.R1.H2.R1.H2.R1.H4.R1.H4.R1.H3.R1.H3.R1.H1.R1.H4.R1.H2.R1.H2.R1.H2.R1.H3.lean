import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s17882 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1080958476085461022) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 1044959918186889238) (lf 33538393350157) (lf 33538393350157)) (lf 843875) (lf 3309873)) (node (node (lf 10403029131) (lf 119855223881758) (lf 10403029131) (lf 10403029131)) (node (lf 68723570810909) (lf 1022431477776384068) (lf 68723570810909) (lf 68723570810909)) (lf 1859787) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 8486529193584326639668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1679437) (lf 78068547059726) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 112159112134702)) (node (node (lf 2080595991) (lf 1026938371241181270) (lf 2080595991) (lf 2080595991)) (node (lf 12544308436063486509076) (lf 120960775290912) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1139548161054703836) (lf 136347898544133))) (node (node (node (lf 1597587) (lf 918833285130780702) (lf 1597587) (lf 1597587)) (node (lf 11215841098488869093392) (lf 6644269088) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9003074085041039229092) (lf 3195197)) (node (node (lf 112711552835723) (lf 810742494819418156) (lf 112711552835723) (lf 112711552835723)) (node (lf 97926681079912863791333380) (lf 666609713886167052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175177957) (lf 3416479)) (node (node (lf 14429642899) (lf 117656200593466) (lf 14429642899) (lf 14429642899)) (node (lf 8707800064226900869260) (lf 81367618813972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566517) (lf 1026919680013271092)) (node (node (lf 55528894341157) (lf 1135033558391292006) (lf 55528894341157) (lf 55528894341157)) (lf 1777753) (lf 3260681) (lf 126450682544156))) (node (node (node (lf 1237127) (lf 136347495383070) (lf 1237127) (lf 1237127)) (node (lf 33538930286629) (lf 91266109374502) (lf 33538930286629) (lf 33538930286629)) (lf 66528037642343) (lf 3375445)) (node (node (lf 3288473615) (lf 1035922480751755308) (lf 3288473615) (lf 3288473615)) (node (lf 4899528773) (lf 972854491231813644) (lf 4899528773) (lf 4899528773)) (lf 8523735087) (lf 98959536390151)) (node (node (lf 1269787) (lf 981896877409255500) (lf 1269787) (lf 1269787)) (node (lf 5436465229) (lf 693636810013884438) (lf 5436465229) (lf 5436465229)) (lf 16712130775) (lf 1035941170838618117)) (node (node (lf 10846892702916925472774) (lf 124809334849548) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12765696388194831515674) (lf 3293461) (lf 1135006070465789980))) (node (node (node (lf 1384581) (lf 119852807913502) (lf 1384581) (lf 1384581)) (node (lf 1405154423310975000) (lf 124808529051704) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 909421) (lf 3375461)) (node (node (lf 10134659219) (lf 131949851967534) (lf 10134659219) (lf 10134659219)) (node (lf 15638012101) (lf 990906276626694156) (lf 15638012101) (lf 15638012101)) (lf 16175145169) (lf 8455962629)) (node (node (lf 33537051025429) (lf 1080981565829988436) (lf 33537051025429) (lf 33537051025429)) (node (lf 1080978823225868432) (lf 120956614311962) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16712114393) (lf 119855693938778)) (node (node (lf 15637749927) (lf 81370504724500) (lf 15637749927) (lf 15637749927)) (lf 712783) (lf 3195173) (lf 117656200593436)))) (node (node (node (node (lf 155659) (lf 112155286683678) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 124804904976410) (lf 95119232770189) (lf 95119232770189)) (lf 1892579) (lf 3473717)) (node (node (lf 11476787339) (lf 125352782102558) (lf 11476787339) (lf 11476787339)) (node (lf 4765294659) (lf 124809335324742) (lf 4765294659) (lf 4765294659)) (lf 9224444023323630321834) (lf 3506547)) (node (node (lf 810731505810817156) (lf 8855473082258443518004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12248998395249496195084) (lf 972855590743441422) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2056403) (lf 119855693643822)) (node (node (lf 2214846493) (lf 1135024762298269782) (lf 2214846493) (lf 2214846493)) (node (lf 5839052823) (lf 1044925280483213348) (lf 5839052823) (lf 5839052823)) (lf 2072817) (lf 138547391611004))) (node (node (node (lf 172037) (lf 1080962874132037662) (lf 172037) (lf 172037)) (node (lf 1466419) (lf 124809065988128) (lf 1466419) (lf 1466419)) (lf 108203214782563847118798918) (lf 3178821)) (node (node (lf 7527046280383705464964) (lf 94566456180780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1026930679425286276) (lf 990873291277369356) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906676941) (lf 3539325)) (node (node (lf 2214797335) (lf 119855223881786) (lf 2214797335) (lf 2214797335)) (node (lf 44535523106831) (lf 1044916484389994516) (lf 44535523106831) (lf 44535523106831)) (lf 16712114405) (lf 98964973010996)) (node (node (lf 99517413499043) (lf 16845135932) (lf 99517413499043) (lf 99517413499043)) (lf 8120901717) (lf 3244301) (lf 8455962652))) (node (node (node (lf 139271) (lf 112155823800350) (lf 139271) (lf 139271)) (node (lf 93091568025198314593337380) (lf 1044959919260631078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 66527500738633) (lf 3490133)) (node (node (lf 5435957261) (lf 98964502642734) (lf 5435957261) (lf 5435957261)) (node (lf 5436416069) (lf 7674584201973245181964) (lf 5436416069) (lf 5436416069)) (lf 16040911055) (lf 126450682527749)) (node (node (lf 50031738724379) (lf 1117004866230616140) (lf 50031738724379) (lf 50031738724379)) (node (lf 7583965261) (lf 82467398877206) (lf 7583965261) (lf 7583965261)) (lf 2023639) (lf 125353251864660)) (node (node (lf 1035920284480454790) (lf 78071969841166) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1126020867820241050) (lf 3277079) (lf 8456192028))) (node (node (node (lf 1646737) (lf 8456405022) (lf 1646737) (lf 1646737)) (node (lf 11585104750433446281258) (lf 107758783856700) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 909387) (lf 3506533)) (node (node (lf 10403111059) (lf 1080962874132086836) (lf 10403111059) (lf 10403111059)) (node (lf 5302231115) (lf 666610812324053006) (lf 5302231115) (lf 5302231115)) (lf 958515) (lf 810742499852582956)) (node (node (lf 33537319477261) (lf 125352782102612) (lf 33537319477261) (lf 33537319477261)) (node (lf 14698602707) (lf 3758489632) (lf 14698602707) (lf 14698602707)) (lf 1040507) (lf 125353252077668)) (node (node (lf 3959791659) (lf 1022435872601735188) (lf 3959791659) (lf 3959791659)) (lf 647199) (lf 3227943) (lf 1117018059967332380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807602206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129753983303820) (lf 1022431474957811738) (lf 129753983303820) (lf 129753983303820)) (lf 59930430971941) (lf 3277113)) (node (node (lf 1155085) (lf 126452293746718) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 124809335472216) (lf 1613893) (lf 1613893)) (lf 7584194637) (lf 3424633)) (node (node (lf 98966248267908) (lf 9298239976024551850036) (lf 98966248267908) (lf 98966248267908)) (node (lf 121510062301387) (lf 675621310113693716) (lf 121510062301387) (lf 121510062301387)) (lf 9224480056518695862450) (lf 131950321729582)) (node (node (lf 2214830097) (lf 1117012562812010586) (lf 2214830097) (lf 2214830097)) (node (lf 118211661586583) (lf 91263223595046) (lf 118211661586583) (lf 118211661586583)) (lf 3195139) (lf 98959536406556))) (node (node (node (lf 1220741) (lf 112155286781982) (lf 1220741) (lf 1220741)) (node (lf 11289668610479358230546) (lf 124805576065060) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 9076870068535266394310) (lf 3293509)) (node (node (lf 81605370651179753903570950) (lf 94566456393772) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 98530627489893313900199942) (lf 693631310576697356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906480301) (lf 3441023)) (node (node (lf 3825410069) (lf 126452293746746) (lf 3825410069) (lf 3825410069)) (node (lf 114912858267791) (lf 81367887446036) (lf 114912858267791) (lf 114912858267791)) (lf 16443547829) (lf 131950321729594)) (node (node (lf 125905692598437) (lf 1022407284762116108) (lf 125905692598437) (lf 125905692598437)) (lf 136354006221000) (lf 3211535) (lf 125351036829724))) (node (node (node (lf 598057) (lf 963883575726948382) (lf 598057) (lf 598057)) (node (lf 134152566751380) (lf 124807723647024) (lf 134152566751380) (lf 134152566751380)) (lf 136904835916005) (lf 3473755)) (node (node (lf 9731956877) (lf 113258154016814) (lf 9731956877) (lf 9731956877)) (node (lf 7047094345) (lf 936825693676109836) (lf 7047094345) (lf 7047094345)) (lf 13577312605488510992432) (lf 8455946245)) (node (node (lf 10403070090) (lf 9298140911126400680014) (lf 10403070090) (lf 10403070090)) (node (lf 132505178595529) (lf 1044917583901622294) (lf 132505178595529) (lf 132505178595529)) (lf 66527500640313) (lf 136348368306260)) (node (node (lf 7046766631) (lf 1022435872199081998) (lf 7046766631) (lf 7046766631)) (lf 139103053766861) (lf 3375389) (lf 1117004865827602460))) (node (node (node (lf 7379454317793767374980) (lf 1080981565829988382) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33539064504365) (lf 124808529051708) (lf 33539064504365) (lf 33539064504365)) (lf 109412288176133264657432618) (lf 3309929)) (node (node (lf 14161240211) (lf 9298086853637220974644) (lf 14161240211) (lf 14161240211)) (node (lf 99739700883462732043010058) (lf 675618012652552206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811059) (lf 927836090164428844)) (node (node (lf 10478020865789331144716) (lf 131949851967572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14698569875) (lf 4026990624) (lf 14698569875) (lf 14698569875)) (lf 2056411) (lf 1117019159478976517)) (node (node (lf 11611234467) (lf 124804636344342) (lf 11611234467) (lf 11611234467)) (lf 8523538463) (lf 3440941) (lf 126452293746716)))) (node (node (node (node (lf 1204363) (lf 136347495284766) (lf 1204363) (lf 1204363)) (node (lf 11142328842871013457958) (lf 124805575901216) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 107598678076771388835266596) (lf 3440955)) (node (node (lf 80999653353768227677749252) (lf 1135043453861691422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55530505183301) (lf 639588115048153100) (lf 55530505183301) (lf 55530505183301)) (lf 7315693613) (lf 3187075)) (node (node (lf 10256777031044749778950) (lf 112158642372666) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 121510062301325) (lf 7674539170375017906196) (lf 121510062301325) (lf 121510062301325)) (lf 8121131093) (lf 98964972453940)) (node (node (lf 11476967587) (lf 1117018060370149476) (lf 11476967587) (lf 11476967587)) (node (lf 1108004270019068054) (lf 118753161871416) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3383707) (lf 5637390364))) (node (node (node (lf 188423) (lf 119852807700510) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 1022431475628900388) (lf 1466531) (lf 1466531)) (lf 62129454243941) (lf 3375437)) (node (node (lf 113259295359110) (lf 981879285223211052) (lf 113259295359110) (lf 113259295359110)) (node (lf 127008023109831) (lf 76969035431948) (lf 127008023109831) (lf 127008023109831)) (lf 7584210991) (lf 9059942428)) (node (node (lf 5973155865) (lf 138546921832506) (lf 5973155865) (lf 5973155865)) (node (lf 1071971074416656526) (lf 1044916484390223892) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8523800679) (lf 1035940071326973957)) (node (node (lf 8412526037914533249156) (lf 124803965485068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1117012018962432152) (lf 3178773) (lf 98961684070428))) (node (node (node (lf 1384583) (lf 1117005965339246622) (lf 1384583) (lf 1384583)) (node (lf 1466519) (lf 127558583386160) (lf 1466519) (lf 1466519)) (lf 8855486620552901755048) (lf 3408225)) (node (node (lf 1543675923) (lf 119855223881774) (lf 1543675923) (lf 1543675923)) (node (lf 14564270279) (lf 972854491232043020) (lf 14564270279) (lf 14564270279)) (lf 16175194321) (lf 8925855774)) (node (node (lf 18143888236565) (lf 1080977168723214414) (lf 18143888236565) (lf 18143888236565)) (node (lf 1080978823360118984) (lf 972862187813208090) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712130793) (lf 1117010363385823237)) (node (node (lf 3825606697) (lf 1022407285298987028) (lf 3825606697) (lf 3825606697)) (lf 745559) (lf 3178785) (lf 125351037141020))) (node (node (node (lf 2885787659) (lf 1035947767908483102) (lf 2885787659) (lf 2885787659)) (node (lf 68723570860077) (lf 15235514428) (lf 68723570860077) (lf 68723570860077)) (lf 1941675) (lf 3285391)) (node (node (lf 46731190509587) (lf 8043744285419708792884) (lf 46731190509587) (lf 46731190509587)) (node (lf 14698537163) (lf 990874390923231246) (lf 14698537163) (lf 14698537163)) (lf 2056437) (lf 1135001673023848492)) (node (node (lf 2214846491) (lf 8855419057754612645974) (lf 2214846491) (lf 2214846491)) (node (lf 12544308436063486623812) (lf 14764441632) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1711436586065756220) (lf 131949851967493)) (node (node (lf 26941055131661) (lf 1022425977131155478) (lf 26941055131661) (lf 26941055131661)) (lf 663585) (lf 3457327) (lf 136347898544156))))) (node (node (node (node (node (lf 155655) (lf 1135001672419213342) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 124804904779802) (lf 33538124849165) (lf 33538124849165)) (lf 811075) (lf 3162419)) (node (node (lf 11476770955) (lf 1035953265466703902) (lf 11476770955) (lf 11476770955)) (node (lf 68723570745373) (lf 1022435875822960708) (lf 68723570745373) (lf 68723570745373)) (lf 1859755) (lf 3539313)) (node (node (lf 83418980732527781374738436) (lf 8855464075059188760628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 42336231399437) (lf 78069083930638) (lf 42336231399437) (lf 42336231399437)) (lf 2023635) (lf 113258623778862)) (node (node (lf 2080595983) (lf 1035945570495938646) (lf 2080595983) (lf 2080595983)) (node (lf 1761367) (lf 90163711967268) (lf 1761367) (lf 1761367)) (lf 1720444884832141422) (lf 136348368355448))) (node (node (node (lf 1597603) (lf 927840484519739422) (lf 1597603) (lf 1597603)) (node (lf 91882494582086001678942224) (lf 15234203680) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8707908163813707907236) (lf 3244349)) (node (node (lf 112711552868493) (lf 9297969755648862617644) (lf 112711552868493) (lf 112711552868493)) (node (lf 97926681115941660810297348) (lf 666609714423037964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175177933) (lf 3441021)) (node (node (lf 963853893275631750) (lf 1026940568519524410) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8707854107422429315212) (lf 81367887249428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852564565) (lf 1080962875541815348)) (node (node (lf 88253503491431971867082756) (lf 1117024657439916144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5973401685) (lf 3293449) (lf 131948911771676))) (node (node (node (lf 1368199) (lf 138546787074078) (lf 1368199) (lf 1368199)) (node (lf 33538930286613) (lf 124805710315558) (lf 33538930286613) (lf 33538930286613)) (lf 66527500755017) (lf 3391829)) (node (node (lf 5435957263) (lf 1080958477025542188) (lf 5435957263) (lf 5435957263)) (node (lf 5436416071) (lf 120955674558476) (lf 5436416071) (lf 5436416071)) (lf 7449731119) (lf 98965106622492)) (node (node (lf 32437673631771) (lf 1026932873683042380) (lf 32437673631771) (lf 32437673631771)) (node (lf 62127843434573) (lf 990876590483390486) (lf 62127843434573) (lf 62127843434573)) (lf 2040055) (lf 113258624172110)) (node (node (lf 88859811084653856798556166) (lf 1044959917515800588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 121510733439131) (lf 3162391) (lf 98964502642716))) (node (node (node (lf 1646725) (lf 131948912214046) (lf 1646725) (lf 1646725)) (node (lf 11511308765289616048152) (lf 124809065988152) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 893027) (lf 3391845)) (node (node (lf 10403094675) (lf 138546921832494) (lf 10403094675) (lf 10403094675)) (node (lf 14564335817) (lf 990910674673270796) (lf 14564335817) (lf 14564335817)) (lf 1085498367919587536) (lf 8455962631)) (node (node (lf 33537051025421) (lf 117656200593492) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728595) (lf 90163711868960) (lf 1728595) (lf 1728595)) (lf 16712016089) (lf 1035953265466703877)) (node (node (lf 15637749925) (lf 124804502355988) (lf 15637749925) (lf 15637749925)) (lf 1040471) (lf 3309861) (lf 119855223881756)))) (node (node (node (node (lf 286731) (lf 113254932529182) (lf 286731) (lf 286731)) (node (lf 95119165653132) (lf 84669039607834) (lf 95119165653132) (lf 95119165653132)) (lf 1859779) (lf 3522869)) (node (node (lf 13624270987) (lf 1080990361923141662) (lf 13624270987) (lf 13624270987)) (node (lf 5033730115) (lf 1022435876628267088) (lf 5033730115) (lf 5033730115)) (lf 1941613) (lf 3252619)) (node (node (lf 83572884127876) (lf 9150620987438333214772) (lf 83572884127876) (lf 83572884127876)) (node (lf 12249124497688531386380) (lf 120955808776206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1859795) (lf 125353251864622)) (node (node (lf 2214846489) (lf 9298194960918998990938) (lf 2214846489) (lf 2214846489)) (node (lf 103367511405016791359471638) (lf 936838887815741476) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2040049) (lf 138546921832455))) (node (node (node (lf 303109) (lf 1116991671687872542) (lf 303109) (lf 303109)) (node (lf 3959857203) (lf 15235514400) (lf 3959857203) (lf 3959857203)) (lf 108203214782563847118798886) (lf 3195205)) (node (node (lf 918828891447050372) (lf 918828890439909420) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1026932878448541828) (lf 8559955859918876213260) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906676909) (lf 3359103)) (node (node (lf 3825410071) (lf 1035953265466703930) (lf 3825410071) (lf 3825410071)) (node (lf 7449747535) (lf 8560027921910960783380) (lf 7449747535) (lf 7449747535)) (lf 16712114357) (lf 112159112134714)) (node (node (lf 125905692565667) (lf 1022398488668962828) (lf 125905692565667) (lf 125905692565667)) (lf 8120901657) (lf 3260685) (lf 810742494416699420))) (node (node (node (lf 204807) (lf 963882476215304222) (lf 204807) (lf 204807)) (node (lf 93091568025196665124454420) (lf 15234170928) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 66527500738601) (lf 3424599)) (node (node (lf 3288604689) (lf 125351036928046) (lf 3288604689) (lf 3288604689)) (node (lf 5973286981) (lf 990882087370522636) (lf 5973286981) (lf 5973286981)) (lf 1974385) (lf 131950321729564)) (node (node (lf 50031738740763) (lf 1135019264740130892) (lf 50031738740763) (lf 50031738740763)) (node (lf 7583965257) (lf 936831191234117654) (lf 7583965257) (lf 7583965257)) (lf 2039929) (lf 126450682986501)) (node (node (lf 1384489) (lf 1022424877082640398) (lf 1384489) (lf 1384489)) (lf 1126020867820175514) (lf 3293463) (lf 1026932871938015260))) (node (node (node (lf 1384601) (lf 981902372551442462) (lf 1384601) (lf 1384601)) (node (lf 11585104750433446215706) (lf 124807723647036) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 909355) (lf 3539301)) (node (node (lf 12013723795) (lf 1135006070465839156) (lf 12013723795) (lf 12013723795)) (node (lf 6107537483) (lf 666610814203101198) (lf 6107537483) (lf 6107537483)) (lf 974947) (lf 810742494416699399)) (node (node (lf 33537050976269) (lf 1117019159478976596) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430134467) (lf 4026925088) (lf 14430134467) (lf 14430134467)) (lf 1007707) (lf 125352782102535)) (node (node (lf 3959808043) (lf 124809334915092) (lf 3959808043) (lf 3959808043)) (lf 1040415) (lf 3260711) (lf 125352782102556)))) (node (node (node (node (lf 1204357) (lf 125351036829726) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1022435873004388378) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 57731139018789) (lf 3309881)) (node (node (lf 15944059559947) (lf 1117024657037197342) (lf 15944059559947) (lf 15944059559947)) (node (lf 55530505150531) (lf 1044959922616074328) (lf 55530505150531) (lf 55530505150531)) (lf 7584194605) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 1080962875072053300) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 121510062301381) (lf 675621311724306452) (lf 121510062301381) (lf 121510062301381)) (lf 2007157) (lf 136348368306222)) (node (node (lf 10625473221738958618640) (lf 1135026961321525338) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 135804116066455) (lf 1044926379994775590) (lf 135804116066455) (lf 135804116066455)) (lf 3227907) (lf 3892559900))) (node (node (node (lf 1351813) (lf 113254932627486) (lf 1351813) (lf 1351813)) (node (lf 1482931) (lf 90166597746724) (lf 1482931) (lf 1482931)) (lf 9076870068535266394278) (lf 3342661)) (node (node (lf 79174434898054) (lf 8043744281021662281772) (lf 79174434898054) (lf 79174434898054)) (node (lf 98531217821735768226848774) (lf 693631312455745548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7584211047) (lf 3473791)) (node (node (lf 5972893717) (lf 1135039055815114810) (lf 5972893717) (lf 5972893717)) (node (lf 131405666967695) (lf 936830091722719252) (lf 131405666967695) (lf 131405666967695)) (lf 8523817079) (lf 136348368306234)) (node (node (lf 125906229502117) (lf 124803965386764) (lf 125906229502117) (lf 125906229502117)) (lf 119311374549144) (lf 3244303) (lf 131948911902748))) (node (node (node (lf 79791760605869320014184452) (lf 981897974504865822) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1098977826827436180) (lf 124808529051696) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136905372803301) (lf 3490139)) (node (node (lf 14026940559) (lf 117653516222510) (lf 14026940559) (lf 14026940559)) (node (lf 7047159881) (lf 972854491231944716) (lf 7047159881) (lf 7047159881)) (lf 13577312605488510795824) (lf 8926511132)) (node (node (lf 119857170497674) (lf 981897976920883278) (lf 119857170497674) (lf 119857170497674)) (node (lf 132505178595473) (lf 972859988790181910) (lf 132505178595473) (lf 132505178595473)) (lf 13872496543863466164312) (lf 8926511188)) (node (node (lf 3288670245) (lf 1044959917650018318) (lf 3288670245) (lf 3288670245)) (lf 14832845004) (lf 3391773) (lf 112158642372636))) (node (node (node (lf 1138699) (lf 1117010363385823262) (lf 1138699) (lf 1138699)) (node (lf 33539064504349) (lf 118753900298300) (lf 33539064504349) (lf 33539064504349)) (lf 1958125) (lf 3342697)) (node (node (lf 7748434236364146507923) (lf 927840487741177908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893214411) (lf 675618013189423118) (lf 13893214411) (lf 13893214411)) (lf 679987) (lf 94566926155820)) (node (node (lf 10478020867438799912972) (lf 136347898544212) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 48933972369477) (lf 127550328602656) (lf 48933972369477) (lf 48933972369477)) (lf 2072701) (lf 1135033558256893957)) (node (node (lf 11611234443) (lf 82470016352278) (lf 11611234443) (lf 11611234443)) (lf 8523472927) (lf 3457325) (lf 1117024657037197340)))) (node (node (node (node (lf 1335435) (lf 138546786975774) (lf 1335435) (lf 1335435)) (node (lf 11142328842320922066958) (lf 124805710135328) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 130307766132901) (lf 3473723)) (node (node (lf 81000833945388945089052676) (lf 136347898544158) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55531042054213) (lf 639588116121894924) (lf 55531042054213) (lf 55531042054213)) (lf 8389501005) (lf 3219847)) (node (node (lf 10268893331) (lf 1135020364117164090) (lf 10268893331) (lf 10268893331)) (node (lf 130306960629957) (lf 990876590349172756) (lf 130306960629957) (lf 130306960629957)) (lf 8121131061) (lf 918833288956182580)) (node (node (lf 12013838499) (lf 1135032458879664228) (lf 12013838499) (lf 12013838499)) (node (lf 9076770979996205891734) (lf 120960775290940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761) (lf 117653515780124))) (node (node (node (lf 319495) (lf 125351036928030) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 1022435873675477028) (lf 1466515) (lf 1466515)) (lf 66527500755045) (lf 3440973)) (node (node (lf 1187857) (lf 1026915281496997932) (lf 1187857) (lf 1187857)) (node (lf 8486430125394151096454) (lf 76969572302860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735143) (lf 8925855772)) (node (node (lf 10268893333) (lf 927853681880711244) (lf 10268893333) (lf 10268893333)) (node (lf 1071971074416623758) (lf 990899680093700116) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8523800663) (lf 112158642372613)) (node (node (lf 8412526040113556504708) (lf 1022424876948422668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 136354006106264) (lf 3195157) (lf 1026919677798285340))) (node (node (node (lf 1646727) (lf 1135020364117164062) (lf 1646727) (lf 1646727)) (node (lf 1368215) (lf 6644269112) (lf 1368215) (lf 1368215)) (lf 9150634525732254580904) (lf 3440993)) (node (node (lf 1812111379) (lf 1035953265466703918) (lf 1812111379) (lf 1812111379)) (node (lf 15638012103) (lf 120955674787852) (lf 15638012103) (lf 15638012103)) (lf 16175177961) (lf 113258757996574)) (node (node (lf 18143888236557) (lf 1117005965742243918) (lf 18143888236557) (lf 18143888236557)) (node (lf 941365585509941392) (lf 120956614082586) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130777) (lf 117656670683222)) (node (node (lf 7046832169) (lf 1022408384810631188) (lf 7046832169) (lf 7046832169)) (lf 745551) (lf 3211553) (lf 131948912214044))) (node (node (node (lf 5033271307) (lf 1080983764853276702) (lf 5033271307) (lf 5033271307)) (node (lf 68723570860061) (lf 127550328954940) (lf 68723570860061) (lf 68723570860061)) (lf 1958115) (lf 3408241)) (node (node (lf 29139004497941) (lf 963869284760207412) (lf 29139004497941) (lf 29139004497941)) (node (lf 13893197963) (lf 8559964868217642598414) (lf 13893197963) (lf 13893197963)) (lf 2007267) (lf 94566926499884)) (node (node (lf 18144022421519) (lf 9298140915524447191126) (lf 18144022421519) (lf 18144022421519)) (node (lf 12544182333624451366932) (lf 127550328635424) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1711436586065690684) (lf 131950321844336)) (node (node (lf 24741897609229) (lf 1022431474689376278) (lf 24741897609229) (lf 24741897609229)) (lf 5973352481) (lf 3211569) (lf 138546921832476))))) (node (node (node (node (node (lf 286727) (lf 94566456066078) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651620) (lf 1022407285701640218) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 811043) (lf 3375413)) (node (node (lf 13624254603) (lf 1080989262411497502) (lf 13624254603) (lf 13624254603)) (node (lf 11658617006051033448476) (lf 124809335308356) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 2056363) (lf 3359091)) (node (node (lf 83418980840614172431630340) (lf 9150611980239078457396) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 44535388872717) (lf 78069352366094) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 8926167086)) (node (node (lf 2080563215) (lf 1080981566769725526) (lf 2080563215) (lf 2080563215)) (node (lf 5973401623) (lf 90163980402724) (lf 5973401623) (lf 5973401623)) (lf 16980582641) (lf 136347898544135))) (node (node (node (lf 7158066364012550996100) (lf 98961684070430) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124826914795094032) (lf 124807723647008) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 9003074083391570215076) (lf 3350935)) (node (node (lf 774698310208405636) (lf 810742499382820908) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 918844288368394372) (lf 666609714691473420) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175177901) (lf 3473789)) (node (node (lf 1253401) (lf 1080983764853276730) (lf 1253401) (lf 1253401)) (node (lf 1695823) (lf 936830091722489876) (lf 1695823) (lf 1695823)) (lf 7852564533) (lf 1116991672560844852)) (node (node (lf 88255274378863047984037892) (lf 1135039055949430896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 66526426882133) (lf 3326217) (lf 136347495153692))) (node (node (node (lf 1630343) (lf 8456192030) (lf 1630343) (lf 1630343)) (node (lf 31339638464533) (lf 1022424878693253158) (lf 31339638464533) (lf 31339638464533)) (lf 66527500754985) (lf 3424597)) (node (node (lf 2214731789) (lf 1116987274044571692) (lf 2214731789) (lf 2214731789)) (node (lf 5973286983) (lf 1044912086343483404) (lf 5973286983) (lf 5973286983)) (lf 16175194343) (lf 8925954076)) (node (node (lf 50029859676187) (lf 1035940072937799756) (lf 50029859676187) (lf 50029859676187)) (node (lf 5436465225) (lf 82466593570838) (lf 5436465225) (lf 5436465225)) (lf 16577781975) (lf 113258154016775)) (node (node (lf 10847144904496058220550) (lf 124804099473422) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 121510733373595) (lf 3211543) (lf 131948912001052))) (node (node (node (lf 1253521) (lf 136347495596062) (lf 1253521) (lf 1253521)) (node (lf 1405189058262794264) (lf 15235514424) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 893003) (lf 3424613)) (node (node (lf 12013707411) (lf 927840484519788596) (lf 12013707411) (lf 12013707411)) (node (lf 15638077641) (lf 5534689832924518449166) (lf 15638077641) (lf 15638077641)) (lf 974965) (lf 9060728862)) (node (node (lf 18143888187405) (lf 119855223881812) (lf 18143888187405) (lf 18143888187405)) (node (lf 5839167571) (lf 90163980304416) (lf 5839167571) (lf 5839167571)) (lf 1121531563521933528) (lf 1117018060839911524)) (node (node (lf 1400875) (lf 1022424877485293588) (lf 1400875) (lf 1400875)) (lf 712735) (lf 3162407) (lf 1035953265466703900)))) (node (node (node (node (lf 548875) (lf 5637521438) (lf 548875) (lf 548875)) (node (lf 129753983303844) (lf 124804905009178) (lf 129753983303844) (lf 129753983303844)) (lf 1859747) (lf 3178809)) (node (node (lf 11476885643) (lf 1117019159478976542) (lf 11476885643) (lf 11476885643)) (node (lf 13356277955) (lf 124809335406672) (lf 13356277955) (lf 13356277955)) (lf 7584194661) (lf 3375481)) (node (node (lf 810731505810817156) (lf 1035926878798266420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12249124496039062568972) (lf 1044913185855111182) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1859763) (lf 126450682675205)) (node (node (lf 2214846481) (lf 1035947769519194202) (lf 2214846481) (lf 2214846481)) (node (lf 135804250415303) (lf 8560172045895129923620) (lf 135804250415303) (lf 135804250415303)) (lf 16913465584) (lf 94560953024540))) (node (node (node (lf 565253) (lf 1135006070465789982) (lf 565253) (lf 565253)) (node (lf 3959840803) (lf 127558583386144) (lf 3959840803) (lf 3959840803)) (lf 128108608413863) (lf 3227973)) (node (node (lf 918828891648401540) (lf 927836089694666796) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1026932878649892996) (lf 5682272791614206427148) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16980484301) (lf 3383707)) (node (node (lf 5972893719) (lf 1117018059967332410) (lf 5972893719) (lf 5972893719)) (node (lf 5302181903) (lf 747678906030800916) (lf 5302181903) (lf 5302181903)) (lf 16980549861) (lf 8926167098)) (node (node (lf 125906229436579) (lf 1022401787203895308) (lf 125906229436579) (lf 125906229436579)) (lf 136903762043081) (lf 3293453) (lf 94561892663324))) (node (node (node (lf 598033) (lf 1117004865827602462) (lf 598033) (lf 598033)) (node (lf 99517749035156) (lf 6644269104) (lf 99517749035156) (lf 99517749035156)) (lf 108807751456828358694338600) (lf 3359067)) (node (node (lf 5436088337) (lf 8456192046) (lf 5436088337) (lf 5436088337)) (node (lf 7047028805) (lf 747674507984289804) (lf 7047028805) (lf 7047028805)) (lf 62129454063665) (lf 136348368306204)) (node (node (lf 50031738707979) (lf 113258154065998) (lf 50031738707979) (lf 50031738707979)) (node (lf 114912858317001) (lf 972859988789952534) (lf 114912858317001) (lf 114912858317001)) (lf 66528440295513) (lf 126452763508820)) (node (node (lf 3288670247) (lf 1022425976594284558) (lf 3288670247) (lf 3288670247)) (lf 9224362949183415074970) (lf 3326231) (lf 1035940071326973980))) (node (node (node (lf 1646745) (lf 1026938369496236062) (lf 1646745) (lf 1646745)) (node (lf 94905178115550791936065562) (lf 108858295500860) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 811051) (lf 3359079)) (node (node (lf 14161207443) (lf 98964502691892) (lf 14161207443) (lf 14161207443)) (node (lf 5167996939) (lf 5682272792713718054926) (lf 5167996939) (lf 5167996939)) (lf 974931) (lf 94566925942828)) (node (node (lf 10478020867438799962132) (lf 126452293746772) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14430134419) (lf 114354578391072) (lf 14430134419) (lf 14430134419)) (lf 1007675) (lf 125353386295396)) (node (node (lf 3959775267) (lf 1044959918052671508) (lf 3959775267) (lf 3959775267)) (lf 8523571231) (lf 3309863) (lf 1080990361923141660)))) (node (node (node (node (lf 1138823) (lf 126450682675230) (lf 1138823) (lf 1138823)) (node (lf 129753983254668) (lf 124809334964250) (lf 129753983254668) (lf 129753983254668)) (lf 107598678076773038304280644) (lf 3359035)) (node (node (lf 42333143965709) (lf 1135039055815114782) (lf 42333143965709) (lf 42333143965709)) (node (lf 55531042021443) (lf 127558584336488) (lf 55531042021443) (lf 55531042021443)) (lf 8389501029) (lf 3473785)) (node (node (lf 84023517438318590189256710) (lf 1116991672091082804) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 114912724033677) (lf 693635708623208468) (lf 114912724033677) (lf 114912724033677)) (lf 8389599349) (lf 138547391594542)) (node (node (lf 2617548835) (lf 1035953267077333092) (lf 2617548835) (lf 2617548835)) (node (lf 1108004270019068102) (lf 1044926379994841126) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3416479) (lf 112155286552604))) (node (node (node (lf 1613957) (lf 5637619742) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 124805576097828) (lf 12148170915) (lf 12148170915)) (lf 9076870067985174806694) (lf 3342663)) (node (node (lf 927820697673220230) (lf 8855401020266358947884) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 98531217821735768159698950) (lf 7969687071156861091852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523751535) (lf 3506559)) (node (node (lf 3825475609) (lf 131949851967546) (lf 3825475609) (lf 3825475609)) (node (lf 1071971074416656582) (lf 972858889278554132) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8121147495) (lf 138547391594554)) (node (node (lf 6641602578041397330052) (lf 124803965452300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 136354006220952) (lf 3293455) (lf 8456093724))) (node (node (node (lf 1187975) (lf 1026933971449659422) (lf 1187975) (lf 1187975)) (node (lf 1098977826827436180) (lf 124809065988144) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 9150666052579048063176) (lf 3539291)) (node (node (lf 14026940557) (lf 125351037141038) (lf 14026940557) (lf 14026940557)) (node (lf 13490512069) (lf 76969840934924) (lf 13490512069) (lf 13490512069)) (lf 16175194345) (lf 8455946247)) (node (node (lf 14631002258) (lf 1026933973194670158) (lf 14631002258) (lf 14631002258)) (node (lf 132505178579145) (lf 84666422132762) (lf 132505178579145) (lf 132505178579145)) (lf 13872496543863466164280) (lf 8456404999)) (node (node (lf 3825541157) (lf 1022401787740766228) (lf 3825541157) (lf 3825541157)) (lf 16913244378) (lf 3490077) (lf 963883575726948380))) (node (node (node (lf 1006739467) (lf 1135024762163740702) (lf 1006739467) (lf 1006739467)) (node (lf 68723570860085) (lf 124809065988156) (lf 68723570860085) (lf 68723570860085)) (lf 1941731) (lf 3359083)) (node (node (lf 1220629) (lf 1026919677798547508) (lf 1220629) (lf 1220629)) (node (lf 14698520779) (lf 675618013457858574) (lf 14698520779) (lf 14698520779)) (lf 111830139851395718072385586) (lf 1026915281966759980)) (node (node (lf 18144022454295) (lf 138546921832532) (lf 18144022454295) (lf 18144022454295)) (node (lf 46734814781461) (lf 114354578489376) (lf 46734814781461) (lf 46734814781461)) (lf 1711436586065756268) (lf 126452293746693)) (node (node (lf 94569476931722) (lf 124804636573718) (lf 94569476931722) (lf 94569476931722)) (lf 729169) (lf 3506477) (lf 1135039055815114780)))) (node (node (node (node (lf 1597579) (lf 8456093726) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 15234105376) (lf 62125695688749) (lf 62125695688749)) (lf 128108474179749) (lf 3506491)) (node (node (lf 81000834017453136398098436) (lf 138546921832478) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 55531042086981) (lf 5682263784414951669772) (lf 55531042086981) (lf 55531042086981)) (lf 8389500973) (lf 3375485)) (node (node (lf 118207768879251) (lf 125351037141050) (lf 118207768879251) (lf 118207768879251)) (node (lf 121509793800333) (lf 738671705165398036) (lf 121509793800333) (lf 121509793800333)) (lf 8389566565) (lf 98964972666932)) (node (node (lf 1351717) (lf 1080990362862747750) (lf 1351717) (lf 1351717)) (node (lf 1108004270018969750) (lf 990910679236673616) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3211529) (lf 119852807471132))) (node (node (node (lf 581639) (lf 126450682773534) (lf 581639) (lf 581639)) (node (lf 1482805) (lf 124809335046180) (lf 1482805) (lf 1482805)) (lf 57731273498697) (lf 3457357)) (node (node (lf 1140973581) (lf 8855473077860397006892) (lf 1140973581) (lf 1140973581)) (node (lf 8486466154191170060422) (lf 76969840738316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927727) (lf 9060073500)) (node (node (lf 14563877015) (lf 112158642438220) (lf 14563877015) (lf 14563877015)) (node (lf 1071970524325265550) (lf 990906277163565076) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7986798679) (lf 112159112544332)) (node (node (lf 8412526040113757855876) (lf 1022431474018287628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1794139) (lf 3227925) (lf 1035926877187244060))) (node (node (node (lf 1187973) (lf 113258154016798) (lf 1187973) (lf 1187973)) (node (lf 2023575) (lf 15234203704) (lf 2023575) (lf 2023575)) (lf 9150666052579047833768) (lf 3490145)) (node (node (lf 1812127763) (lf 1117018059967332398) (lf 1812127763) (lf 1812127763)) (node (lf 14027399365) (lf 1044912086343712780) (lf 14027399365) (lf 14027399365)) (lf 132507057856721) (lf 126450682544133)) (node (node (lf 33537319477275) (lf 1135020364251758670) (lf 33537319477275) (lf 33537319477275)) (node (lf 1080978823360118928) (lf 936833390257602586) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 136905775456473) (lf 117656200593415)) (node (node (lf 7046897705) (lf 124804502257684) (lf 7046897705) (lf 7046897705)) (lf 1040475) (lf 3277089) (lf 8456405020))) (node (node (node (lf 1812062219) (lf 1117012562409111582) (lf 1812062219) (lf 1812062219)) (node (lf 33538661785629) (lf 127558583386172) (lf 33538661785629) (lf 33538661785629)) (lf 1958091) (lf 3441009)) (node (node (lf 46732801155093) (lf 9298140896832749518900) (lf 46732801155093) (lf 46732801155093)) (node (lf 14698504387) (lf 693632410088325134) (lf 14698504387) (lf 14698504387)) (lf 2007251) (lf 98964972404782)) (node (node (lf 2214846487) (lf 981902374967394390) (lf 2214846487) (lf 2214846487)) (node (lf 12544308436063486623764) (lf 972885277557686304) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16980549853) (lf 131949851967495)) (node (node (lf 33538393350181) (lf 1022435872735952918) (lf 33538393350181) (lf 33538393350181)) (lf 193519952724000) (lf 3244337) (lf 94561892663326))))) (node (node (node (node (node (lf 548871) (lf 98959536537630) (lf 548871) (lf 548871)) (node (lf 90673421238057828838834188) (lf 124804904910874) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1876195) (lf 3424565)) (node (node (lf 10403045515) (lf 1135032458745249822) (lf 10403045515) (lf 10403045515)) (node (lf 11658900734476825231388) (lf 1044959921273897028) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 1663147) (lf 3424627)) (node (node (lf 83418980840616371656237060) (lf 1026919679543509044) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12249124497688531386436) (lf 936826793187606542) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056419) (lf 117656670355502)) (node (node (lf 18144022470673) (lf 1117010363788755030) (lf 18144022470673) (lf 18144022470673)) (node (lf 48934106488855) (lf 1044925280483147812) (lf 48934106488855) (lf 48934106488855)) (lf 2072825) (lf 138546921832453))) (node (node (node (lf 106501) (lf 963869282075574302) (lf 106501) (lf 106501)) (node (lf 11216124826914660876304) (lf 124808529051680) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1892455) (lf 3547567)) (node (node (lf 918813498284261508) (lf 1135001672419328044) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8412634141899923931268) (lf 7674512144379207122956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16980484325) (lf 3506557)) (node (node (lf 1677910037) (lf 1135026961187029050) (lf 1677910037) (lf 1677910037)) (node (lf 5436465223) (lf 120956211429396) (lf 5436465223) (lf 5436465223)) (lf 7852433461) (lf 1135006071070359604)) (node (node (lf 88255274414891845003001860) (lf 1135043453995942008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8120901719) (lf 3195149) (lf 138546786844700))) (node (node (node (lf 57349) (lf 927853678659469342) (lf 57349) (lf 57349)) (node (lf 33538661720085) (lf 124809335062566) (lf 33538661720085) (lf 33538661720085)) (lf 66528037642341) (lf 3473749)) (node (node (lf 3288473613) (lf 1135001672554086444) (lf 3288473613) (lf 3288473613)) (node (lf 7047028807) (lf 738667308729532428) (lf 7047028807) (lf 7047028807)) (lf 16175194319) (lf 125353251864604)) (node (node (lf 32437539397643) (lf 1080976069211586636) (lf 32437539397643) (lf 32437539397643)) (node (lf 7583965263) (lf 82467130441750) (lf 7583965263) (lf 7583965263)) (lf 2023655) (lf 113258758389838)) (node (node (lf 15503515811) (lf 124804099604494) (lf 15503515811) (lf 15503515811)) (lf 1126020867820241098) (lf 3227927) (lf 138546787074076))) (node (node (node (lf 1384593) (lf 138546787287070) (lf 1384593) (lf 1384593)) (node (lf 11511308765289616048152) (lf 127558583386168) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 892971) (lf 3457381)) (node (node (lf 14161191059) (lf 981883680853540916) (lf 14161191059) (lf 14161191059)) (node (lf 15638143177) (lf 5682263785514463297550) (lf 15638143177) (lf 15638143177)) (lf 958547) (lf 94566925844524)) (node (node (lf 33537319477269) (lf 1117018059967332436) (lf 33537319477269) (lf 33537319477269)) (node (lf 6107603027) (lf 91263491948576) (lf 6107603027) (lf 6107603027)) (lf 1024123) (lf 125352782102533)) (node (node (lf 3154485291) (lf 1022431474555158548) (lf 3154485291) (lf 3154485291)) (lf 1040463) (lf 3211559) (lf 1080989262411497500)))) (node (node (node (node (lf 286739) (lf 117653515911198) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 1022424877887946778) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1876069) (lf 3227961)) (node (node (lf 13624369291) (lf 1135033558256893982) (lf 13624369291) (lf 13624369291)) (node (lf 14161584323) (lf 1044959922079203408) (lf 14161584323) (lf 14161584323)) (lf 8389533805) (lf 3408249)) (node (node (lf 98966046916740) (lf 9150666023434607001652) (lf 98966046916740) (lf 98966046916740)) (node (lf 12249124497688531337228) (lf 936826793187737614) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1728691) (lf 126452763508782)) (node (node (lf 2214830105) (lf 1080983765792981082) (lf 2214830105) (lf 2214830105)) (node (lf 119311441649815) (lf 990906278237306916) (lf 119311441649815) (lf 119311441649815)) (lf 3162371) (lf 3087253532))) (node (node (node (lf 1155205) (lf 98964502642718) (lf 1155205) (lf 1155205)) (node (lf 3959840787) (lf 124805575999524) (lf 3959840787) (lf 3959840787)) (lf 131407143297191) (lf 3260741)) (node (node (lf 81604190059559036492267526) (lf 963864884029325356) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1630279) (lf 675616912067182604) (lf 1630279) (lf 1630279)) (lf 16980484269) (lf 3408255)) (node (node (lf 2214797333) (lf 125352782102586) (lf 2214797333) (lf 2214797333)) (node (lf 114912858300559) (lf 81367887380500) (lf 114912858300559) (lf 114912858300559)) (lf 16980549813) (lf 125353251864634)) (node (node (lf 99517413531813) (lf 124803965255692) (lf 99517413531813) (lf 99517413531813)) (lf 136903762043033) (lf 3162383) (lf 1135001672419213340))) (node (node (node (lf 598041) (lf 112158642372638) (lf 598041) (lf 598041)) (node (lf 134152566751396) (lf 15234203696) (lf 134152566751396) (lf 134152566751396)) (lf 132506789404901) (lf 3440987)) (node (node (lf 5436219409) (lf 112158642372654) (lf 5436219409) (lf 5436219409)) (node (lf 5973352521) (lf 76969840869388) (lf 5973352521) (lf 5973352521)) (lf 13577312605488510992464) (lf 138547391594524)) (node (node (lf 85232590831888008332066826) (lf 963883578411368526) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132505178595533) (lf 120956345647126) (lf 132505178595533) (lf 132505178595533)) (lf 66528440295481) (lf 131950321729620)) (node (node (lf 3825541159) (lf 1022431474152505358) (lf 3825541159) (lf 3825541159)) (lf 1126020317460381850) (lf 3162395) (lf 1080976068271767580))) (node (node (node (lf 1646761) (lf 1035945568885194782) (lf 1646761) (lf 1646761)) (node (lf 11585104749883086422042) (lf 114355853721660) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 614443) (lf 3424615)) (node (node (lf 12013756563) (lf 918833288486420532) (lf 12013756563) (lf 12013756563)) (node (lf 6107521035) (lf 675618011578810382) (lf 6107521035) (lf 6107521035)) (lf 974899) (lf 918828890909671468)) (node (node (lf 10478020867438799962124) (lf 1117024657037197396) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14698569923) (lf 127550328537120) (lf 14698569923) (lf 14698569923)) (lf 2072827) (lf 1080990361923141637)) (node (node (lf 3959775243) (lf 1022401787874983958) (lf 3959775243) (lf 3959775243)) (lf 8523538511) (lf 3326247) (lf 1117019159478976540)))) (node (node (node (node (lf 1204359) (lf 131948911902750) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1044959918455324698) (lf 26941189316623) (lf 26941189316623)) (lf 107598678076773038304280612) (lf 3391803)) (node (node (lf 42334217805837) (lf 131949851967518) (lf 42334217805837) (lf 42334217805837)) (node (lf 46734412161093) (lf 5534662810227242549260) (lf 46734412161093) (lf 46734412161093)) (lf 7315693645) (lf 3506553)) (node (node (lf 10256777027746147745798) (lf 1135006070600597556) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 130306960662733) (lf 693635710502256660) (lf 130306960662733) (lf 130306960662733)) (lf 8121131109) (lf 8926511150)) (node (node (lf 11208532131) (lf 1080989263351119972) (lf 11208532131) (lf 11208532131)) (node (lf 972895731106496662) (lf 127550328602672) (lf 972895731106496662) (lf 972895731106496662)) (lf 3514795) (lf 113254932398108))) (node (node (node (lf 122887) (lf 117653516009502) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 1022424878559035428) (lf 12148170899) (lf 12148170899)) (lf 1908841) (lf 3244363)) (node (node (lf 113259362508934) (lf 963864886713696300) (lf 113259362508934) (lf 113259362508934)) (node (lf 118211393151171) (lf 990876589812301836) (lf 118211393151171) (lf 118211393151171)) (lf 7584211023) (lf 3539327)) (node (node (lf 5972959257) (lf 136347898544186) (lf 5972959257) (lf 5972959257)) (node (lf 936862535504150670) (lf 120956211658772) (lf 936862535504150670) (lf 936862535504150670)) (lf 8121147479) (lf 8926511162)) (node (node (lf 8412490009117514285188) (lf 76972458213388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1117012018962432152) (lf 3326223) (lf 98959939239964))) (node (node (node (lf 1253511) (lf 1035941170838618142) (lf 1253511) (lf 1253511)) (node (lf 134152566636692) (lf 15235514416) (lf 134152566636692) (lf 134152566636692)) (lf 9150666052579048063144) (lf 3318163)) (node (node (lf 1204243) (lf 8456405038) (lf 1204243) (lf 1204243)) (node (lf 14027399367) (lf 936825693676208140) (lf 14027399367) (lf 14027399367)) (lf 132507192074449) (lf 9060728860)) (node (node (lf 14631002250) (lf 1035941172449427534) (lf 14631002250) (lf 14631002250)) (node (lf 132505178579089) (lf 936833390257373210) (lf 132505178579089) (lf 132505178579089)) (lf 13872496543863466033208) (lf 1035945568885194757)) (node (node (lf 7046766629) (lf 124804502126612) (lf 7046766629) (lf 7046766629)) (lf 16913244364) (lf 3522845) (lf 113258154016796))) (node (node (node (lf 1812045835) (lf 117656200593438) (lf 1812045835) (lf 1812045835)) (node (lf 33539064438813) (lf 14764761148) (lf 33539064438813) (lf 33539064438813)) (lf 1941707) (lf 3457387)) (node (node (lf 29139004465171) (lf 98964502904884) (lf 29139004465171) (lf 29139004465171)) (node (lf 13893198019) (lf 7969669057857863204878) (lf 13893198019) (lf 13893198019)) (lf 2023669) (lf 1116987274514333740)) (node (node (lf 18144022454287) (lf 8412697199984778100822) (lf 18144022454287) (lf 18144022454287)) (node (lf 48933972254741) (lf 118753161871392) (lf 48933972254741) (lf 48933972254741)) (lf 14020088513050675347516) (lf 126452293746695)) (node (node (lf 1417261) (lf 1022424877619511318) (lf 1417261) (lf 1417261)) (lf 729121) (lf 3522861) (lf 131949851967516)))) (node (node (node (node (lf 1335443) (lf 98959939239966) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 15234170912) (lf 62125695672361) (lf 62125695672361)) (lf 9003074085041039229124) (lf 3522875)) (node (node (lf 95117487743115) (lf 94566456082476) (lf 95117487743115) (lf 95117487743115)) (node (lf 97926090784102505085681668) (lf 666609712812425228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7315497005) (lf 3391869)) (node (node (lf 14429659287) (lf 8456405050) (lf 14429659287) (lf 14429659287)) (node (lf 8707854109071898132676) (lf 81367081943060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566549) (lf 98961684070407)) (node (node (lf 55528894308389) (lf 1117019159881777254) (lf 55528894308389) (lf 55528894308389)) (lf 1108003719927611542) (lf 3227913) (lf 125351036698652))) (node (node (node (lf 1171591) (lf 131948912001054) (lf 1171591) (lf 1171591)) (node (lf 31339638579221) (lf 1044959919126413348) (lf 31339638579221) (lf 31339638579221)) (lf 57731273498665) (lf 3490125)) (node (node (lf 2214731791) (lf 9150620983040286703660) (lf 2214731791) (lf 2214731791)) (node (lf 1646665) (lf 936825693675978764) (lf 1646665) (lf 1646665)) (lf 8523735119) (lf 98964972404764)) (node (node (lf 14563877013) (lf 963882478899740748) (lf 14563877013) (lf 14563877013)) (node (lf 1712209) (lf 693636808134836246) (lf 1712209) (lf 1712209)) (lf 16712130791) (lf 112158642372615)) (node (node (lf 1368103) (lf 1022435872064864268) (lf 1368103) (lf 1368103)) (lf 6107586587) (lf 3277077) (lf 1080962874132037660))) (node (node (node (lf 1253509) (lf 117653516222494) (lf 1253509) (lf 1253509)) (node (lf 135251876954262) (lf 124807723647032) (lf 135251876954262) (lf 135251876954262)) (lf 9150666052578913616040) (lf 3514795)) (node (node (lf 3422773267) (lf 125352782102574) (lf 3422773267) (lf 3422773267)) (node (lf 14564270277) (lf 990899679556829196) (lf 14564270277) (lf 14564270277)) (lf 16175177937) (lf 138547391594526)) (node (node (lf 15944730714125) (lf 1026938369496236116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1080978823360086160) (lf 972862187813437466) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16712114409) (lf 1035947767908483077)) (node (node (lf 11342766245) (lf 124804502323220) (lf 11342766245) (lf 11342766245)) (lf 745503) (lf 3178789) (lf 981902372551442460))) (node (node (node (lf 9597722763) (lf 1135026961187029022) (lf 9597722763) (lf 9597722763)) (node (lf 68723570810925) (lf 1022425980218163268) (lf 68723570810925) (lf 68723570810925)) (lf 1958059) (lf 3457393)) (node (node (lf 46732801187861) (lf 981883683269722164) (lf 46732801187861) (lf 46732801187861)) (node (lf 14698504331) (lf 693632411967373326) (lf 14698504331) (lf 14698504331)) (lf 2007219) (lf 8925954094)) (node (node (lf 2214846479) (lf 8855464093750886432854) (lf 2214846479) (lf 2214846479)) (node (lf 12544308434414017740820) (lf 120960238354464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980484317) (lf 1135043454465704056)) (node (node (lf 26941055082509) (lf 124809334931478) (lf 26941055082509) (lf 26941055082509)) (lf 827491) (lf 3260721) (lf 1026915279751708702))))))
set_option maxRecDepth 524288 in
private def p17882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x303e2968bb8981703a40a84bf9845609ba5dec41517530de45d1c6490cd11ab624d8bd68d4307ac13d85770d37193413540b781a602da34cc1d9179d1a4e28c83a90aa51a462ce8601044d1a2e1b483c68d130a7420a468583d609ba19bc47d066d1a0614682bc8cff0e942a94679804e2fe21e6c5710799022e01f808a8ce7101c60744578ae2115a338c02f177919b60228ba28c2b059c30a46658ada2ea2214c4010851198e25282148c2715b4309426b8ada09aa20ac3ff082904060148100834b00ac0d241a78056069a0d1c02b03450a8601682a0853f00b414f42a3805a0a8a04cc0270131026e013809a813b009c04e41178072045a08ac0390229046601c8118822700e4089410580520412057c037015d02c601b80b0838700ec0e141c5807607120e0c03b0381041e0148106820700a408142b1807a0ac215ac03d05690ace01e82b28857100421545d38d42174a321c6a10c85197e35086628b471ab42d1462f8d5a19b2316c6790c5d17ae33c85ea8b5719e42d545ff8cf217fa008c68b0021189e345862c8bd31a2c2f445c78d16171a2dec68b0b79182e313860a8bef189c2fb45d78c4e175a324c65f0c9118fe32f863e8bab197c2ea44718d0211c232bc6810cfd191634986908c0f1a4c30346378d261912319c6930cc9189631286328c6b1894339462b8c4a18d2310c6570ce1180632b86008bdb195c2f645e38cae178a2c8c69b0b21180e34d862a8bcb1a6c31042318d3208c22c7c6990b1d169634c85e489eb1a2427a45a38d0a13d2178c63705e108c6301823080a71694029459d8b46014a2cdc59d00a5164e2cd80528023164c00845918b220042134c56d04d109be2b6826e84db15b4136457b8ace15ea1e0c56b0781105e1ff841688330ffc20c44538812114a5f5c34f18152f1e2038bea974315c45d04b738ae22dca0efc1df178d042601881088393010c0e442bd808a0af215dc045057506de01981b6879715c41e543c98ae20f221e7c571079d0f1e2b883c6815700bc05540a7805e029a087c031021d042e018810a817300fc05c4435881210d25d9c0311765048e0208122816f00fc05b40b3807e02ca05ac03f016902a601780a8815b00bc056410d80620432088c031022110862038420886710242194431881210c20dac033036906f601981bc837300cc0dc41bb806606ea153c035054d0a9601a82a4855700d415542a9806a0aa2156c03505592ebe2b38bae8847101c2114425880e10922c0c56f0b01107e250841e97d3010c5f4458f8b1e0042045c0b30112022c2444c1580a604042dd859c86d70dac1b68024982712640d0820498230fac1ee887e981f103424181b9041d0ebe08f83ae981b05640b28ab69817131c1798338875f0ebc1cb45998ace1662604c1eb1809301e0178033042a1aac38c827f0dd930162608bd38ace2f4a601c131179d300628e84950aef159c2bb46098c1217ce34085f28af3159c2bc4ba983d62ea25e9c5770b072f4c2c14bff8c2a2af40af8b548c2b05640b28ab28b33166430a46678cce1a043044bf980a62fe404e4453898a10ca20fc4070a52114c20f44bb8d02199a214c4bb0851167e345859f00a52ff633286930d45170e34c85c28b771a6c2dd4bfb914a09d44544bf997e616725fbc135179d2f2e30785fc8b4f2f2c2d34bf58a4a1a1e349868709e916be34c85ae97e71a6c2d3476d8082010c12f46ab84f209d4374469f8c820df233bc7690eda01c20abc0d300e105560ab801902a9184e0f4827904d50f3630983cd09120dc41b781f303e2009230fc61f0c4e1952325c6930c951976313861e8b071aac30a85690b0613bc134464d86ba1a72309c4810a160f322e7c6990b9d17762ee84ff89fe014a307c68b0c1d168632b861288e319dc23845958b2a1a7a1a1c34309a516662cc869d0aed165e356864c876b165c32e43b180a61684133439d876201b41da4397873a140c1cb42f785f60bdc01245758ad215d45f8cbdd17df15a429c84bb0b052fb620484c90572151421a4beb83c2077c2104be9881210340e446758b3219d42384be788e21a7435686748ca7165c32941538042054a337c66f0d612f96205840d004918f6340863c97c7134434f86a10cf52f8625a8bdf8ad2160a5eecbd30d5519be349866e97b711c432886810ced2f662478bd78ace15d25eac64d17a71ab434e45f98d0217e25e8c5430ac92f3e13280530b43184427fc6790b41095e01981df032e06e2126c24d09fe095a5e6c5bb17971a6c2ed4b7386d20f22073c0c50325039607380e50a212dbe018852b02212da65b98b6903ba2dba5b9c1d903b62dca217c409085e12225e4c53104a12f1e0cb81b6978b077c106410981c604225e1c1d904c12f062708360977f011416d8070977b029405384b10419029601780a48bc31a6c2f04bb381c2043a5d2c5711765222e5d2888a97470da42b88ba3079e0bf415d435d8d5a18521acc35900d20d7222bc457079d2eae24f8baa974f0ffc2928499174d2eee1b380ff06f92ee6203841e976f15a40a1827703d209aa5dac57106d22ece17c83c6976315c45d14baf8a42127413f8576975b1abc30bc6a10c2d2eae04b8206975308ac1344ba7834210625d2c3eb13392e8e17c8ba186d20f3a5cfc6ad0d55115e1b783710049115622a806f08ad) (ReplayFast.packedGroup 6 0x57450349f1826a2da40ae8a4f13e229aa5b4c135140e283c4f8c02d1a4925ae20384af09f625ac4f88a430a1a0944241840d041a31240dc4a43827e0eea4fcc10b04a127c60378407095e13ec241850d081a27c412881b9041927c6205840712d6353417182d905ce0afc0fb890f143e27e45128a2d143a2da451389f1005a033c2668a429a9b0b7c154496b895e13ec2c082ab12d534ce12881b88557120c203840b05560842521c12b0d2125ae20484070b1211542068a1f1452289451685511a6625ac36189d71a96243c0e48c9c921f04ec070810a9217243c48549e39486278c12089d89487090c1228a3493b7290c12189da84c718441314d339446287c286840709f6286412782411a65352e03581af022135262c484549a8f29c41fd8a749a8b0c6405342d185a20b3454049d59a8a059c0ae89d49a8b278c0ac8a0c9963167c2cd85a9063b16ec65842ab863a0aaa6a0cd41137205944f14d4182ce35026a1c01500aa029a695cd2b021535060b489aa93cf27a44f383fb14ea35045494223899a088a4f3ca71151e279c6a0c1670fdd34fe69e8a2907ea289a69ec3f907ee2a2a4f4c9e907f6279a69dca2502b2283a69cc21713a534de54684cd14ad1fbe20384090fdd34d60b6896f8baa18724b5c407081225bc4b3843912d53486071810e8fdf1fbc6908441088e1f92487c439121d34ce20989049a6317642e181129a5f29942a88a909a5b0d7430249b594c2297c18289b49a5700640534d2988262892693c12902293496065869093f300f401c89f89a47140428583989a43101c20487ed08761f9a68fca2b1a3b2a341fd8a909a2314042868d109a37101c2068d1983c606e25dec497053a2ef2361ca2506ee28a235fc40708160aa2339c05d00ce03543394223842e088a35ec6bf0d8601c235dc6bb0d7a01c268bc31305ba0a9a3b6c5010a1a1db2684c0311a111fce51f89ed048a299a3f7c40708121fa43f984390fdd345620384090f7e1ef421c87ba9a17342c3dc4d1385ba035418a8360997f035465f4d118242097a687c0d506b53436280850d0812103403581c904bd342e50f8a19048a275a684c0e301022f92683c52d0b01341625a853317bd06ce29881b299ff095c67f8d0389562ee2680c28d05510e4e17c833887230e441c9851099ff065c0da44338372095c0f1843299fb10940f18bb899f712c41094cd58a2e335267cc29d19bd33de179834f186d33d617a83c699e72f5c678cc210aa5338667084ce8c5f18bc34e4cef857215141ca4ced888e154a675c291082933a635886450aa52e8617a8ba099cf0be419a4cd399a6105a672c5a90131338e669855299c3191433e46518976194266fc415060e337631f8668847f08fc2d14cdb83c606f266cc4510ac9335e0f4826899a33344359465f8cbe19ea649cc930d611556223841719a6155266ac4470829334e32f868e8d0717dc3414cd18cae1342667c5030ac9333629082750aed06ce25581b28cdf147c5eb411d803e006408e866e999702fc0bb819281db09140d140eb81da03ac2884cc980fe034405945b78c5616da663c10104c233162d085c099870b941b084dd09ae1222660c1650205180606d815902050cee31585cc866f0cdc19d42238b3a18041114cbf86320d8265ec113001e07025f1c48f17c532ee23b8487041932e62578cb78a5e160265ac1d5005600e409584fe996703bc28845e3846614420cdc19b037116b62ae838d076d013e027804d00a2068c2f185c10b5a32c60808009013131ce027804d0016003c6394caf81c6042a639c09918e6040a656c41d055132ae18982a49953020405345df8b4a177a653c5e30b813296032835a994708ec0124ca189c20d7a64fc80b07ce207264ec50d0a02097a64dcbdf19332eb41344c9785f20f3a5f1cbe317ad325620e82ac992719142aa4c9188c22f7a647cbfd08292db606080bf16d9323606680c31601322e64489150a4e25ca644c5190a3623da337c36b073110a629c8bef0cde10a2340c2d50d01321e4f68247147d321609f811099070e8c07f8c8186ca0df263fc4c9038e10d263ec4c9091131ee06880ac98f314542bc4c778a2615e260ec51f183931d624b8c5e98e716ac2df430d85d60c32638c0ff06fd31be032810a98db13242a282b9086131ae07f87f698d306842928416979308cc5e44c6784ea199260dc2331835319628f857898c7119c1364c618466093a62fc29d0831317617b8488983f14c460f464386fa190c3574c5b84f61fda62cc5450a2130de2648c3698af14c45dc4c5580fe0092629c49d17ad30a62908c28836706cc2104c518502313e2908578989b168c34e45dd8bba064a625c06f189301ac1dd49338a2a1ab2488c487042123a6474891104e624ca474c28104f623a2623c2611796089a622c06506c1310e2dd859a988312ac2124c3f845609b261ec36506f130ee31b86450d0e0df411f85569873125428e8bd6986f0ae419a428f851e0a9261ac43718670e842a94c3197ba15da617c6490d4d30b614e8379060e18f432346a182861a82615c4350862078422f4c29850215da613c51f0d59309614f862500a5303e2538c0e9847021c0594c218b2a1a3a05cc08701711a2624b8688983f06cc1274c1d893a15da2d8c5910b61306e29582509833045c60bc5c30b25)) (q (ReplayFast.packedGroup 6 0x13ae20084ea81cb03940874daf85f20f2a5d1cba3083136b62958c609b570da42884d958b2e366a33fc5190cfd35ee28c8d9497b711bc1364b51853a335259ec305167919fe29b867e8cbf197c26746559af6366a2fac16f0baa17d229ec149110113c60af837e89d714f4343446d86ce12e40f5856d0922366c5a884eb09e211b2327c3a506f911b62b6864f0caa1a1c32e846d04dd2d461758bda961b2c340c28b508427121c1094da9806600bc1054da7803a00840a84bdb97b6366a6d2cb3715b605945bc4b4d893e11c2584cb4d030a2c226d1cb05030a2d22585c16b16f12c0e5858185169d2bd60be817f15e92bce5798b47030a2c0a579c17d02fe2bca6d0cb11030a2ba26cfca99030a2aba1a1c4b706852bc60bf8af09b3b195c26946518a460a743288d9b86ce36622aac48d0aa92aae0b381691555366617583c09b2f020c0534aa382ce05a455146518ca2106267ec4b909a10b8667e82e10549054e00e81529b2b14dc1d285569b2704fc0864d9181aa35526c7c4391341363609e812298d711044ca442198d6244a170ccfd00de0b842104bc7978e0722210c1b5084133f62128cfd03690b7e25184c705e62fac19a82df05aa0c826c5c0810155362626284e29b0f10dc2684d8581c2048a6c1c4950a3a105a6c0c2f5079535fe17f80249aeb0dbc17e83c69927324c6824cd1896a1234682844719a1356613f81e7043a2ebc60985f70d5130c66188bde9a9b33343268c6699af08ac1388cd6953b04a454e404d825e0132663c131198d30f628f8c3c823b017c08e4a1387a23562504c1311411030e0618a12941b04b450640ed83aa03b22d6c2e70b590b6e16d8d74883b078c20e467388ea19ca66ac48d19a9340609e8d0c991b056c6a64c7f8a8e31fa5b6c0c316d90cce0678c8c85bf01fc19942d585aa340211bc2df0d7d077e01981de846b08dc11a4b3182ca2cc26bec65d0d5215e26bdc61f04d935e61198c1e99970a9466582a89aef03540564c57836a315c0db4d75885a0aea6b9c477067132561708c94883b10740dc4d71894a138a009c10b0222006400981af0149189e01686270b3e001c14f4c7398e6013a6b7c0d5063232a26b6c47308fe08326b5c3151a6135a6047808d0911330606a8cc0846b08d4012428d851a278a6b3c0d306b5359626382f3094612226b1c49b05d60c1a6b0c2e9060d357e1d4855709da0de26aec40b0812142c280839505ae0aea6adc401096619d26acc2f5095a0f1c27e85809a0f129c6834d5786e20f1a282c4f70a0a09426aac0810149173e2478ccc829f053c2e785b8996703c46594ccb89521082193c3271995351601682c909fd284e03e8a1299830c5405345bb81aa351226ec4dd08bd085612282668417082c23c8214852f0b9c1dd404d80ea05940268bf30b76026c14b8cc0822f0e0c08b4d53803202926a8c2e10551352e16d82bc9a9306d468181b8979b04045e681929a6713dc1284d31851a0b541524d2b862a0d6a693c0770135332e16182b0995b16842e54cab80ea02f405840eb81d6048a12ec25904ba1442068c07f01a2029a338c0810ce1312607189f48027004c00b807097830394085431d97e60c72083ccc5020d2dbe032806907752a7601c81750bb929c60868b6f01c91a061728bc08c0305f4693438d871a1a0429f839c810b04bc3004083810602142444a1785c232b2509c329016102a6033806f01520074152405b8052016a199c0d101490cbe1978333091128461718360941b0e1c08a4a0981b609140804a018b4209824fac13f021527be251832293cf00b416584fe93c70b7465546158c2a2a740ae8aa480b301640b4815d135926f64de83fb137d277e1fb8a9292d7021c5f2490594260fec508490394fa057450b490193c628c452e824713bd01562c3805485a3133451342ab824e03640894287880e102448089050882240a081c2d1150e0b24547405b89fe16fc081405583ee15cc4b58b6900b6015415589e71a9204d44f78c4914b2285c06589f5140227e414385e50bb6332c66489d293f308f41218bb313d927d609a80dd02ea27c6698819293df312453e49e7895e102c20384fb0b020aa40fb89d51412243c4f7815d14fa29ac4fa89e7059a00e465f84cb13e127be50b8a0f13de281c166803913e2132c2668cbf1421279e53e8a4f13ea29c416884cd007227c2311cd4b03710aae257848304210166506815b1371015624184af042212bc02a806b00ce016427d858100b62da44b5847b1952342418c83bb09c6279a02ac4af09f6160402d82ab00aa015c3118ca906320eec69f462380ae005c25784fb09061434203840d042627e40dc42ab895e188a02dc4af00b601bc155862389061434203840d09f608441068d091a650aae15f806d00d22da44b584af09f6160424181f70c462754504813504220aac6a8815d142e281c50781dd019600b46958319121e28446a989ee9aa304d415f806900c6016c53e8a4f14d60774065802d1aa2029c5f2831901c229c44fa8d53899a00e43484d5180da353e00c810a84c713fc2a88262941329740ae8a089a9b03143f7c0770131188e241806f16d225ac2578407081a07dc2b9820d037208f46a481350b121fbc53e8a59050e188c3078bc29a93299c624c5890fdd2da620384091a9127c64f881d9149e) (ReplayFast.packedGroup 6 0x221e5eb84c710761a9431e84bb0a5617e446284ef12e606fc24a8949053a31d4344819d086e35c4331833f01220c3a41dc52b09de25cc0df8813892a19ba3f4c1591742261c3ecc3a3190117e6295889b0bf20f7c4c845f98bf2050429584ef12e6307449b45f98a5617e44a482f509fa0f3a2fcc52b12e606fc14e830109de125429785130432309c4c886a50d4618f431b8e0f097a256c6ea898685bf0ae46fe8c3718fe048417b421998721a8c31b86a50c7a0d9c14e8218816702cc16f44ef8a5614bc27789a6897b0d9425e45e586ce0a741bf44ef8a5614bc1f58898897b0e8c1bc448b89920be4298852b09fa13dc15c8c3719de0b8c61544618a5e13f4142c3d71749086e0978bcc8433358c1fa8378837f06fc2958531133214ac0df853111ba14ac0df8531125a259c44385790fd106fe0df8531123a086c0df853111aa221c28989690432302210dc1bf0a62221c2308969123a14cc5ef86af0b2a086463b8886843309ec3ec41bf89de06fc29883eb102506fe27783eb110e13bc260853317be1abc2ca866f091e122c2338c650a26314c35a83b50d6218dc35985f907521a342ab869303ba10dc25e8531047a13dc10d8ddd0fce3624229833f037e0ff410c81350196311a10dc5131256077421b8531047a13dc4428d8908a60cfc0df83fd0432086c09a80cb044e00dc2fd86910bca0b34142816707011f9628984fd18691ec617a83ce89df221c2988513111224bc46f81eb119509be1d486a30d3a18dc322835d04de13cc277822f06fa1a4c6f285568b07366c5ea8c268af313040f5827b0b06377225ec7b1110e14c43f287b10a62144c44384bd125e07ac46d44bd897a14d45ef88870a62144c35785950af20fac679827b107533ce1f5879e97af14ac297858c925700a401683808fcb2654495853309822f7c35785951bba1f9246dc88911971a6c3f547b18a62236c46f88870a622fbc3578595119637743d8462f8a6a123c2208cf28857123c215862f17ad221e298852f110e266a6f6cbb507ae37b416f48878a5e14c41f588869c3b18441304931907a0fac4984e1b810e302a16cc33505b20af265ec08702a117a62ca8c388b8f171c2f48cbc9c3301d405741058266036c0824db59b6a133a70bcd8317fa30e270ac6570c3537662868dd89bbb147c6ee4b0b82ca2c2a08ec057023931662b88c5898eb148c63a4c178946305a344c5230d1131a624c8c689877146c61d4e1384e609dc452435b85c60d6a65bc271118d12b61e884ad196d384601e8039071517ae31b86450bd530866108c389b9f129c6e74e0f853a3582706c3e90fad382e22784229c13138c6878210984310ec6104d6186823582703c3e912a93386259844119c112de25b8347099d381625984ce984330843494e03894e14b41d485190c6e19146e54e01852210dc6074ce199c21a4a6e5cdcb0d250d0e24883429bfb15146fe4ceb869212442694c9189c60c7c21b8cea8d1b1a3c3468595173e324262ec4c718b937fe0a1887a99db145c6764c438a2e125c20b4105988604126ccc1491b3137f615c839e9bf7202c63688148bd714642f5469b84f637740a1869a9bf303d41264c59881231625eecbdd187137de2cc826899ab146414e8cd486e7123c2b3851917ae313435286a3097619141b94df583e210721b6c51906d931361ff8c4d187131661b48c58803f007c0a84b7386d20f3c5b982f507ad338e060869086e71464223837299ab111c6718cd48d170bd41e8868a969b0ba45a642df869e0b7a6e6c1df04bd37162a38dc48bd70d946e645538c8a18dc28c83810bd6154a333c1a118d2199c1254d2d845607a40d0826d1a5a092a4b7c96f02e137c629b8df0978f2f1c12f4c9b898207ac64d4df39ad205426f8c51906ca0e942d1869e9bdf05dc2ee4dd784da19d61ae86608987130c1748674983b09e46eb8c1c9bdb2ed405983d69bd711fc10842f180220bc26f4c4a11771379e351863706f932466488bd69aff35d46bf83c6986b31b461a8cee9bcb07746634de3894a0842602c27903d212746024de18456377e0f5826c9bbb09ec2bc4ddb841612ac0dc429784ea0a5a238c48d08e1376627d840703be093a651c239194518ce24b86329baf19343094dd587ae2ed212ac0330062095262fc141176118ce14e85190c6618dc62f8689033a154412680f50701361609d8d8489e30a742784dd3893635326e8c4c7069e138a6bec4c117bd0a5e6be8664823f047c14b40b3869e02ca60bc34f05e60c825a8cc17022911b60b58ab08297052c236464f875214645a884470c9e12ec27686950aa5373e01a80330849193e28c829d17522d421b6c3650c9d03ce090836d01e537361d2867f1b9717ac1bc4687887625122a6c6370a3e159c1ff8689053a1a1c2a683788c17182c35440b385e6131c251833517d60b5419080a1014602ca041c083015513c634e85971b360d9c35186370d4a18f4278830c9b9312042884dc782920f026e2c4c90861370e28f856709d70d942754dc18296050c3f14dbf8a8614ac2b24ccf89fa333a6dec15f158536ee07f87288bd710dc1488bb886e7154c1b98cd4886b010c0228434838307042f585c89b731a8c2bc4db789360bac1854197832e097a215c4b3088214d42154db588d20c2a6d9c029005a0dfa6d8c4a90845))) (q (q (ReplayFast.packedGroup 6 0x37c0c341738a6a30820b7c52f04de05cc28981bf0106037c4a5868909761a541d4869309da2ef206fc26f0a5e05bc0fd834f01bd0a160a1826c83f709bc297816f113a0a1414881fb090e128c1908cc907d22fac4ae4285810606fc2898285092a323c3374285850a09bc298852f113a0f944c483e91bda2572142c26f0a5e0a144c9816f810605cc0df851302dd0a1629883db0166020c1378173037e14bc289816f12b907ee27d84f91aca020c1378173037e14bc28980df02df0ea424a866f0d4a1a8c25d86370c8a360c349819d09da37e41be40df87162572049c8cb0d11020e0b981bf088e09bc04182850126251c21d899d12e2125421b8c2708521a944c2863d18da383c4ac408381060f6c0df80930a2605cc137828501060a540c3823d01be10dc4a68c6d07b2258a06fc4950ace112c224843707fe0d9c14e8c270852160c35286a309e212ec31e863718ea15346b1830d0bca0de46d980df019201dc099816f02021d742df8c6d0b561d1404c832b03f62d3214ac44b0876112411e89450eee1dd44b6816f853a0d9c24a8c270b061a9435184f1097618f431b854d1ac60c342f2837901be03240998c148107024c0df8285092a05cc21d826f0a5e020c4a2898d12da0ea433788d50d4a260c31e8e0f1baa255a041c4f7086e024c0c38453037e0a1424a826f02e614c4297816f12ca24cc352863d052a25341a08d610826020c25284df03be0f5c5c7429581261182041c52f02e60a14049818704de24cc35383b50d3a14c427b84c5086e10c416a8453037e12542b383ff07ae1f7414a88b103be025c0418adf08262b2a041c4fb09f2020a14ac4c51ae20cfc16b8295074e258c636894d1c12079426188d6852b0ff40c4886882df0a14049818702e606fc24a866f0d46144c322829d0c6e18cc6af4093852a06fc0b9843b088e10dc13780931116263c1ed895918da0f644c2409389460a540df8173087610dc1378093131a0f6c6e8895681270a54142843704de05bc4b2809312fa31b44a983e9110105be21b826f07b605bc1ef885c852b0abc0df8173087609bc14a87f103122242157c173037e111c137843b052a26744b68285092a10dc1d4866f0d4e0ed41fe833f094622441f48957098e138a14ac4370a5614bc27b8295086213142c64295852a09bc0b981bf088e225c0b981bf088e09bc4b88285086e024c4c283e918da256214ac4370946362427b843708a60bd427c84a3085e0a14137833f069e0a544a683e910d10a560f281bf092a09bc0b983a90cde1a9c1da83fd052a13f417a83cf028206fc24a866f0d3a0d7413787a9107a211214ac1891c190a160b9826f0a5e06fc22389a5086e10ec4d0829513260a14157895c871709bc29782af87d22272142c52f09fa05bc142429584de14bc1ed895d18da0f644c4416f89460d3c6c4414787d2254a049c09302e609bc0df823d09ee1f241b28537074a30e435286a3097618dc325864506da19fc6bd8ced026203e421b89350fd2131430684310b860abc1f281130715024e0b981bf08d619fc22584491af608f42b383650a6e0e94289848b1872313413d86a50d461a9c117822d097618dc32585d506f20db46d98e11052a04c43f4860d0c22163c27f8147012606440b7448b8cfe112c29b8d7b0ace0d944098c4d0d4608bc31b8cc706d911ae0df85e90d1d061e137884f123214bc4a58513119e07ac34d87d2812b061c04a816e84df0fac13743f387c620da137c5f904de13bc0b98533037e144c1f9846b092a122c1d4866f0d1a1a8c3f285570c66211a245c1bf08d605cc29984bf113111ae2fc826f07ce14ac29784fd10b6047e6368dfd023e33ba1f9c5f904de0fcc29783e708d6216c67b848a88d70fcc29785f916e605040b984ef07ce09bc29981bf0a261254337868d0d3a1f945cf835d0f2e2f7c2358833107b09ec13545f989de05cc29981bf0a6214bc28983e310ea17e442583a907ce21443468ced016621c22fcc52f07c621d4137842709de05cc29981bf184e1a9434e84bb173e1a245ef8437097e13042fc426f89de05cc0df826f0a6620f421d8bef0d621914349483d87c621ba137c26f107a05cc43381be907b0f9c42b426f82e60fcc5d88141037e14bc43f817309de14cc0df823d0a26125461c85750d3a2e7c1ae8bdf107a11ac135827b04dd21fe4478867887614cc28984fd09ee221a214c3a511a90fce1ee83f307d620421f9c42902e614cc297886710fe0fc41f98d7d12f6254435886450fc9219e0b9853310ce06fa214c173037e10a42998866885305cc29981bf0a5e144c27e84f710fe262c1f88d7d087610a44bd48d5853a309c6178c3c8fd31fa413048cb97fa309a277c3eb101a05cc1f58533037e14bc2608bdf0d5e1654277489997ba2f7a433cbdd1af910a64338428910f10a45f78867855e1ac41ca8645186520ee10380c704091fa622581d51b05172e50085ca8bf337ec40744ef9872219a0b9c7e909de05cc2fc83eb0a56144c0df849504f6302440c47e982e614ac1f587a48bf305cc29583eb108105ce295817312b60fa444d417390761a9c2ea86a30c6e1a9425d8bd70a5617e446284a509de25cc0df84950a5e144c2638887069e0bcc49b8d71192210dc20a84170522067460b80910ff20f5413d824d01ea05c40b981410fd1) (ReplayFast.packedGroup 6 0x26fc4a181351a4a062c04b85dc869f101c048899900de01ac1dd896907520d3a0c5c40701f210244ca844508861dac3b384cb03160a9e1538d24869f101c44487eb031228a219ac6a10fd50a9e203892f04f229d42a88a5c81231024154843701f211ec203847509c60cfc04883a118721a9c1da83350876226c15383fc866b101c20483fd11220a9e0c48582812303e421b847508f6138c203840b01220b741538313062a34bc204899f0f021e1421f843d14ca27045488a570272031c5e7409181f210dc23a847b09c602441a7833512b60f846ae8986866b10ec204895707c235744c1409181f210dc23a847b09c60cfc20484d1090611d4204833510261a9425d863d053a31d41848a5f14a22a0c0ce809103fe154410788c489a31a1c4a4442b880e32743a28256882b231421d88c086972ebc66688a8866b25b421d8972855f162c07c42a981f2101c4cd8409134210ec2c589a6832334a450c418f9a8e288a07cc40708120abc07c818f0c36161c6c7899a831f101c206818f047a0644154805503761a343f942a981f224e407c8191031e29f413987fa832306440c7426584e228d20c8c23d1a361a3c5d98900831f063c0c882318a1a1a3c27d877683231024203845501f2161c48b418f81f2143427d818f122e09441278191035e03e424187890eda140428684750812103452c82110392238c12f860b01c201fc5f2419181f20abc4638a59043a238a0c7ca7d14ce1434203840d081613ec02a8587031e09441278dd9036e292403781cb00760aa45218a59145a2a1c54980cb026a279c70e418f80aa23b470987c2831b266c0d088c681f30cd41188563055e10ac19a84370462152c07c848f0812298c5148135031e1fc436a86d10f5212cc0c68191099e13441a58698832319ec2ca88130fb9063e514851d091e10240c48c3911221a9425984bb0cae2f8c20a81d9081228a40c781890322099437188910c2212cc6a284ce88570cd411880f9080e1fac44481890ac628a219ac23109f62f4419a8373921e1d14642433584620dcc157840708120cd464e874504ae2404483843912190cd6157823106e610ac27d8bd101f2123c23d8481080e1834350857b0d4e0ed4444818907fa0cfc1a383e512aa0cd41c789808c1b0abc1188373085613ec5e880f9081210e461c86a7076a224423d8481081206241fe833f068e0f944ab8633130510ae20384090fe210e43f5437389f614341b9860d121e0944215460d8e8a10ae3e185f914f90dce27d8bd1145a29f40b38903189227b2118c5730b1903e63ae866507421a6c15784070812103420584fb1aa21afc5e88a6700da01bc6458139022206e43f989ed147e1a5448689070f8624540ea80f90a6a10ac367826106e6065413d82310c191d7628684fb0eb91dde48782508ccb143427d86650ebb09444878745890611d4204840d193a37645e281c88d9f101c204854b08aa29f2350c40704f624ba332c4070cca241c157848f11be3534497466587421a6c2b984fb0cca16345e8868f176624042b983a10d36163427d8bd10d1e2ecc28e82af091e102448688f7096619bc35284bb0cae1054267837707f6275a347c67f19391996280850d080e067468d82571b062a1c533825f0cc21a3c5d9835d13da23dc48f88d70486199234dc2af09f610dc5e8861a8d2b299c51f88f7048229f2347c37713da1a365d98d0d02211a26115827504911a064ee837714a119fe0f08be88c9b01a403384588c37102430d84470872267a30dc407081231ac4cc46139a6e2a52168ca2d05a228722ffc211036d0abe49a82af080e265c3bc877d081226742ff8a5d1446293c53e81dd026a032c21d843d179d17fe2ff891304e209d44618055134917fe2038997081226742ff843b08d6161c30945ff847a28b45338a59026a07640658bc30c2217fc11382770fed0abe204840708aa265c24189350c3601544d28495086e11d4470889703d608340ce8d8309760abc3fb464b81d225aa319c38f0669186e21b8407132e1034461826f093236b44898525120208ac13880f50ccd184e62d89a48c1734e452445f984ea1f222f4cb6f05c60d7a2decdbb0da5108621089708b631fe448a80ff12e5166648a8907087624322c1c7f90fd610ec3f8458192e225cc22389688aaf031409781650325153617183ba82af0b8c0ab454188e635ca298c6cf04fa1c9a297c27f05061af2295c541077513e62638ce689e30a04628860b049513be1f183dd12f113a66c28c1a89cb0f944c244c58b6202c2261c54904721442245c93507d620fa243c48710fa0fac4c8448787ba0f7c44d4471895e1602235c9a307d6224a232c4c1065511866318c2888a70f9c1f58858889708ac07f896f04d911260418c60855f09ec30d86a5055e0a12218c5711b920f3a217c273029230fa214c3ff08e10e961ff849517ce30021c5c59904d909ae0f5826a861f03543404309861e119418443418812101c22d432b97a60cac2748c9886572f7c2728bd285ab123c2bb42af89d215da14ac1411bbd09be0f181b683f7149c07f824a837f020401241878ae236aa0b7c3a90746261a025c5bd0022012c08040df9872067435284bb1b05024e13c86130c9a3002041c08304de235c48f81bf0a5e25d43ee84950a261a84434408397ae020c0df816f0126)) (q (ReplayFast.packedGroup 6 0x1b3e38887310af21b2a361c033006a382a35fc4a3094a1bba350c6f9008e1bd2212c033006a12a42124633806600d4319469b800a1c6a34ac27d0d991a3e018802f006a2aa459e8b3a8aef2ebc2bb82790e311a3601c8c188c5f18bc191468787fe2fd2340c48f0af519ee0c08aee8ceb2d8c1238b708ccb2c9c6de8b5a8c9709f40a48d2c83f312742b382eb1b6e07e46ad46338a523102317c2f306bd183e5528b2302b62c5a306c72f008e1cd2305c53508821a4a12ac5231779061e1d4862e809715240418233030d01262478574808f14b46e74005810608cc12a4003808e001c002800300020124123816b00963392076c0ed194e28222fecc8501062f022ecc175025227c22e0c7c907d61e4a2dcc49719f1169e1eb87b107a90b0e15882cf0b4e0b0c4e280c11439169e22c82cf056200642dd8a2a88b30b3c51380cf14390b0e017840d08160b0a158c2b1018e0b3c50e42b1859e26ba144c289056107060e08112859f032c06685d90b72294c03f85bb14ad08de0ed81dd149502ee20384090175003e0078237059d10fe2cd8bf302b6349a18ec15900b7036c02d42cf863a003c167843f1a790b3e00782cf0b810d06203840908b20d0204ec5a7013911661a7845881c328540ae8a788083010407045c19a3a0c722dcc0cb018a26ca2d0c13514c50a1e20482870b42160c22389088b43102448582868a7b17b42da43b984f215da1bfc36506fd0c76007831d046e34fa0dfc04101d206fa18ec43f14550b3e16e86be858700fc62a42bd85c60eca111c31907ad088617183b883470b8c52140e181c22f9208bcd4f014902ee2708454809f0c646bb400f950a003c4f2804f1892045a027c50d09f614042858431009e003c4f28117027e0b8c05d83ba822f2a0c1fb8a24820300fc29e40bb8b0e0f52027ca8107f22892007c04f001e02ec4dd8a251a762a146b783f9150102ee027800f02ca2892027c22114bd003e0278a8114be04c400789f701b217f4080860b01b200e45408a5f026200a4204840b0b7216fc2e184ff057e0b0c53f81170579003e0278a8114be04c4014804101760b3c2df860b063a272c01b859b0bc2088c51b82451412040450780d7001e068c0df89bb03fe29420dfc40d081600bc0df4223809e2a0430580290176297c098831d139600dc2cd8bf3059e16fc020847b080e11d4206840b00662944111823d0202035c00480db004a283c04089bb013207dc13781df150e138c52284cd042e1eca111ca51006e297c0988029080e103412b8d1b0376291454381f704450c7616785bf0082297c09885a1146e00cc3258a0f01b60c7408045a1859e16fc528804f1502182c05d804114be04c40148245141204045078003001e192c2cd802f0bc226ec0ff81a2859f013c540860b0052013c54080bb14be04c427f803b148a000c52f84070b42095c51b82450d8102ee15f82cf058602ec54145a1847a331a027c04f141e036c52f81310bfa04042e085a1044209822fec31d14bd013e512804f01962942027ca5f0442013c18ec24314d508860ec8a50809f183c2d485fd044203d428684fb04a628dc52f813114a218340278d911375013e01481ff01320c74375800b009e166a306c48308ea18341074221880e103452886330376095c0fb8673148a088410b8c23139518ce07a850d09f60942307ca5f0c1e04c4130461b892e337a306cd6f150917e606d85f88c17033c52840bb817629fa2fcc12f0201176605f80cb138d160e21d843908d514f6018840d0816021c071802489a3370429e87a8832717640c944458886245c476827b0f85110e221828104e624e2221c5f90ff50aa61548939196e245a21fc4070816345a21ec9bb137e0ddc4d5442b8d86275a1d5c413147506460c88a2c81f31a0452a409181f21624048433598d219d466b42af943a07f451142a997f609fc13c88ec814f01a41aa80a6854f26bc50e81ff1431099610b8a1a846307840e441b9940a281c0ff89ac831b286450f82411445062e173834081bf01a40338340812707540ec8a2e8123120c27d80910a1a093c2038475041a037c0c58917120e23b4417809302861f0a0c5c407031624e40c682648317101c5d7827f0d3a28d41ae81a119ae24ba06fc8bb118e229444f88a9092a3532048c09101f2132c280850d080e103406f81b90376095c68d81cb03ee097c5338a5914fa28b415381350bfa183c4fc826081bf143427d8251055e00cc3b6809101f2132c23d848308ea08c453384e314b229f421581d9027603845f2833501be1e1c3c589a7087a07dc108818b055201fc15f8a9313a60eac671443d8122101c0ef88c70402270c471807f0c150cd6203833513350d46487868e869f140427d84e10ac90aa6171850d09f6094409f818a854f07640658226812303e42c58090831700cc2418475042206bc06a807081771024205838f0579024621b80f908f6101c23a809109c60d3c05d82e31112062c680867683170d4c70340bb886e11d407c847b09c6101c04885010a1602ec16b835112aa0f841ca898081770d3c203809113320aa405d855107ee287a05dc0f9086e11d423d840709c629540c580bb0ced062e2038409132a1114221876b0ece03e42658125054e28a205dca630812101c4ca844508861dac3b380f9099602ec06a83571452) (ReplayFast.packedGroup 6 0x1d04299830100821dcc016802700561d2c21f86470c9212ec31e869718ea0c243498763067e0d2421b852d094e2ee43b78d3109f1115e02085870ee510fe0168029075200d21bfc02b005a149420c419587ba1dd20b8c24b0c12081a020c0410e820fa436e40418082009c0168029087e1d7c3a5851f0d92065430c861d0c6e17541bf817118be1d5a0cac70d0d9224c402081950db910fe3a580410a3e0d9c6d986371b710106498827b0d910016002804082af00140ab42df800a0b7a214c00518b910960028ca2883f00146bf4235800a08d21b5c00506d50f3600283cc85ef001417b43f1800a115a1f6c005177d0096002802480e3001403843b98ae205521d2c20103fa2b221c0c21103e60542089c12b022506c60378315015206c415642198a4608621bdc0dd0bb10d2e292864a86871424031434185ca0d02174c49d07710a5e20684c28513148c2f241e784e2079a129c4970ca10456069811484a30b04144424f82b217e2001c203000508ee05e8e1881e708ec079423f8106093a109c08304a1083e29a8ce083cf1494696402f8a420a5a006c3050c4e16a404d8001001a00ba0f2c5271905057e01f8045066e057a0cac14304d5057e0af874707d21b920afc3e707d61b6a076c19501d904b60418252823f0f9c1ed88808233009c21f40cd859200b406681350b35045619880b480d301a4033845c80c704fc2fe40618a6e0e9c676405f995a046202ec49303ce0874102405b92d206842928499045607a4138805b18d2199c330866b06ba17dc136820702be1f7202dc05d12d212640fb89750eaa0d2c13881e90456068429284990d4a1a8c34e84bb0be6181c1ae8ba7040a20ec1038689049609b416681d902be04c402d405d8b0e16242c0403382b600ca023c12d022900d61c084e706f500ce01380c5153900be016830505923092002c005005d00c62f986a50af500be11f820f0062011c08f805f00ba018403187170f121dec3a184b90ace1484247835f068e00bc39e82e90d5a1a9432b84b709a6079410e87830df61cdc31981eb085219da017c047023e1e242478717097200bc019803517b21a9432b84d3043a1bec258821283cb047c38b8033006a10dc223876903ca108c39e84ab0686087437d436d8a422f6211fc11f0e2e1cdc0f580470f12083c13a822b00621dec24785210da63334351869d0c6e0d74136814102921d845d887530eb616f43ec420f823e1ca2018c58b023e1e0c08f8729005e00cc331811f0df6011c3c4827f023e017c01880630ea60eec1d485bd1669011e023811f0ed2161c3c185890ef6111c38b806100c6117c0028729041e36a437d420f806608740d08b86823f36a408f836d07da083c11f83a506da047c10e858708d50e961b68005023e0e942c38724874b047c1b683a507db161c37b43a586da047c1d280330342161c34a8b84874b011c2c38764823f018411f806306da011c2a5845f0a660014107811f006200cc1f683a5043a36a435086ed0dd2145c2238269192609041218b2a87db14cc11f820f0e621c8c13482730d950e961b680470a660014107811f19a21834390826904e61b1a1b6c11f07d61b7a195c247048a2b5211fc58b023e1624107823f000a0cac393423f823e162411f83a5023e0db21d2c0050e4d0db611e853086571dfc299873504d308ac64d423f823e162401780330cc61be2107c005023e1c5410785890e21083e38286fd005e00cc107820b0dcd083e08f8715008e1c2c0d08587023e1c54023870b091a132c29283ff0ad200c4019803500c2018c389845f0a66111c2aa841716562e343308375047d079601980351b61047e107836d023e123c19581e5000a36a435586ec83cb079400286fc8427084c19041e58dfe047c2e7869d06ba08ac13a820f06561b9c017803304d2079467d432b823e123c25a83a50dfe09e40f4832a874b083c1b6811f091e12d40198035180a087400287190aee3564352872f0cae12a46c3842286db144c28f851d084a1d22181c0ff06d9083e08f848f041e1c043958d4d0d35083e08f820f00ba018c26583610ae6017c0308303000a1bf41eb83a50d750c0e002811f041e147c02e806309960d842b983030e320f5c36283a581fe1a3a181c11f091e00bc019820b0d55083e08f848f0e0a1cb46a680050e39047e25f83ed0936047c01a820f000a0fc4181841f0e3a1d4438286f304fe14cc2608c308607047c382820f023e1bcc002811f0e92017c02e806100c614bc0f384c107da15a402f805d00c2018c60083a50d4a12ec35f809706062e9c35e46bf98021a942f983ed03ce126c08f820703421c72355c6ab1811083e00284a507da126c08f820f07e21afc6038c088d7f047c396420f87da1bf429084a5093600bc0198c070dfe083c11581e51bed0fb608f83ed000a12fc35f86cd092a1c7438287490d861d345f786af0c2e319c39646cd8e3a1c146a6872c897f047c3a7446583d611921f6c00507da047c25f8705180a1cb225fc5150a421c921f8c5210e390fb608f858b0e9d047e367858b07da047c29986cd0e250fb601780350d5e185c2ca8c2707e2305c1f643f1800a1c0438d8c670e550fb635785950a3e00bc019866318a60f9c378411f9afa2f7c5f784bf0e1e1c0c36c83ed07e21c243838369023d1b3639985790d99)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa635483f707f22e72354cb8107ea2dfa350c06d1949131e0718df2817f15c417c8daf098e0f1c0788df2816302fc058443b8f3e1e9421d87a08d370fac3fb435b81a60d6a343c4d909be1222319c00f005a0b0c4ff8039025603745a8404587d618ca01fc03f008a0cda2ebc4a31ba1007e00d801e88c308ac0b685d10bae0d7435484608c670f7443d42b7856e00922fec687160517e62fe85f902fa18ca34ac5db0aad197e10e88a88993197c1ef83eb0fc5047e08f84c910b90036064800c8d1f2bd46d145fd828217f210ac1310429139e1f584e688bb124c22e40af85ba02ba1a1c50306851a2e2488db4820b00a40824119818a04620c3c519030d1a261f387968d0f05f40bf8af8828f13240a3465f8f5217de1ee879c8af715ec28f8de683af120423d8338839b07340eb43b785ce15741db44178cbe105a16cc40b0812120423d82d8810b17dc04287e08bef02142fb462f8d0e18bc593815d163518be34381670c5d1a1e59b8b7902b22d8233dc1950c5919de0148c028cd3123424984be8ccb19940bc817d168519965ad8181169d18565588181155d171e04081551aae0542298c669161914262e385308327064c28445c782fa2bc21ecc5c70911099613289c48327032c0c9433389620842060c33307b10026060800881cf18540738b788bbb07642ee46098b0e0f5a086c6090cc902960868a7100320294191466b8f261e643d38c1d0f190cd63c987a50f1a1e4419a879e8ccf19ac3338aa102d22cba335cb6b157205ac58f466982fe05f457d400982560022333c16502ce2b3a30ac61515b6056c5b0461582ba199a300c6690c021852094c66b02510c7e23a8481063d0c8e23a8481064519d611982128c5f05845ad4627846a084a306ccbb0671075e313862f1706075c5cb4609981a2c6c0ad8aa88c0305ac55f446d8c1a1804304846d162919ae5558add02ca2ce2334c16702d22a9a333c169156d039e561816316b5027604e80e6876304d41d84663966605645ae465188ee2442239c4731bd518b6328862d164d19466d2816902ce2aa2316cb0b158504a65bd8b2902d62b12093c129024d183e246851719a633b2120c60f163a2c841208b22833735240cd862c835706ac0124127824e2c440958b208c97111c45f46278c5e189a153c191054e12fa31fc00f041626cc5278a59040628ba2aac555160d02c603e80b08c6705fc576433381960cca30ac61516490f661ec8332825304bc09443d9819e0f62317c1db03a607640e68b888c4f0734313462d881a14420e6c1cb19fe0732313c1d503ba2e1a30acb1f099a2ca2083c1d5048a041a2dbc0390b6d183e33a8243048a2d922dbc03715dd098e0ee8262824f04c40978127168d14262848b01017a2ae22aac185169504a609a812916250cce5b68333161d14c658081851689142606280bf15350d863178360820f04c4083826687b30304583433b83fe14220c9c0c1018e2a62058c0b10b5e064a131c2d304c500065f9800101310c7606a8360853f14a45dc408587c60f643f14007825e021418e85bf000e18b414f43298aaa14c20a3c3df028d030e1c180c284a311d4240832081870ca406185b704a10746560816316b1073619d81d103b607345ca41d186762e440e88b968677073c0ee81d9172508560ea821485670e1c506833b0565183630081690c290e6e2a2839a866b111c19a460982c2058c54f460197fe183a004c217001117f60bc85f98bf2060c33d45f995fa061459f400d859200322fbc3dd0fbd179624886570c7a0c1c70084ce8bb3149c63845d5810610242a385e28b9f101c25584888b8f06640da45bd805232c22c0c0d505ba34aa2bbc2e5194115ce06c860085ef146417b442585fa0bfc2124569829220fa2adc4d1108913e627c83dd07c622ca27cc8b907b222da021c04303c201c2142c189028634d414243a5874a13e22aac3dd07c623e2298c8ff07b223ea297c5230a4e241a289c523082d080e1018509882612fa27ccb8b03fe2b5a02dc8f71162016c48f44f189e20fac1f283df12f913c6278888107b221da278c3e307ba21aa273c3e907ca253a26ec4d310ba0f8443b44d387d60f9c1f1885089930f9c1ee83eb10a5130e14e86690c9200d21a5c0ff06950e4e2638392897f12fc3ff44c184e609a225fc3eb117512e64618349115512de0b58aba89370d9c175829d18ea126c33483f50c7e0c1a185ccdd0615126e14e8ba918e9117e31b855309da0df2227cd9d0d6510d60368c44875f12441a48e04872b08ac34342a5889e37a20e0c1ff191902be18a82a480170da40904009839a171c2d980af0012002c0e0433d85ae0cc46b342fb87be0f7416f889085ef0ea46e542df88be0f7404883df07b2055c43b42b99a62303a0e3c2e506c1055e2a384c9086a2fb415c8c6d038e0784090850906d60bec61b833d05ca034c04480710116330c1d784a909b904866368bed03c2071c15c8547099210d416f83951bfa048409e82f702ae0cf222fc3db07be0f7442e403189360a0c0188baa88bb087467e4457815602b400c8c6e887f156c03143ef8a4213c20cac08102a1010602083ef0ead01060ca875f00821dcc21f868b0e710fbe22b874107de1dd222bc1950ebe01043b9843f0e720f443ba8bb507c61d5a21fc1950ebe1dd422b877107ce) (ReplayFast.packedGroup 6 0x24040038341069e0c3c0e581c7041a0c0409687ab0f761ee436081b90536046421e4007871614341098d1b001a05841c5850d0426346c480848308ea11641068093000e28a44eb8a0301c20412003c4590146001c4f489050602036c10d8c7b02ee06fa082c71f0209003609b80a3001e116404982bb0382289c070800c8383028c0078291000e27a4482833b136a0c145048a530b7e16ac0e0412d8a1a04b40708d0a800f024c0b080a30a96003c4f489050676001c1bb8a631412331410a41919432064415784be867728ec1fd8a3885b3003c20389b9146a0cec53e42c387ee29d215dc9bd135d06fe4e289cf07f62742049c65d0126074c5184137826e1684514403d807a00dc4e64161801e0b241658a8a81c3003c148842a81470d440b082bb02c2028c1a88139189203820b0c0a30cc605846b78a791456059c4f540a386a206fc62480e106a20b640df8c4900b204fc08883ad0586003c148850d08ea103411f801300ce315c02a80a28577312402c41d7951a0fe451540e181c228aa0dfc3510a02142c204840b05b20eb43318161037e0e7c15d8cc903ad0b661a882d909a60242161c56306a107560f1823f02110376161800f0812102c5488a2b142a28f453289ff0596075465a80dd02ea17243198a0d0706352c544435187160d4433c430f86320c3a33cc2a90cf2198a190c679001e0a4424084750642182233ccd3f0273088c02a804e826f04e409b8a1e8cbb024c5254451937e05a453a416188a22754501816113ad016602c865d135e058c501466d81d2065202bc01700ae042a335cae902d62a62263c2770506210a1ddc90f0776348a242c04b07a5098623f848508f2131a112c1d9044a2f2c130405f80be2f0a331cd41135e288c0b589d68853006c00a801903e610a22f1c5e31609028e05183d68cbf0c64687460f850209ec40f4081873a020212bc2090b9e095a0e8c4090ae20be463e415d81c606520adc15b03a205a40ae8ab48393072412fc54904bd0e5e1058df5042101b65d98d21190a044403683968a8b2ccc56b816516e90d1e1a382b689eb197c4664231885a08c225bc111021e01946a9439989ea2a8c25b439786d20e5c1cc85450cd912de25b8b7089bf2b34596816516cd10ce2c483d4879b0b4c1668b7c86bf120421942b789be0f341af403f807e0adc19b42d781a60b5a306c1ff0349171e30786628a8735b4306427d8a8609f42e3415b96ee056c5af42d786620b5a313c62716ed055e20481568cc7198c5ba465d80b2288a25bc4b71641056e0ad8ad88c9b2af43568b6a836b078c0da4627966a059456c436b83e20daa307c60f02ba059c58c460f96ae058459245e395d6056457f411d8222043c642811c86bf137c47842d785ae0d7a1ecccdb03c612a41ec429584560a522e3c27b0c99150e13e854311d509f613e82730502229a2cac48d082d0ebe70a83ae89eb2b545988b7088c71a9c2908c2908c613d22afc4470c1d15666a583368a8709cc13b88a28a7f14cc260451591de35e445544e9845613a2287c6af0b2a31e2274c0ff1be1137e140827b11c9136613d88e68957197435b8d7c8947111c63443c98b4e0f2223ec53f0a52336223bc51519e231e2228c9d51445110e6be8bad04d510961e78425086110ce2b8847708fa0bd46cb418196aa06045a4441b960a060c5aa40cf804e076410080ce878f1a04632886284a3003c148825086ab00a40138aa486572a941958ac682a7054c31340cf819e0d541a48690871713ec2808564851f0b741474355819e076433c43358a860bfa127c4731ae1053e06d814f049d02c60bb80b081030204154ca9107ee28aa0d4c1a9089106b6290822b0715020604084f0813b031404e40a78f8e1f0413887ae81031aa404080a708660f2a040c6a9014e10cc04085871a0e284c1e385c7086a32bc27e850f06e2048c3168471042605440d680870bfa0cd20d6c69b0f45020635480a701020d54154858d01062f241198dbf1b5a150c6c28451083606b45e342a9828215c42c685430a520aa21aac081014e05042b8858d0a8613a41aa855f055332cc35582a91a4219ec1f5866a86ab16341aa843385ea0be41ac43cd84e6246a1abc44311da09ec48b4355999e0f1a040c0810d51098e2af85590a2106ae47487bf0fea09d43e24081814e098c2c6852906aa0bd42558d75078e0dc41c08d13010206ac62043558a5212ac2b883570702150c659426384c612c417a835506e2171c1c0435599ea098e0538571086a0d54657835704160f3423984fd0a1e140c66780eb0426071c12b826308650f365d2835886af03546544355814e163213cc27910890bfe04185e284c7150c11c825e833304e413140bf8a3e147429088f4814f1aa40538d81014e0d541ab84a305ea15c46ba83c709b2138434384fd06e235a401281f10332355466589ee814f16242b880bf0d761a846ba83cb0d560f2417f84fd0a06029c5e083cd0c5e137a1e6c4a50ca211cc1e646bb817e36ba26fc6270d760aa205fc0bf0d4232bc2c485711aea1aac26f84d91ad2029c31686270d76110c3e146bb87c60f9c3ea40a7814e343a05fc4df017d193614188a084ff09e413f87b6872b15b41ca41c78c9a071a356c1ff16c913a627482331b5a150c6e6416f82de258c1d383a312e51aae5cd83f716f1)) (q (ReplayFast.packedGroup 6 0x30b209dc82b07d62452087c5f9121e043a09cc3eb0f8504de50b8023083904162dd804f197e197c2528104823f051c08f412f89a224a2049c27d012504b66838471097d049649f83eb109504663da83eb0f1d045e29e823a814f09ec0a48b608127024c053410f821e2ba40c18b14821f05fc0bc8ae6810b13443e480851251041e0a28568813f369c04f400180021212082c0010851040e0008260820300041ec40f980020cd2076c00104c503ae000868681cb000417f40e1800203aa06fc001087d037600083428097000402540638002018a06dc00101c9033e0008d64817f000419740bb800232ca05ac0010721022e000808a814b000424440a38002144204fc01d00460bf41f8409185060242049c27f0f5a09d43d5409184f61ff2042c1450ab500664878111021e3484032801906e2325c05a85f880ff2c240bf817d15ed01be0bf85e280ab151402a812880b3199c09484cd0c02151202ac4cd0ccd00f60c0817902fa2d0201dc66b1609004e17c8c97067215041b7847f002500ce000825c802707442ac400f84ea06b2006c159029d001e07a846c800b148c24d4003858a0aca000c76d000228ac1678003000a0e745b78c4b0706001c03882e30002075a003c00f0002001c54a82cd005a049409f813d13d629944ff80d903ba1a32003c0050315000e15480018eda000c2c4800300aa00cc0278013000e0004002800f052211d4206803b18ae01bc035800d195e0eec02c80848077003c1488407054e18fc161809313bd00ce69f801386e60002003c07f0007000400980050006103423a800f0522001c241821118ae01bc5218407037608f40ef858d09960f5404881370562120428583cf02020fac0198a1d143e09941124033800a101c20483f713be114421d4013800600ec003848308ea0844203863f05b200cc25f8001000a11ec2c684e30346003c4ef83f70755000e0038002801b0004240850b0019001e000850b1a12169a001c0050176001a000c00f005a120c2038475013e028c10886630562004c01d863f05b200cc25f8003059a08dc01e8413099626c44ec8227025e17ec0008d24800700cc0078a3f13da270c64381d3000604bc2de829b18e5028e27d85010a16027c203800f0522141c28682130146066c0028139189634fa051c09f0a1a084c01d8901090611d4106800508f6013c271828707f22a3a04fc005017610242038455013e09442c483d6813f001405d84070812027c0f1845b05ce34fa04fc09f000a102420384550a02142c241850d09f619c42188432813f001406f4093806600f203fc00516d100f60028407081212fc2c1864b117900ee2418475041a003c14884070321004e2868407081a084c0dd400d995e0f3a003c25107ad0016002800f052214340068007063e0c8c17180d50076084c11f813f002500ee203840d007600f431181ba807b001c0078291001a0c8c01d8005027e0c7c06a84750a02120c283820d014900ee0038a2b000e0014007829109f6158c0e682cf0b1601fc01d4007801a0014241850d08ea001c18c8211007a084c6ec82e3027e0ecc68889f4807b0014642858b081a120c23a800d000e0c64108840703762404007829109f600142b181cd056200ee051800f080e00f43dd829b0f71001e2c38005000e14341098c4901b5001e006825108b20014051800f052211ec2408507080e11d4204840d09f6158c2718103039a024c0dd825700aa321401e80070fea1fb43f380bf092a15d40484007801e0a440028563020611642a5802d05a2001c4ed803b17ed024e007829109f600142b181cd020611d423d84e308b20034241820d0126240401e4093896e094201ec0a30a96003c0168d150d82299c1d88a2c801b1824002850d001a00f4642823f0b160b8c241840708ea1034508831d00ce17fa01ec0050ac61434109858b007901fe53c8a65048627aa01ec2e3080e284418e80670ce606f401e8a78801b11d423d80050ac6138c30480a3001900f60078407152a28f410189c0806707f410089b0801b184c00784070fb61f9c14e87ce800f298452584cd14cd00161c58005000e00341a083211a3d0036286806b03a9001e002838b001e0a44241850d08ea084c68d80071a3e0d041a782e500ce19c41b04007871614341098d1b120210dc051848308ea34fc19f834f061e08340078291080e10243dd87bd0f721efc3d5852301f210f433484b303fe105a002c0a307160014003834103c2078c1a7800d001e0a4423a806705ca0d8403581170716001c1a081e3000a028c2a5800f1522299451e89eb06ee041a006c1f714ca285406e8a3d148e243c07689ea800f347c002c007000a14341c5834103c608fc0f08bb3193900160b084830a1a001c09b838b0146101c23a840d031e001410882bb04de08fc049800d144e287c0c68a19055e287437580ce801b0584482803317660032002c50d000e0e2c203840d000a09bc11f84b6800b1164003838b0146120c23a820d1a36078c11e8005007a287c0ec8a1c807b2414487837b0019001622c8161026e0e2c051854b001e00b40028a1f04ce184427f867f0076286a002c161001e00b44828a9d001a001409d807f013e0fb40df803d1bdd036e28585a6801b27ec1fd89fc800f04dc1c580a3001e0a44241850d080e11d420482131a36) (ReplayFast.packedGroup 6 0x10e09f89a90b5a018a011c05105920b045378a6d1442002608e89f302fa00244e480d3066215da004c13f149a0b9c08e89f30046010c52d80091481008e202840101aa26dc0118a41042e045c0e14023885a008c1a9856300d1014e016811d13e618c431485ed0b5e288402982bf00a20b2c16482cd058229cc5378a7b14da293403989e101fa034c06a89c9136e05ec11d8cab042e0c94520802385b6008c11840738b8604744f98039080a100c06c81330b1e05ec0398115139103f62028401027e010c07e4133823a0aac4f94053823a27cc0168625144200e40828a5b019604cc02940cb8196293209bc16502b226dc5058d6f14ed047612d8a41023a29cc202840114b6073c0e285e70c06243c4f0813714d20b2c0a2413794b6096c52081cf080a10040e285e7023a29cc2f78635029a29ec48789e10cea17840ab81371465055e20283ff048a069a0a6c40107fe15440ee82d30899051620183ff06ee0a8a09ec31314ed047608e813594b604ce0ec8a4c823b0474510813d07f20af4537411d880a100412d8a41038a17bc315840307060e3c5368327056a29bc192832d016e2722082ca21026a296a07ec1c5148103ee02e868308b9032606483e9030103de10e8190819301dc3eb40b38fc201de1f58180800b01dc002840f077a02cc08f409b877a132204cc4f5126902561ef889680ef01dc03cc3df108901de08e800507be01dc0a4882f112e08ac139834b00b6201434e8c010102227203bc3df0f51016e2cb835d17b6026a002c05b000a247a02dc05b053a0d9c0028105077a1f242ec80851b2a190202dc919000b05140828005082601dc320805b127a1f4c1b385d880b701dc3208639028a00142098105033e1044015822b00b607dc29282eb023a0d9c18685d9051204cc1bc83070192091c16986d50b362fcc3f7809900f2195203bc095020a01dc1ae822b0a4a0ffc2b580f70b460efc46b87dd04e6378207bc59709da36643ee4095820a01dc2cb8d9b077a134203bc35d0b2e24f43e9842f08de026a002c07708de02542cb8005127a1f4c04dc3671b8d001603b81eb08ce001446b409580ee07b40f78467020a08ac0a285250cc21744302809b08320dfc63a829905261f743aa814904e621a4125824901f603dc0ee858f012a164a03bc40f00ee0d9c3ee8149037901de03b81050cc2026c63a87dd1b32187c217409b8c0a08ac49e87d304e607ea03bc10506ba10bc3e9810506ba10bc24b80050fb9016e0a281050a4a103c02d81610e7e1cec455891909320684115827103d2055c04d8c131076076c03b80fd049618141ae8cd6813709c411581a106ce14942f885f30c0e0e5435282490a9e2ebc4a48587129501de1a581e904e208ac0d0849906ce14942cf85a9029a01dc10385f10c0e0e54124854f0ced01de1a58077013505360f482710456068424c852503ce05c40a6809a82af0d9c16982cd037d01de138807705de055a0b0c40f00b605140828437032e05841ed88ad038e31b40d78414838f0ef427c41af886e31b446084390b0a230a0cbc1a1092e00120b0c8b10432231a0a2c11d03820d9c082852505d609541fa85b882670d9c14e828902660de2082c8f702c223bc1ed88f306ce103c29783bd028a09541948105086e08644898c6d122e16142cc416191de23dc1ed88f3081e14bc14e82eb07520e8c09d88fb07ea086430d8917086e31b448685850872244a0abc36703d208ac136861d0ca60f02082c34911dd02862c3848681030c0401fc03f1426047a01fc06101420414264808111020f9401f897c81030f7c040411d87be21a205ac15709e1028603083eb0103060408284f1007f15240828155010215f42b784af02ae00fc48780db032e08cc0d781c8807f15242be84af08da03cc0508cc9063202d40cb803e8103161c65c847109ee020408e862e820b161c1e88bb5010102d612c82f30ade11c401980b502c20cdc239834d020906b63ca81c7109d02ee05d819480c301842c381ad0fa214cc68286b10c8a06e430583a90d261f3467684371b8a0ae43e541ad80c2072c65c80010359072e2c383eb038f208442688310a7e2022030c1c11282233c03087d3109e23bc0dc80ff1232037e0f5827304560a12030c56f009608cc33a8449037224fc60f80f5033a250c24685230fb2191c32484bb0d2e144c03084371292037c6df41c187be213a0dfc52317460de20dec3df10d2213c12988888377241c32788ee832f07c411c81970419038611980831b0a34cc07041af835e1122072c54901c906e642483eb127906b61f18124831f063c4b241a3888e145c25a8533089206742af83f50b29063e1f58860811711fc23c80d3011500d607f803483031ea434487a909920f8c3cd800b17621e840a087a90a7204640c087910f2607ac2558bf883031ea42fb87a900960f8c3cd400f83d6003a00ac0150301058600a8160813f005404f415f802a1092040c0150101054e00a815280e3005420f4057802a0fc2012c0150049005e038801582be005c02b801502a1015e02b818f08da18bc18c8d428337018c1094191889e34120a2c4970289063e35c83eb0dad06360778150831712a414f41838a6633a46824181810608d40514177896207c40524161896202940f9836a829f05fc57541478a4e13aa0a2c36705d6))) (q (q (ReplayFast.packedGroup 6 0x140368491060201cc2c3856f1162193c1d48023025a0f4c33a80010baa115c1ce83c302b5000e002806d069201cc03080050692124403985870ade12bc03a802b10d220bc32783a9041e03fc13988891122000c026852d0a8e010444080db10ee2cd4599800b0bd100ae0398005095e01d41a48491060206240a183df00ee23dc47f83a9041e00ac1fe890d0a5a196c32c85eb0c2e232447d86850452316203bc00507be050c0c4834900e6161c139807707fa0fa41d4816f129a063c005896d11ae11041d7826a80ef09cc0a186590c2e174c6f0816d01fe235a03acc890692247c47688450c9e0ea407f8189125e0ff4296845f0cb501b60028073118624d44b883a900da35e433a8449132e03d40ce805080db1084489889701be2382030c8a9116222944028e13075203fc0c4814302da0ff42e98658807f244c44b81430895001600280730b0e00fc0308943094e14b42c489471a0e01b411e86750a2a1f4c24981e90892067407a823d03720ea42b682770002243c0018125073a2d4c2f58df1173204ac2f8822f040a0f94089821f0b9501b600280611286341c01f807311de1f4c139800311de06e407f804107a6213c092818900da2c8a030c005007e018403a858901020252030c07500c201cc04d8e1307be01366448869105e0d9c1d4822b01fe013434f4061877a01dc3ee88b1029209dc3ee815500c221a203bc58900e60ea41b385190cea03d41be86490d2e0f7c17d860b112d01d603a87e30fd60f4468340758b12284c4c78081117209dc097888102aa01860c48b54800b001401fc919142601e449440058b1201cc00287d3128e00fc477884f028601d4455806107d224ea01fc005128e01cc01f89410372112402583a9033a049429b855e807f0704002c03f000a12b404a898e800b0014509898e807f103c5098077000a00fc33a82330892243c0ef825f09e101de03984470fc6020445c827700ee11240ce80fb11b101de47f84d100eb08ac25181e904e2375a039c58700e61fe403b80738b0e121c03e80750b0e01cc09d804b07c621ca03ec0750b0e226a03ac58700e604ec05083eb07ca012c4c340738b0e121c2c3807300ea01f41f5893680fb161c0398075031208f413983eb1a4216c459140758282210444d827307c6114c43983690242223429c8443103101ce2c3807311360f8c4398bb108a501ce1f583e507d2261c5d8895a80bf04ac02f406989aa136c0524015813e0052031cda102fe05f4572405b81c605741c0405382720602028c4c318e901360a4805a808f02d408f40139762004a021c56708c501062b684e8807309cc230402d908a09d444e402b8376244a011c8c10972083c4614021898e200a00ec60f0301005e299850f1af9004604580be8013041c6ff89248007000c0168a20800704744f9800913c203640088a7300d2011c2e2802314d201442008017064a000c536801d1ad626da00bc403080a04744f9800913c2036401580390b22008c534805105ba16044db807514ee27241898d668023014400b80111392008c534813d06b5005e0108a6d023a27cc00489e1080610041928389056a18ac2e685731441004608e89f3005600244f080d9002226dc0108a6d017a0cb400b4021804629a4028828d14ed005e01c8016803b04744f9800913c20364015805100720c9419889c9017a005e03a818500a500460118a6900a202bc00e8051004633045344009804629a402882dd080a0ffc026813f026a00244db831501aa01cc05782ad002e28cc01080a91b2607dc0d981a50bbe03f2004ca4d0082008c534804d1352002453d82c714da0e340314009826a013409f802314d2014416e840507fe00442da8009002e03f40f185e7146617843064011826a008c534804d027e00ac02882dd023a27cc01c8405080617b407e80d3139201d400485b30022035c0854009809a04d40048050808304d4026802b004629a402882dd023a27cc01c8105008216bc2d28a4d018e1674310804314f603f4004c0d314422724016800919560cb45364043826a013409f805108020ffc0214041826a00ac08e89f3007204142c980c5144100ae0118a6900a200a44f0802b1466009c4db807314e60c54200804105ba04744f98d6b051e0ab464a8a6d073629ec1c38a5b08fa15443ac407381aa0b7409f81b1002d01460288a6e80d304741c289f280a7101420184c48047008c026ca7307ee2882011ca21004600b608e817d13e5008e52d8a7708060ffc0298073136e00b418082a1058229b41668a7b00a229bc18880c50046278409b811d13e6036408289a90aae086c04e85db047a09140fb804d146604044e484d705ad00b6062805114de04744f9802313c203640168069058229b419e89c9009a1a52039c02313c20144537813705c600b40828d6f0632197c5058325019601a41608a6d067a02c44e44069826e04744f98039020a1774526405187f22882011c02314b5010e226854b0a99008e0118a7b03ba28841ff840300a60b341508301027e00b408e89f3007226a42028c490216018c50580d7008629bc18280cd136e1644068807d1391010e171852b0765008e09f89a9004629bc031855d0a99008e0218a6d07fe100c029802305420c0409f811d13e626a418289b7195e288450580d100c605d44e480c3076d) (ReplayFast.packedGroup 6 0x2c024408b891e019a03fc07f00be00740c08bf118a101fe02f801d126200bc40a4079902a002c407401d80f2007402f407980f201fc09d404987ce012203fc05f100e019c2478465103d01e602f8017100d01d602f8567112221dc0a3886880e7017c4278dd3103900e602f81870a6a05cc444803905ed01a601c842280bf060403a8079016a017c13983e3011601fc03a809500f209a429c83e700d201ca05ac09500f2012c1f1808a812b025403c406980160122020c4cb0081005603480148167132c1e340b187260052057c24f002902b607580148113378c00a4087854a0052036cbeb0029019e2c5801480af138400a4045894a005201cc4a1002b0054431801507d625c200ac01500ae01141ef898f0096139200ac057008a122c00a89130fee10840c481430071015e1f580458916005428f804518ca0ba461c8275100222146bc8828808b225c24580150d3a0d7402b853b0a6621c423580451052319c40b40578d3a2e7c44b8d7d102d010e1b2853706061924021401580da0fac033400984820cac0b2814e8007201413c80788003332401e846d010e005400180010125000e664865108e6013c199817700ad0006043804f19920054043800102b6243c04480090312000c0b183f516ae02ae18b80108113332432881a90666015e04480570009021e66480e7002b021c0718150801b3324043862d001a02e40aa83c3002a013c60b831b0bae033c00f839703e900560a98505002902a640e83e3101d020627384dc80930204419880b10ba00bc41183dd10a6012c26940458096162c022804b07ba063c28f80490055008e01180b2814b00bc08c4091809e0f2a042c4cb0019018613d818080431f8c0028061125209ec0aa808516c10006624800080130244010400180020022010c0010041024e000809281430004222409f8002088a04ec001056d026e0008356813300041e4409780022dca04ac0011821022e00088748103000442d407f8002206a03ec001124d01e6000889c80ef00043fd40758002210a039c001111d01b6000889480cf00044d240618002264a02fc0011059014600088fc809f00041eb40038c2a05e4001402d800200b4417404d8c5e02ec316404180020d1c0d5403f95e6066403f4011802202da00dcd850ce90036000858c801303742d3400587aa000600083dd000a002403980010036003429983eb104a1304406400d87d620d2002c00107d600140048073000214cc2c4801b105220fc2608816800b001403980010752003428c803f0882060a01fc0090b0e00ac50981ac801b01cc1d480090002161c2b7830109220d241f1820f07d6006c015800d013e14b4253803f0a920da4051829702be03bc1708195070100fe1ce882710de20dc13980ff0a8e036c59a402b808e21e2006c491069214cc1d48cd507ce083c43688550016220a004c589003600040398587089219d40ce80f5005600241de84ad00960e7401f83a907c60494028804107d621b4000807307d614cc0068be0808319d44bf8d7908ae22d404b827715b100fe02584ad00e600042c481b9007e0f8c4b0403f896a068c248834907c6257c6bc88af01ee234a004c001007e00ac33a890f046600042c4801b00e615bc1d483dd008213bc2a4819b001221ec0aa818916b1010603980010b0e0ea41ee867501ea11240ce8083047a14cc2b781a307c601041ce8977094e35e42a988b30be2186424981e904ee2edc1028b9900be2d4a020c51901ca0d8c3218d04805719d407a8073000216240418533005601041d483dd124a068c49184a70aa61ac468240418056000401fc3dd031d00ae025800107c60fac41b400d894e0d2400084b500e6020c11e85330d661ac435786b50c7a179470185530c2e0ed423782ed09e60dd41fe800d04da05a4184401b830200161f5800180021f74039801b00a6146c0158005019204640c084910692083c3f887c902961f8c00583e50fc100ae00085890fed006e00085890fee0014180801b1a0e0f4c000804b0fc2008e1f281808037000400280730fd6193c3ee400382fa2ab2000c589000a000404b8003126a09dc00d8023000a0004001801b126a07a413b809700e6161c4b883a9007e2b64025839c803724d40f48277000a025c0fb830112e2115c33a803e80070014000809703ee0c04039858706920104001802b003610d46bb804d04422b8c1d38d071301013600081f7000a0c0404b8349008200ac00d8d7706b22ed40aa8bb5010a2ada00dcae1171e02b405580670036341c0db402b80e600141a48001012e010400181f70602161c2bf857d00560d6421a804f07a61534026816f15b209dc497891f124217ac31d867d06123804345404d8692127c5d8800b0282013448f820f1261013604b827703d22b645d583f70be900ae00283490002025c0fb830100562b5c56882770131010600283490002025c0fb8301008200ac5688005012e0c040398587086a15345698acf075209dc48f4041833a00141a48001012e0c042c381fd089207dc01583a5157a10d41fb81110a9a189a015cd8b1aee115c2e34023810a055455940038922145c2238595188611a41854001800a0c04001800119720f4c02580050006000403680730b0e05bc6bc8449033a008c327855f0a6e258a011c98107ca2222000c0030106)) (q (ReplayFast.packedGroup 5 0x2240588093000e19b470d8bb3001e000c12d84df03120fac1f4803b042e2342008c00702aa0ee40078003002e024c022805b01420044031816b02ce17f46cf8d6f01620f9c04e4011808a332400880ae802f0ee4001868f197a019c071800c802705541dc84fd0a060f0c02640078006001c01e8bb30026003c00e8cc900dd004e007846d1766001c01e8002800f003c003801307be000a009c01309b20142009c28104e601f2003c00f0006006404c809709fa140c1b88017021e17e46c6802105f236bc048806d000e021404f80130ac9008604b8080803b003c001803d08362ecc00bccc908d9003e02985c1014a01dc1f580028017012c0114003801621a4005884500be000c010818102aa0014053400380be002c007801d111235e4402849d0cde1a8c32286370d4a17cc34e851f108a07a400180171122020c37086e30ace0ef4025887706ca370c25e87d9007208bc11680f5113609340338181033a0f846ad8031040e0a2c03d82f0803b002c434805f0016005c448800f02e6226c03384391c2e06742244017808e017c00580171112147424a800f009621dc434866f0d4618dc3ec80f50ce9005e005800f103a151c119808300be35e44028003093a0b7c44085710096028c43b8869003a0d8c1d1851f0d4a1a8c2bd85f30c6e03d425e824d0522067402e8086801f002c00b8891008e002c4178869001e0604005806711360ea402f852118a20a0407f86a30c6e00d41be829109da13cc23b83ef086e104c0ce80691111003e005802b00be123c422800f0282025a015c00b108a017c016800b105e09d429082d50d4618dc43b802b0301003e005882f00be003c40e402d80ce002c417822b10ee0604005889b105e017c0218868802f017c005882f084e2114016822b189e1a8c03a801706d2002c417802d00be313c34e835d108a012400582f5079e0a5440e40178802002c440801700ce226c29a802f10d101260058072805f017c005882f0ace0ea41b38c3b0d4600b4632402b83ca21a200bc00b00be220400b889b105e0db435186370d4a195c31e869d096614840158437087222242948bd1074221a41b383790522062c681884f100a33ac1a481f88057002c417800b00be1484259848f11020db43528657099e1a8c31b818107ea2eec434401780be002c0c388688017017c017802b002e002c02581810af202a2017c0170016012c1f1885e8057005c005804b07e5007602f8c65016631e40338864802f005c1ee8838802f017c00e83dd1022005c232808b10f90076030805e80170f7403f8427005601fc213805f003a002c0178c9f07c601e2005c3e3106e) (q (ReplayFast.packedGroup 4 0x60008005001a0024487862e801b000426440098002000c00286648003000400483cf06d2006c00340018012000c2fc83cf06d215c40008022801315c400180970046002400085f88013001c004811b0ae2243c07980e08013243c17a80070096048c011806506be013c0864007800e05541dc800f00060044004819502ba19b466480ef01e21a3c284806301da024c014816703ee17f42db8af3024e0f146b781d9018215540068543013a01041a28690801b0824042801480130044003801f02aa0ee4007800d002e0064009862d00ae0f1400481b5003a02340c680ed0109002600780030416024c004400d8022001c1dc800f197a03bc07880e301da003200cc011000e007c0aa83b9001e000c00b862d078a00643478c0b011a00740da8009801206241f5864d11490076239820b0b9e346200cc00f0006024c23983e90672027200bc007003e000c5d981090d1e01ac0498ddb00b50046008800f00060fac04d40118022001c1dc800f002e32f466480e30c5a0154055804e802f0044003800f00061a3c5d9866d00b2199c0948193000e007c00780030d1e2ecc009815501d201c4336839906aa369c1dc808503122c8c01d8131006e152c01986990ac2278c1e64011800e05541dc800f00222ecc70d8c0b0cda023c0468667015a) (ReplayFast.packedGroup 2 0x16001c33a8005000e000c00080090772038c65e890f01f20f0c2fe4005800e08f400180850312000408183b91b4e007c0ae80e3197a243c01280050b6e064c047802713ea005401f853080170004003800b02a900260aa8000800b367c0be817f152d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17882 : (runProg 6 (evenMask 217) (s17882,get4 s17882 0) p17882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h91 h95 h96 h106 h112 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17882 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4917 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1090,Z6226,Z1090,Z1090⟩,(R u57 (R u53 Z2518 53) 57),Z3550⟩,⟨⟨(R u65 Z206 65),(R (R Z5035 u79 79) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1519,Z6606,Z1519,Z1519⟩,(R u117 Z2747 117),Z3830⟩,⟨⟨Z461,Z5403,Z461,Z461⟩,⟨Z1924,(R (R Z6934 u80 80) u88 88),Z1924,Z1924⟩,(R u121 Z2936 121),(R Z4206 u87 87)⟩,⟨⟨(R u47 Z718 47),(R Z5806 u127 127),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R Z2162 u46 46),(R (R Z7479 u46 46) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3209 u94 94),(R Z4725 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4940 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u32 32),(R (R Z6309 u80 80) u94 94),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2608,Z3599⟩,⟨⟨Z264,(R Z5074 u93 93),Z264,Z264⟩,⟨Z1735,(R Z6736 u88 88),Z1735,Z1735⟩,(R u117 Z2780 117),Z3875⟩,⟨⟨(R u91 Z535 91),(R (R Z5558 u93 93) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1973,(R (R Z7071 u80 80) u92 92),Z1973,Z1973⟩,(R u57 Z2953 57),Z4290⟩,⟨⟨Z882,(R Z5868 u127 127),Z882,Z882⟩,Z2242,Z3355,(R (R Z4746 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4976 u79 79) u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1299,(R Z6409 u94 94),Z1299,Z1299⟩,Z2671,Z3707⟩,⟨⟨(R u4 Z340 4),(R Z5186 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u4 Z1822 4),(R Z6788 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2821 53),(R Z3987 u78 78)⟩,⟨⟨Z599,(R Z5686 u127 127),Z599,Z599⟩,⟨(R u48 Z2032 48),(R Z7178 u94 94),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 Z3028 121),Z4533⟩,⟨⟨(R Z938 u27 27),(R Z6014 u46 46),(R Z938 u27 27),(R Z938 u27 27)⟩,(R Z2320 u46 46),Z3418,(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5013 u79 79) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6510 u92 92),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u53 Z2721 53),Z3775⟩,⟨⟨(R u65 Z415 65),(R (R Z5309 u87 87) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1860 68),(R Z6870 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u128 Z2902 128),(R (R Z4117 u79 79) u127 127)⟩,⟨⟨Z658,(R Z5757 u106 106),Z658,Z658⟩,⟨(R Z2082 u112 112),(R (R Z7358 u46 46) u94 94),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u128 Z3090 128),(R Z4646 u127 127)⟩,⟨⟨(R u68 Z1006 68),(R Z6129 u94 94),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u48 (R u47 Z2406 47) 48),Z3489,(R (R Z4875 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4925 u79 79) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R Z6250 u92 92),Z1108,Z1108⟩,(R u121 (R u117 Z2544 117) 121),Z3568⟩,⟨⟨(R u65 Z213 65),(R (R Z5046 u79 79) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u1 Z1663 1),(R Z6638 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2752 117),Z3840⟩,⟨⟨(R Z487 u78 78),Z5408,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1946 u46 46),(R Z6941 u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2940 121),(R Z4222 u87 87)⟩,⟨⟨(R u48 Z762 48),(R Z5816 u127 127),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u47 Z2207 47),(R Z7520 u92 92),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u128 (R u96 Z3305 96) 128),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4948 u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1235,(R Z6330 u80 80),Z1235,Z1235⟩,Z2634,Z3632⟩,⟨⟨Z277,(R (R Z5114 u93 93) u127 127),Z277,Z277⟩,⟨(R Z1762 u106 106),(R Z6744 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2785 117),Z3879⟩,⟨⟨(R u4 Z551 4),(R (R Z5565 u93 93) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1984,(R Z7080 u80 80),Z1984,Z1984⟩,(R u121 Z2974 121),(R Z4310 u127 127)⟩,⟨⟨Z895,(R Z5914 u94 94),Z895,Z895⟩,(R u48 Z2254 48),Z3375,(R (R (R Z4750 u78 78) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4992 u79 79) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1310,Z6442,Z1310,Z1310⟩,Z2680,Z3713⟩,⟨⟨(R u4 Z347 4),(R (R Z5207 u87 87) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u4 Z1831 4),Z6800,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2844 117),(R Z4029 u78 78)⟩,⟨⟨Z609,(R Z5706 u127 127),Z609,Z609⟩,⟨(R u48 Z2044 48),(R (R Z7192 u80 80) u94 94),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4566 u106 106)⟩,⟨⟨(R Z966 u87 87),(R Z6061 u94 94),(R Z966 u87 87),(R Z966 u87 87)⟩,(R Z2344 u111 111),Z3427,(R (R (R Z4825 u78 78) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5020 u79 79) u106 106) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1469 u31 31),(R Z6537 u94 94),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2728 53),Z3782⟩,⟨⟨(R u65 Z424 65),(R Z5336 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u53 Z1874 53),(R Z6886 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2918 57),Z4126⟩,⟨⟨Z666,(R (R Z5778 u106 106) u127 127),Z666,Z666⟩,⟨(R u121 Z2121 121),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4690 u127 127)⟩,⟨⟨(R u53 Z1032 53),Z6150,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u48 (R u47 Z2410 47) 48),Z3501,(R Z4891 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4929 u79 79) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6270,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,Z2573,Z3585⟩,⟨⟨Z228,(R (R Z5050 u79 79) u127 127),Z228,Z228⟩,⟨Z1712,(R Z6674 u46 46),Z1712,Z1712⟩,(R u53 Z2756 53),Z3860⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5413,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1952,(R Z7038 u80 80),Z1952,Z1952⟩,(R u121 Z2945 121),(R Z4238 u87 87)⟩,⟨⟨(R u48 Z773 48),(R Z5836 u127 127),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z2230,(R (R Z7567 u88 88) u92 92),Z2230,Z2230⟩,Z3319,(R (R Z4735 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4967 u79 79) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1256 u27 27),(R Z6358 u92 92),(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2660,Z3639⟩,⟨⟨Z303,(R (R Z5156 u106 106) u127 127),Z303,Z303⟩,⟨Z1787,(R Z6764 u80 80),Z1787,Z1787⟩,(R u117 Z2789 117),Z3883⟩,⟨⟨(R u4 Z560 4),(R (R Z5580 u93 93) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2010,(R (R Z7118 u92 92) u94 94),Z2010,Z2010⟩,(R u121 Z2981 121),(R Z4406 u93 93)⟩,⟨⟨Z903,Z5974,Z903,Z903⟩,(R (R Z2289 u106 106) u112 112),Z3384,(R (R Z4778 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5003 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6462 u88 88),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2694,Z3738⟩,⟨⟨(R u68 Z361 68),(R (R Z5267 u87 87) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1837 4),(R Z6823 u88 88),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2881 u64 64),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5730,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z2062,(R Z7200 u80 80),Z2062,Z2062⟩,Z3072,(R Z4578 u106 106)⟩,⟨⟨(R u4 Z980 4),Z6082,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2382,Z3451,(R Z4846 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5025 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1505,(R Z6546 u94 94),Z1505,Z1505⟩,(R u53 Z2736 53),Z3799⟩,⟨⟨(R u65 Z431 65),Z5371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1893,(R Z6905 u88 88),Z1893,Z1893⟩,(R u57 Z2927 57),Z4146⟩,⟨⟨(R Z677 u46 46),(R (R Z5785 u106 106) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u121 Z2128 121),(R (R (R Z7434 u80 80) u92 92) u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3148 117) 121),Z4697⟩,⟨⟨(R u117 Z1056 117),(R Z6174 u80 80),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u47 Z2420 47),Z3530,(R (R Z4897 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4934 u79 79) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1151 u31 31),(R Z6294 u80 80),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2585,Z3593⟩,⟨⟨Z249,(R Z5054 u79 79),Z249,Z249⟩,⟨Z1724,(R Z6716 u80 80),Z1724,Z1724⟩,(R u53 Z2760 53),Z3866⟩,⟨⟨(R Z518 u27 27),(R (R Z5531 u93 93) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1965,Z7062,Z1965,Z1965⟩,(R u57 Z2949 57),(R Z4258 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5861 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2238 u111 111),(R (R Z7692 u92 92) u94 94),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3341,(R (R (R Z4741 u78 78) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4971 u79 79) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6378,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2667,Z3671⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z5171 u127 127),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1808,(R (R Z6781 u80 80) u88 88),Z1808,Z1808⟩,(R u53 Z2810 53),(R (R Z3976 u78 78) u79 79)⟩,⟨⟨(R u4 Z566 4),(R (R Z5586 u93 93) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z2027 u111 111),(R Z7135 u94 94),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z3010 57),Z4493⟩,⟨⟨Z914,(R Z5990 u94 94),Z914,Z914⟩,(R Z2293 u112 112),Z3412,(R (R Z4789 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5009 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z6486 u88 88),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,Z2715,Z3759⟩,⟨⟨(R u1 Z389 1),(R (R Z5291 u87 87) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1853 68),(R Z6843 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2893 128),(R (R Z4054 u79 79) u87 87)⟩,⟨⟨Z653,(R Z5749 u127 127),Z653,Z653⟩,⟨(R Z2077 u112 112),(R Z7302 u80 80),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u128 Z3083 128),Z4609⟩,⟨⟨(R u4 Z987 4),Z6114,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u48 (R u47 Z2402 47) 48),Z3469,(R (R Z4862 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5031 u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1509,(R (R Z6554 u46 46) u94 94),Z1509,Z1509⟩,(R u117 Z2741 117),Z3823⟩,⟨⟨Z447,Z5382,Z447,Z447⟩,⟨(R u117 Z1911 117),(R Z6913 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2931 121),Z4182⟩,⟨⟨(R u47 Z709 47),Z5792,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R Z2157 u46 46),(R (R (R Z7449 u46 46) u80 80) u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R Z3181 u46 46) u64 64),(R Z4717 u127 127)⟩,⟨⟨Z1079,Z6206,Z1079,Z1079⟩,(R u48 (R u47 Z2463 47) 48),Z3540,(R (R Z4902 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4919 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,(R Z6234 u80 80),Z1093,Z1093⟩,(R u57 (R u53 Z2524 53) 57),Z3553⟩,⟨⟨(R u65 Z207 65),(R Z5042 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1520,Z6610,Z1520,Z1520⟩,(R u117 Z2748 117),Z3832⟩,⟨⟨Z462,Z5404,Z462,Z462⟩,⟨Z1931,(R (R Z6935 u80 80) u92 92),Z1931,Z1931⟩,(R u121 Z2937 121),(R Z4210 u87 87)⟩,⟨⟨(R u47 Z720 47),(R Z5810 u127 127),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z2189,(R (R Z7501 u88 88) u92 92),Z2189,Z2189⟩,(R (R Z3233 u31 31) u64 64),(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4941 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1205,(R (R Z6310 u80 80) u94 94),Z1205,Z1205⟩,Z2609,Z3601⟩,⟨⟨Z270,Z5086,Z270,Z270⟩,⟨Z1736,(R Z6737 u92 92),Z1736,Z1736⟩,(R u117 Z2782 117),Z3876⟩,⟨⟨(R Z541 u79 79),(R Z5560 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1975,(R (R Z7072 u80 80) u94 94),Z1975,Z1975⟩,(R u57 Z2954 57),Z4298⟩,⟨⟨Z885,(R Z5870 u127 127),Z885,Z885⟩,(R u48 Z2243 48),Z3357,(R (R Z4747 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4977 u79 79) u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1300,(R Z6410 u94 94),Z1300,Z1300⟩,Z2674,Z3708⟩,⟨⟨(R u4 Z341 4),(R Z5189 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u4 Z1825 4),(R (R Z6789 u46 46) u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2822 53),(R Z3988 u78 78)⟩,⟨⟨Z602,(R Z5697 u127 127),Z602,Z602⟩,⟨Z2033,(R Z7184 u46 46),Z2033,Z2033⟩,(R u121 (R u91 Z3029 91) 121),(R Z4550 u127 127)⟩,⟨⟨Z940,Z6022,Z940,Z940⟩,Z2328,Z3422,(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5017 u79 79) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1418 u27 27),(R Z6514 u92 92),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u53 Z2722 53),Z3776⟩,⟨⟨(R u65 Z418 65),(R (R Z5312 u87 87) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1862 68),(R Z6874 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2908 u88 88),(R (R Z4119 u79 79) u127 127)⟩,⟨⟨Z660,(R (R Z5760 u106 106) u127 127),Z660,Z660⟩,⟨Z2083,(R (R Z7400 u80 80) u92 92),Z2083,Z2083⟩,(R u128 Z3095 128),Z4673⟩,⟨⟨(R u68 Z1012 68),(R Z6130 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u48 (R u47 Z2407 47) 48),Z3495,(R (R Z4882 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4926 u79 79) u87 87),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z6253 u94 94),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3570⟩,⟨⟨(R u65 Z214 65),(R Z5047 u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u1 Z1666 1),Z6654,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2753,Z3854⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5409,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1948 u46 46),(R (R Z6942 u46 46) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2942 121),(R Z4230 u87 87)⟩,⟨⟨(R u48 Z765 48),Z5830,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z2213,(R Z7525 u94 94),Z2213,Z2213⟩,(R u128 (R u96 Z3308 96) 128),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4949 u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z6334 u46 46) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2635,Z3633⟩,⟨⟨(R Z279 u78 78),(R Z5137 u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1763 u106 106),Z6746,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2786 117),Z3880⟩,⟨⟨(R u4 Z554 4),(R Z5572 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u47 Z1985 47),Z7093,(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R u121 Z2976 121),(R Z4374 u93 93)⟩,⟨⟨Z897,Z5958,Z897,Z897⟩,(R u48 Z2261 48),Z3376,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4993 u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1313,(R (R Z6450 u88 88) u92 92),Z1313,Z1313⟩,Z2681,Z3719⟩,⟨⟨(R u4 Z351 4),(R (R Z5229 u87 87) u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u4 Z1833 4),(R Z6802 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2859,(R Z4034 u78 78)⟩,⟨⟨Z615,(R Z5707 u127 127),Z615,Z615⟩,⟨(R u48 Z2047 48),(R Z7196 u80 80),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3052,(R Z4569 u106 106)⟩,⟨⟨Z970,Z6070,Z970,Z970⟩,(R Z2345 u111 111),Z3428,(R Z4843 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5021 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1471 u31 31),(R Z6538 u94 94),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2729 53),Z3783⟩,⟨⟨(R u65 Z427 65),(R Z5338 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u53 Z1879 53),(R Z6891 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2920 57),Z4127⟩,⟨⟨Z669,(R Z5780 u106 106),Z669,Z669⟩,⟨(R u121 Z2123 121),(R (R (R Z7424 u80 80) u88 88) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4691 u127 127)⟩,⟨⟨(R u53 Z1038 53),(R Z6154 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u48 (R u47 Z2411 47) 48),Z3503,(R (R Z4893 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4931 u79 79) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),Z6274,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2576,Z3586⟩,⟨⟨Z230,(R Z5051 u79 79),Z230,Z230⟩,⟨Z1718,Z6682,Z1718,Z1718⟩,(R u53 Z2757 53),Z3861⟩,⟨⟨(R Z514 u27 27),(R Z5414 u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1961,(R Z7042 u92 92),Z1961,Z1961⟩,Z2946,(R Z4242 u87 87)⟩,⟨⟨(R Z779 u32 32),(R Z5837 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2235,(R Z7576 u88 88),Z2235,Z2235⟩,Z3321,(R (R (R Z4737 u78 78) u79 79) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4968 u79 79) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6361 u94 94),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2661,Z3641⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5157,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1790,(R Z6769 u94 94),Z1790,Z1790⟩,(R u53 Z2807 53),Z3884⟩,⟨⟨(R u4 Z561 4),(R Z5582 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2013,(R Z7131 u94 94),Z2013,Z2013⟩,(R u57 Z3000 57),(R Z4410 u93 93)⟩,⟨⟨Z908,(R Z5982 u88 88),Z908,Z908⟩,(R (R Z2290 u106 106) u112 112),Z3385,(R (R Z4780 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5004 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1338 u92 92),(R Z6470 u88 88),(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2703,Z3739⟩,⟨⟨(R u68 Z367 68),(R (R Z5268 u87 87) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1838 4),(R Z6824 u88 88),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z2883 u64 64),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5731 u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z2066,(R Z7252 u94 94),Z2066,Z2066⟩,(R Z3073 u64 64),(R (R Z4586 u106 106) u127 127)⟩,⟨⟨(R u4 Z982 4),Z6094,(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3452,(R (R Z4848 u78 78) u127 127)⟩⟩,⟨⟨⟨Z175,(R Z5026 u79 79),Z175,Z175⟩,⟨Z1506,(R Z6549 u94 94),Z1506,Z1506⟩,(R u117 Z2737 117),Z3800⟩,⟨⟨Z436,(R Z5372 u127 127),Z436,Z436⟩,⟨(R u117 Z1900 117),(R Z6906 u92 92),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2928 57),(R Z4150 u106 106)⟩,⟨⟨(R Z678 u46 46),(R (R Z5787 u106 106) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z2138,(R (R Z7442 u80 80) u92 92),Z2138,Z2138⟩,Z3158,Z4701⟩,⟨⟨(R u117 Z1059 117),(R Z6193 u94 94),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u47 Z2421 47),Z3531,(R Z4898 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4935 u79 79) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1155 u31 31),(R Z6298 u80 80),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2599,Z3594⟩,⟨⟨Z250,(R (R Z5055 u79 79) u127 127),Z250,Z250⟩,⟨Z1726,(R Z6719 u88 88),Z1726,Z1726⟩,(R u53 Z2761 53),Z3868⟩,⟨⟨(R u91 Z522 91),(R Z5540 u93 93),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1967,(R Z7064 u46 46),Z1967,Z1967⟩,(R u57 Z2950 57),Z4266⟩,⟨⟨(R u65 Z845 65),(R Z5862 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2239,(R (R Z7759 u46 46) u94 94),Z2239,Z2239⟩,Z3351,(R (R Z4742 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4973 u79 79) u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6382,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2668,Z3674⟩,⟨⟨Z334,(R Z5182 u127 127),Z334,Z334⟩,⟨Z1814,(R (R Z6782 u80 80) u92 92),Z1814,Z1814⟩,(R u53 Z2817 53),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u68 Z574 68),(R Z5662 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z2028 u111 111),(R Z7148 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z3011 57),(R Z4509 u127 127)⟩,⟨⟨Z915,Z5998,Z915,Z915⟩,(R (R Z2294 u106 106) u112 112),Z3413,(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5010 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R (R Z6493 u92 92) u94 94),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,Z2716,Z3760⟩,⟨⟨(R u1 Z392 1),(R Z5298 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1854 68),(R (R Z6844 u46 46) u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 Z2896 128),(R Z4080 u79 79)⟩,⟨⟨Z654,(R Z5751 u127 127),Z654,Z654⟩,⟨(R Z2078 u112 112),(R (R Z7303 u46 46) u80 80),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u128 Z3084 128),(R Z4618 u127 127)⟩,⟨⟨(R u4 Z989 4),Z6118,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u48 (R u47 Z2403 47) 48),Z3470,(R (R Z4864 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5032 u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1510,(R Z6561 u94 94),Z1510,Z1510⟩,(R u117 Z2742 117),Z3827⟩,⟨⟨Z452,(R Z5389 u127 127),Z452,Z452⟩,⟨(R u117 Z1913 117),Z6915,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2932 121),(R Z4186 u127 127)⟩,⟨⟨Z710,Z5794,Z710,Z710⟩,⟨(R Z2158 u46 46),(R (R Z7451 u80 80) u94 94),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R (R Z3182 u46 46) u64 64),(R Z4718 u127 127)⟩,⟨⟨Z1082,Z6210,Z1082,Z1082⟩,(R u48 Z2472 48),Z3546,(R (R Z4903 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4920 u79 79) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1098,Z6238,Z1098,Z1098⟩,(R u57 (R u53 Z2525 53) 57),Z3563⟩,⟨⟨(R u65 Z208 65),(R Z5043 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1521 u32 32),(R Z6614 u46 46),(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u117 Z2750 117),Z3833⟩,⟨⟨Z464,Z5405,Z464,Z464⟩,⟨Z1937,(R (R Z6936 u80 80) u94 94),Z1937,Z1937⟩,(R u121 Z2938 121),(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u47 Z723 47),(R Z5813 u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u47 Z2196 47),(R (R Z7502 u88 88) u94 94),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u128 Z3301 128),(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4942 u79 79) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1207 u32 32),(R Z6318 u80 80),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2611,Z3613⟩,⟨⟨(R Z275 u78 78),(R Z5087 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1760 u106 106),(R Z6738 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2783 117),Z3877⟩,⟨⟨Z546,(R Z5562 u93 93),Z546,Z546⟩,⟨Z1977,(R Z7076 u80 80),Z1977,Z1977⟩,(R u57 Z2955 57),Z4302⟩,⟨⟨Z887,(R Z5871 u127 127),Z887,Z887⟩,Z2245,Z3359,(R (R Z4748 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4978 u79 79) u93 93) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1302,Z6418,Z1302,Z1302⟩,Z2675,Z3710⟩,⟨⟨(R u4 Z345 4),(R Z5191 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u4 Z1827 4),(R Z6791 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2833 117),(R (R Z3994 u78 78) u93 93)⟩,⟨⟨Z603,(R Z5701 u127 127),Z603,Z603⟩,⟨(R u48 Z2035 48),(R (R Z7190 u80 80) u88 88),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u121 Z3039 121),(R Z4551 u127 127)⟩,⟨⟨(R Z941 u27 27),(R Z6042 u80 80),(R Z941 u27 27),(R Z941 u27 27)⟩,Z2330,Z3424,(R (R Z4822 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5018 u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z6518 u46 46) u92 92),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u53 Z2724 53),Z3778⟩,⟨⟨(R u65 Z421 65),(R Z5329 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1863 68),Z6884,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2914 57),(R (R Z4120 u79 79) u127 127)⟩,⟨⟨Z663,(R (R Z5767 u106 106) u127 127),Z663,Z663⟩,⟨(R u57 Z2086 57),(R (R Z7401 u80 80) u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3102 u92 92),Z4682⟩,⟨⟨Z1023,Z6138,Z1023,Z1023⟩,(R u48 (R u47 Z2408 47) 48),Z3498,(R Z4889 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4927 u79 79) u87 87) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6254 u94 94),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u121 (R u117 Z2551 117) 121),Z3581⟩,⟨⟨(R u65 Z218 65),(R Z5048 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u65 Z1689 65),(R Z6658 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2754 53),Z3858⟩,⟨⟨(R Z490 u106 106),(R Z5411 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1949 u46 46),(R Z6944 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2943 121),(R Z4233 u87 87)⟩,⟨⟨(R u48 Z767 48),(R Z5831 u127 127),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z2223,Z7544,Z2223,Z2223⟩,(R u128 (R (R Z3311 u112 112) u127 127) 128),(R (R Z4733 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4950 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1253 57),(R Z6342 u80 80),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2649,Z3635⟩,⟨⟨(R Z280 u78 78),(R Z5147 u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1764 u106 106),Z6748,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2787 117),Z3881⟩,⟨⟨(R u4 Z555 4),(R Z5574 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u47 Z1995 47),(R Z7097 u94 94),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2977 121),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨Z899,Z5966,Z899,Z899⟩,Z2276,Z3378,(R (R Z4754 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4999 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z6453 u88 88) u94 94),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,Z2690,Z3733⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u4 Z1834 4),(R Z6808 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2878,(R Z4038 u78 78)⟩,⟨⟨Z619,(R (R Z5716 u106 106) u127 127),Z619,Z619⟩,⟨Z2057,(R Z7197 u80 80),Z2057,Z2057⟩,Z3060,(R Z4570 u106 106)⟩,⟨⟨(R u4 Z976 4),Z6074,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2346,Z3430,(R Z4844 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5023 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1472,(R Z6541 u94 94),Z1472,Z1472⟩,(R u53 Z2732 53),Z3784⟩,⟨⟨(R u65 Z428 65),(R (R Z5339 u93 93) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u53 Z1881 53),Z6901,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u57 Z2921 57),(R Z4134 u93 93)⟩,⟨⟨(R Z675 u46 46),(R (R Z5782 u106 106) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u121 Z2125 121),(R (R Z7428 u80 80) u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4692 u127 127)⟩,⟨⟨(R u53 Z1041 53),Z6162,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u47 Z2417 47),Z3505,(R Z4894 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4932 u79 79) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6278 u46 46),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,Z2581,Z3589⟩,⟨⟨Z243,(R Z5052 u79 79),Z243,Z243⟩,⟨Z1720,(R Z6694 u46 46),Z1720,Z1720⟩,(R u53 Z2758 53),Z3862⟩,⟨⟨Z515,(R Z5416 u127 127),Z515,Z515⟩,⟨Z1963,(R Z7053 u80 80),Z1963,Z1963⟩,(R u57 Z2947 57),(R Z4246 u87 87)⟩,⟨⟨(R u1 Z814 1),(R Z5856 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2236 u111 111),(R Z7586 u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3331,(R (R Z4739 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4969 u79 79) u93 93) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),(R Z6362 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2665,Z3651⟩,⟨⟨(R Z329 u79 79),Z5161,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1791,Z6774,Z1791,Z1791⟩,(R u53 Z2808 53),Z3885⟩,⟨⟨(R u4 Z563 4),(R (R Z5583 u93 93) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z2024 u111 111),(R Z7132 u94 94),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3001 57),(R Z4414 u93 93)⟩,⟨⟨Z911,(R Z5986 u92 92),Z911,Z911⟩,(R (R Z2291 u106 106) u112 112),Z3388,(R (R (R Z4783 u78 78) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5006 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1339 u94 94),(R Z6474 u88 88),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2713,Z3741⟩,⟨⟨(R u68 Z373 68),(R (R Z5271 u87 87) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u68 Z1848 68),(R (R Z6829 u92 92) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 Z2890 128),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),(R Z5742 u127 127),(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨Z2068,(R (R Z7297 u80 80) u94 94),Z2068,Z2068⟩,(R Z3074 u64 64),(R (R Z4587 u106 106) u127 127)⟩,⟨⟨(R u4 Z984 4),Z6106,(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R (R Z2397 u78 78) u106 106) u112 112),Z3456,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5027 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1507,(R Z6550 u94 94),Z1507,Z1507⟩,(R u117 Z2738 117),Z3801⟩,⟨⟨Z440,(R Z5376 u106 106),Z440,Z440⟩,⟨(R u117 Z1905 117),(R Z6907 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2929 57),Z4166⟩,⟨⟨Z706,(R (R Z5788 u106 106) u127 127),Z706,Z706⟩,⟨Z2145,(R (R Z7447 u80 80) u94 94),Z2145,Z2145⟩,(R (R Z3179 u46 46) u64 64),(R Z4705 u127 127)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R Z6194 u94 94),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R u48 (R u47 Z2459 47) 48),Z3533,(R Z4899 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4936 u79 79) u87 87) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,(R (R Z6302 u80 80) u88 88),Z1186,Z1186⟩,Z2602,Z3595⟩,⟨⟨Z254,(R (R Z5056 u79 79) u127 127),Z254,Z254⟩,⟨Z1729,Z6732,Z1729,Z1729⟩,(R u53 Z2762 53),Z3873⟩,⟨⟨Z523,(R (R Z5545 u93 93) u106 106),Z523,Z523⟩,⟨Z1968,(R Z7068 u80 80),Z1968,Z1968⟩,(R u57 Z2951 57),(R Z4274 u106 106)⟩,⟨⟨Z864,(R Z5865 u127 127),Z864,Z864⟩,⟨(R Z2240 u111 111),(R Z7833 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3352,(R (R Z4743 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4974 u79 79) u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1288,(R Z6386 u46 46),Z1288,Z1288⟩,Z2669,Z3675⟩,⟨⟨(R u4 Z335 4),Z5183,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1815,(R (R Z6783 u80 80) u94 94),Z1815,Z1815⟩,(R u53 Z2819 53),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R u68 Z581 68),(R (R Z5671 u106 106) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z2029 u111 111),(R Z7159 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3013 57),(R Z4510 u127 127)⟩,⟨⟨Z916,Z6006,Z916,Z916⟩,Z2295,Z3415,(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5011 u79 79) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R (R Z6494 u92 92) u94 94),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,Z2717,Z3762⟩,⟨⟨(R u1 Z398 1),(R Z5300 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1857 68),(R Z6846 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2897,(R Z4101 u79 79)⟩,⟨⟨Z655,(R Z5752 u127 127),Z655,Z655⟩,⟨(R Z2080 u112 112),(R Z7356 u94 94),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3086,(R Z4619 u127 127)⟩,⟨⟨(R u4 Z990 4),(R Z6122 u88 88),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u48 (R u47 Z2404 47) 48),Z3472,(R (R (R Z4867 u78 78) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5033 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1517,(R Z6562 u94 94),Z1517,Z1517⟩,(R u117 Z2744 117),Z3828⟩,⟨⟨Z456,Z5395,Z456,Z456⟩,⟨(R u117 Z1914 117),(R Z6917 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2933 121),(R Z4190 u87 87)⟩,⟨⟨(R u47 Z712 47),(R Z5795 u127 127),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z2159 u46 46),(R Z7463 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u128 Z3196 128),(R Z4719 u127 127)⟩,⟨⟨Z1087,Z6214,Z1087,Z1087⟩,(R (R u48 (R Z2480 u46 46) 48) u64 64),Z3547,(R (R Z4907 u79 79) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4921 u79 79) u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1101,(R Z6246 u88 88),Z1101,Z1101⟩,(R u121 (R u117 Z2538 117) 121),Z3566⟩,⟨⟨(R u65 Z212 65),(R Z5045 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1526 u32 32),Z6622,(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R u117 Z2751 117),Z3837⟩,⟨⟨Z466,(R Z5407 u127 127),Z466,Z466⟩,⟨(R Z1945 u46 46),(R Z6940 u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2939 121),(R Z4218 u87 87)⟩,⟨⟨Z760,(R Z5815 u127 127),Z760,Z760⟩,⟨Z2198,(R Z7510 u88 88),Z2198,Z2198⟩,(R u128 (R u96 Z3303 96) 128),(R Z4729 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4943 u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1208 u32 32),(R Z6326 u80 80),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2613,Z3620⟩,⟨⟨(R Z276 u78 78),(R Z5113 u93 93),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1761,Z6742,Z1761,Z1761⟩,(R u117 Z2784 117),Z3878⟩,⟨⟨(R u4 Z548 4),(R Z5564 u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u47 Z1982 47),(R (R Z7078 u46 46) u80 80),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z2956 57),Z4306⟩,⟨⟨Z888,(R Z5872 u127 127),Z888,Z888⟩,(R u48 Z2248 48),Z3373,(R (R Z4749 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4991 u79 79),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1305,(R Z6434 u46 46),Z1305,Z1305⟩,Z2677,Z3712⟩,⟨⟨(R u4 Z346 4),(R Z5192 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u4 Z1828 4),(R Z6796 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2835 117),(R Z4026 u78 78)⟩,⟨⟨Z607,(R Z5704 u127 127),Z607,Z607⟩,⟨(R u48 Z2038 48),(R (R Z7191 u80 80) u92 92),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4552 u127 127)⟩,⟨⟨(R u91 Z958 91),(R Z6054 u88 88),(R u91 Z958 91),(R u91 Z958 91)⟩,(R Z2342 u111 111),Z3425,(R (R Z4824 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5019 u79 79) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1420 u32 32),(R Z6526 u92 92),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u53 Z2725 53),Z3780⟩,⟨⟨(R u65 Z422 65),(R Z5332 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1864 68),Z6885,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2917 57),(R Z4122 u87 87)⟩,⟨⟨Z664,(R Z5776 u106 106),Z664,Z664⟩,⟨(R u57 Z2089 57),(R (R Z7413 u80 80) u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4689 u127 127)⟩,⟨⟨(R u53 Z1027 53),Z6146,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u48 (R u47 Z2409 47) 48),Z3500,(R Z4890 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4928 u79 79) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1125 u88 88),Z6262,(R Z1125 u88 88),(R Z1125 u88 88)⟩,Z2560,Z3583⟩,⟨⟨(R u65 Z219 65),(R Z5049 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u65 Z1694 65),Z6666,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2755 53),Z3859⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5412,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1950 u46 46),(R Z6976 u88 88),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2944 121),(R Z4234 u87 87)⟩,⟨⟨(R u48 Z771 48),(R Z5834 u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z2224,(R Z7553 u46 46),Z2224,Z2224⟩,Z3317,(R (R (R Z4734 u78 78) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4951 u79 79) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1254 57),(R Z6354 u88 88),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2658,Z3637⟩,⟨⟨Z302,(R Z5148 u106 106),Z302,Z302⟩,⟨Z1765,(R Z6749 u80 80),Z1765,Z1765⟩,(R u117 Z2788 117),Z3882⟩,⟨⟨(R u4 Z557 4),(R (R Z5576 u93 93) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2007,(R (R Z7108 u88 88) u94 94),Z2007,Z2007⟩,(R u121 Z2979 121),(R Z4398 u93 93)⟩,⟨⟨Z901,(R Z5970 u80 80),Z901,Z901⟩,Z2278,Z3382,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5001 u79 79) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z6454 u88 88) u94 94),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2693,Z3737⟩,⟨⟨(R u4 Z353 4),(R (R Z5257 u87 87) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1836 4),(R (R Z6819 u88 88) u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2880 u64 64),(R Z4042 u78 78)⟩,⟨⟨Z621,(R Z5724 u127 127),Z621,Z621⟩,⟨Z2059,(R (R Z7198 u46 46) u80 80),Z2059,Z2059⟩,Z3061,(R Z4574 u106 106)⟩,⟨⟨(R u4 Z978 4),Z6078,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2347 u111 111),Z3441,(R Z4845 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5024 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1473 u31 31),(R Z6545 u94 94),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2735 53),Z3787⟩,⟨⟨(R u65 Z430 65),(R Z5362 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u53 Z1891 53),(R Z6902 u80 80),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2922 57),Z4142⟩,⟨⟨(R Z676 u46 46),(R Z5783 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u121 Z2126 121),(R (R Z7432 u80 80) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3136 117) 121),Z4693⟩,⟨⟨(R u53 Z1043 53),Z6170,(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u47 Z2418 47),Z3506,(R Z4895 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4933 u79 79) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z6286,Z1135,Z1135⟩,Z2582,Z3591⟩,⟨⟨Z248,(R (R Z5053 u79 79) u127 127),Z248,Z248⟩,⟨Z1723,Z6714,Z1723,Z1723⟩,(R u53 Z2759 53),Z3863⟩,⟨⟨(R Z517 u27 27),(R Z5417 u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1964,(R Z7058 u94 94),Z1964,Z1964⟩,(R u57 Z2948 57),(R (R Z4250 u87 87) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5859 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2237 u111 111),(R (R Z7641 u88 88) u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3337,(R (R Z4740 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4970 u79 79) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),Z6370,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2666,Z3665⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z5164 u127 127),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1802,(R Z6775 u46 46),Z1802,Z1802⟩,(R u53 Z2809 53),Z3886⟩,⟨⟨(R u4 Z564 4),(R (R Z5585 u93 93) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z2025 u111 111),(R (R Z7133 u46 46) u94 94),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z3002 57),(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z913,(R Z5989 u94 94),Z913,Z913⟩,(R Z2292 u106 106),Z3390,(R (R Z4785 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5007 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z6478 u46 46) u88 88),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2714,Z3756⟩,⟨⟨Z387,(R (R (R Z5276 u87 87) u106 106) u127 127),Z387,Z387⟩,⟨(R u68 Z1851 68),(R Z6842 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2891,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z5746 u127 127),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z2072,(R Z7301 u80 80),Z2072,Z2072⟩,(R Z3075 u64 64),Z4601⟩,⟨⟨(R u4 Z986 4),(R Z6110 u80 80),(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3458,(R (R Z4858 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5028 u79 79) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1508,(R (R Z6553 u46 46) u94 94),Z1508,Z1508⟩,(R u117 Z2740 117),Z3806⟩,⟨⟨Z446,(R (R Z5381 u106 106) u127 127),Z446,Z446⟩,⟨(R u117 Z1909 117),Z6912,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2930 121),Z4178⟩,⟨⟨Z707,Z5790,Z707,Z707⟩,⟨Z2151,(R (R Z7448 u80 80) u94 94),Z2151,Z2151⟩,(R Z3180 u64 64),(R Z4707 u127 127)⟩,⟨⟨Z1076,Z6202,Z1076,Z1076⟩,(R u48 (R u47 Z2461 47) 48),Z3534,(R (R Z4900 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4938 u79 79) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,(R (R Z6306 u80 80) u92 92),Z1195,Z1195⟩,Z2607,Z3596⟩,⟨⟨Z257,(R (R Z5072 u87 87) u127 127),Z257,Z257⟩,⟨Z1734,(R Z6733 u80 80),Z1734,Z1734⟩,(R u53 Z2763 53),Z3874⟩,⟨⟨(R u91 Z529 91),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1971,(R (R Z7070 u80 80) u88 88),Z1971,Z1971⟩,(R u57 Z2952 57),(R Z4275 u106 106)⟩,⟨⟨Z879,(R Z5867 u127 127),Z879,Z879⟩,(R Z2241 u111 111),Z3353,(R (R Z4745 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4975 u79 79) u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1291,Z6394,Z1291,Z1291⟩,Z2670,Z3677⟩,⟨⟨(R u4 Z339 4),Z5184,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1818,(R Z6787 u80 80),Z1818,Z1818⟩,(R u53 Z2820 53),(R Z3986 u78 78)⟩,⟨⟨(R u68 Z587 68),(R Z5679 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2030,(R Z7173 u80 80),Z2030,Z2030⟩,(R u121 Z3027 121),(R Z4511 u127 127)⟩,⟨⟨Z917,Z6010,Z917,Z917⟩,(R u47 Z2308 47),Z3417,(R Z4795 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5012 u79 79) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z6502 u92 92),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,Z2718,Z3763⟩,⟨⟨(R u1 Z404 1),(R (R Z5302 u87 87) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u68 Z1859 68),(R Z6859 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u128 Z2899 128),(R Z4114 u79 79)⟩,⟨⟨Z657,(R Z5755 u106 106),Z657,Z657⟩,⟨(R Z2081 u112 112),(R Z7357 u94 94),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u128 Z3089 128),Z4629⟩,⟨⟨(R u68 Z999 68),(R Z6126 u92 92),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u48 (R u47 Z2405 47) 48),Z3488,(R Z4868 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5034 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1518,Z6602,Z1518,Z1518⟩,(R u117 Z2745 117),Z3829⟩,⟨⟨Z459,(R Z5396 u127 127),Z459,Z459⟩,⟨(R u117 Z1917 117),(R Z6922 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2934 121),(R (R Z4198 u87 87) u93 93)⟩,⟨⟨(R u47 Z714 47),Z5803,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R Z2161 u46 46),(R (R Z7475 u46 46) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u128 Z3198 128),Z4722⟩,⟨⟨Z1088,(R Z6218 u46 46),Z1088,Z1088⟩,(R u57 (R u53 Z2512 53) 57),Z3548,(R Z4915 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17882 ok17882)

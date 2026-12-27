import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s18798 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 837765195719196718) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1153040262600785952) (lf 1433647) (lf 1433647)) (lf 57731139018789) (lf 3342661)) (node (node (lf 783713206178758790) (lf 9298194940028278063156) (lf 783713206178758790) (lf 783713206178758790)) (lf 16711622837) (lf 7584194637) (lf 810734803271188510)) (node (node (lf 10671579275) (lf 9298140915524447191126) (lf 10671579275) (lf 10671579275)) (lf 1663051) (lf 2023543) (lf 1135009369739460666)) (node (node (lf 15369281699) (lf 6789077437138304417806) (lf 15369281699) (lf 15369281699)) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 783713204097630238))) (node (node (node (lf 7158066364012550996100) (lf 981880383795314734) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703057) (lf 140750240481328) (lf 7583703057) (lf 7583703057)) (lf 9076870068535266394278) (lf 3539291)) (node (node (lf 10403111059) (lf 963872582355566650) (lf 10403111059) (lf 10403111059)) (lf 9224227823600260169882) (lf 2089199) (lf 1134993976576671774)) (node (node (lf 12684845197) (lf 9371981937213971415130) (lf 12684845197) (lf 12684845197)) (lf 1071978770662473870) (lf 2023639) (lf 1026938371710943318)) (node (node (lf 2751782949) (lf 140750105985038) (lf 2751782949) (lf 2751782949)) (lf 104576584825608357357961242) (lf 3195149) (lf 837756399626174494))) (node (node (node (lf 1368199) (lf 9372062977818008420398) (lf 1368199) (lf 1368199)) (node (lf 31339638464533) (lf 140751985410136) (lf 31339638464533) (lf 31339638464533)) (lf 136355080093924) (lf 3457393)) (node (node (lf 10256777027746147745798) (lf 1144016568390123578) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 17114325167) (lf 679987) (lf 1135002771930857477)) (node (node (lf 52228882915351) (lf 1144050653250650224) (lf 52228882915351) (lf 52228882915351)) (lf 14564352149) (lf 9445854497302812229816) (lf 1135026961791287386)) (node (node (lf 12416589993) (lf 8191048005539336503318) (lf 12416589993) (lf 12416589993)) (lf 69825364451359) (lf 3195163) (lf 8486484145493424947230))) (node (node (node (lf 9597722763) (lf 1144013269854945332) (lf 9597722763) (lf 9597722763)) (node (lf 12416508055) (lf 140752387293276) (lf 12416508055) (lf 12416508055)) (lf 109412288176133264657432618) (lf 3416479)) (node (node (lf 3825475609) (lf 1144034160575987788) (lf 3825475609) (lf 3825475609)) (lf 15369543875) (lf 2007157) (lf 1135006071204577332)) (node (node (lf 1318945) (lf 17181728860) (lf 1318945) (lf 1318945)) (lf 103367511432038939215151174) (lf 1711436586065690716) (lf 138547391594608)) (node (node (lf 12685025451) (lf 1153043560464629782) (lf 12685025451) (lf 12685025451)) (lf 17114587295) (lf 3375413) (lf 9372062969021915398174)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865983540887598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328842871013457934) (lf 1153049058693939232) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 128108474179749) (lf 3408215)) (node (node (lf 2214731789) (lf 9298276004821570879540) (lf 2214731789) (lf 2214731789)) (lf 1531963) (lf 16980484325) (lf 963857190602063902)) (node (node (lf 14698111123) (lf 9298194958719975735382) (lf 14698111123) (lf 14698111123)) (lf 1663115) (lf 8523800679) (lf 119855693643852)) (node (node (lf 8412526037914533249156) (lf 5903651735997144842254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12691900403601495359512) (lf 141304291885304) (lf 6862999530218191224862))) (node (node (node (lf 565253) (lf 8486529190285791756334) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 1044931877553274928) (lf 1466419) (lf 1466419)) (lf 1908841) (lf 3391845)) (node (node (lf 14161240211) (lf 8486484160886587736122) (lf 14161240211) (lf 14161240211)) (lf 16980091067) (lf 13577312605488510992432) (lf 1144001175831429150)) (node (node (lf 12684796045) (lf 9298276025712291807322) (lf 12684796045) (lf 12684796045)) (lf 6107586627) (lf 13872496543863466164280) (lf 1117010364258517078)) (node (node (lf 3288670245) (lf 1153030365788028942) (lf 3288670245) (lf 3288670245)) (lf 122610245066907) (lf 3211535) (lf 963857187447865374))) (node (node (node (lf 598033) (lf 8043618184630142189620) (lf 598033) (lf 598033)) (node (lf 11363716797751741415444) (lf 140753059151976) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 909421) (lf 3424627)) (node (node (lf 10671546515) (lf 981902372551442508) (lf 10671546515) (lf 10671546515)) (lf 3825606689) (lf 2007267) (lf 1144009971924451374)) (node (node (lf 87421577519247) (lf 140752723214348) (lf 87421577519247) (lf 87421577519247)) (lf 16443285653) (lf 1024123) (lf 1144034161180262490)) (node (node (lf 3959808043) (lf 1153009475603660822) (lf 3959808043) (lf 3959808043)) (lf 17114587355) (lf 3211553) (lf 9371927861033094037534))) (node (node (node (lf 13624369291) (lf 9298122882434240004148) (lf 13624369291) (lf 13624369291)) (lf 12013854871) (lf 1941707) (lf 3539325)) (node (node (lf 10805780631) (lf 126451354222668) (lf 10805780631) (lf 10805780631)) (lf 12027664485213765386246) (lf 8389566565) (lf 963872583899070522)) (node (node (lf 1319071) (lf 1152999579327774732) (lf 1319071) (lf 1319071)) (lf 122610110881943) (lf 1153060609606910140) (lf 1135043454465704056)) (node (node (lf 11879620749) (lf 1153018271965249562) (lf 11879620749) (lf 11879620749)) (lf 1826977) (lf 3391803) (lf 7896017207143898185774)))) (node (node (node (node (lf 1138823) (lf 1144009971320061998) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 1153018272770555942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9003056068993060733092) (lf 3227993)) (node (node (lf 1543675923) (lf 981886979388571706) (lf 1543675923) (lf 1543675923)) (lf 1414197357163397146) (lf 8523751535) (lf 981871586225405959)) (node (node (lf 102815008776339) (lf 9298276023513268551766) (lf 102815008776339) (lf 102815008776339)) (lf 12249124504285601153092) (lf 16712130791) (lf 136348368306252)) (node (node (lf 11745435815) (lf 8191075022739054264334) (lf 11745435815) (lf 11745435815)) (lf 16711885015) (lf 3514795) (lf 8486313008707584557086))) (node (node (node (lf 1613957) (lf 1035923579323858990) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 140750106329144) (lf 12148170915) (lf 12148170915)) (lf 62129454243913) (lf 3424615)) (node (node (lf 1243022086067363844) (lf 8486529196882861523002) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 16980091061) (lf 958563) (lf 963865986695086126)) (node (node (lf 1302559) (lf 1135032458745348196) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 136905775456441) (lf 1144031962157006934)) (node (node (lf 7046832169) (lf 1153043559927758862) (lf 7046832169) (lf 7046832169)) (lf 1126020317460381850) (lf 3195157) (lf 1144001175227039774))) (node (node (node (lf 1384583) (lf 9297996781644673400884) (lf 1384583) (lf 1384583)) (node (lf 9002839869819446395028) (lf 140752388079710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 892971) (lf 3408249)) (node (node (lf 1253401) (lf 1117010363385823308) (lf 1253401) (lf 1253401)) (lf 175925618933792) (lf 2023651) (lf 963869285229969460)) (node (node (lf 122608365592731) (lf 137999447457824) (lf 122608365592731) (lf 122608365592731)) (lf 1098997070428668052) (lf 2072827) (lf 1144039658604183652)) (node (node (lf 1400995) (lf 1153022669743390742) (lf 1400995) (lf 1400995)) (lf 2089183) (lf 3195173) (lf 1035914783230836766))) (node (node (node (lf 1207006482650996740) (lf 9150566944242804670516) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1107989974287270038) (lf 1958059) (lf 3441023)) (node (node (lf 12416458905) (lf 136347495825484) (lf 12416458905) (lf 12416458905)) (lf 15503909063) (lf 2040053) (lf 102262098051077)) (node (node (lf 12013838499) (lf 999902480765272076) (lf 12013838499) (lf 12013838499)) (lf 122609976533143) (lf 1720444884832141422) (lf 1144052852743716988)) (node (node (lf 12684927117) (lf 140747823874074) (lf 12684927117) (lf 12684927117)) (lf 140752388292768) (lf 3522875) (lf 9150395804158429397038)))) (node (node (node (node (lf 1204363) (lf 9150548926545760272430) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 8191183127821809025072) (lf 1450033) (lf 1450033)) (lf 108203214782563847118798886) (lf 3391835)) (node (node (lf 1812127763) (lf 1135009369000869946) (lf 1812127763) (lf 1812127763)) (lf 9224227824150620029098) (lf 8523735087) (lf 1035914784774340638)) (node (node (lf 10805797005) (lf 9298185953719744233562) (lf 10805797005) (lf 10805797005)) (lf 1827015) (lf 17114783959) (lf 139646903238732)) (node (node (lf 15503515811) (lf 6789194530728616263694) (lf 15503515811) (lf 15503515811)) (lf 1794139) (lf 3227913) (lf 9371756724247253647390))) (node (node (node (lf 319495) (lf 1116988373153480750) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 140749837140024) (lf 1466515) (lf 1466515)) (lf 66528037642281) (lf 3285391)) (node (node (lf 1482901) (lf 9298194943326812946490) (lf 1482901) (lf 1482901)) (lf 17114325179) (lf 974931) (lf 95665028186117)) (node (node (lf 18144022421519) (lf 1135033558256975974) (lf 18144022421519) (lf 18144022421519)) (lf 14430134419) (lf 141303956185273) (lf 119855693824090)) (node (node (lf 15637749927) (lf 104463537504276) (lf 15637749927) (lf 15637749927)) (lf 191323345494106) (lf 3211543) (lf 9150548917749667250206))) (node (node (node (lf 92369178378372) (lf 1026919677798481972) (lf 92369178378372) (lf 92369178378372)) (node (lf 12416606359) (lf 1153043563685855302) (lf 12416606359) (lf 12416606359)) (lf 811083) (lf 3187075)) (node (node (lf 5972893719) (lf 1035947767908483148) (lf 5972893719) (lf 5972893719)) (lf 1613893) (lf 2056371) (lf 98965107114036)) (node (node (lf 8191210140627843104918) (lf 138003609010270) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 52232775721031) (lf 2072701) (lf 1144040758115811430)) (node (node (lf 12550791339) (lf 1153030366324899862) (lf 12550791339) (lf 12550791339)) (lf 17114587355) (lf 3309863) (lf 1116979577060458526))) (node (node (node (lf 96217938911371) (lf 9150611980239078457396) (lf 96217938911371) (lf 96217938911371)) (lf 8120639541) (lf 9224444023323630321834) (lf 139647037456389)) (node (node (lf 50031738740763) (lf 1144052852273938508) (lf 50031738740763) (lf 50031738740763)) (lf 7047028807) (lf 16980549813) (lf 1116994971095728186)) (node (node (lf 10773348921001831055364) (lf 1153049057351761932) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8191327264458147414166) (lf 9445881521099734106334) (lf 7895990176750040891422)) (node (node (lf 1062946280492531852) (lf 140750106132512) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 1892579) (lf 3473729) (lf 7896044228741662457902))))) (node (node (node (node (node (lf 155659) (lf 9150422825756193669166) (lf 155659) (lf 155659)) (node (lf 26941189316623) (lf 999887084515459104) (lf 26941189316623) (lf 26941189316623)) (lf 107598678076773038304280644) (lf 3162439)) (node (node (lf 1140973581) (lf 1116991671688364084) (lf 1140973581) (lf 1140973581)) (lf 16711622825) (lf 8389501029) (lf 810734803405406238)) (node (node (lf 12550660251) (lf 9371927891819419615318) (lf 12550660251) (lf 12550660251)) (lf 6107537483) (lf 8523817079) (lf 1144016568860000314)) (node (node (lf 12148088997) (lf 675618015605342222) (lf 12148088997) (lf 12148088997)) (lf 1777753) (lf 17249067261) (lf 9150368773764572102686))) (node (node (node (lf 106501) (lf 9150566940944269787182) (lf 106501) (lf 106501)) (node (lf 11216124826914795094032) (lf 1153029268558086192) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 8781695141208057757862) (lf 3178845)) (node (node (lf 12013723795) (lf 9150548933142830039098) (lf 12013723795) (lf 12013723795)) (lf 12685107381) (lf 17114718383) (lf 1144001175226662917)) (node (node (lf 10805747853) (lf 1117012562409291866) (lf 10805747853) (lf 10805747853)) (lf 1728595) (lf 2039929) (lf 1035945571099918422)) (node (node (lf 3288670247) (lf 104463134851086) (lf 3288670247) (lf 3288670247)) (lf 104576584825608357357895706) (lf 3244301) (lf 9150422816960100646942))) (node (node (node (lf 1630343) (lf 9372080992216517935150) (lf 1630343) (lf 1630343)) (node (lf 11363716797751741530148) (lf 122058407919708) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 128108541542568) (lf 3482023)) (node (node (lf 10671562903) (lf 9298276008120105762874) (lf 10671562903) (lf 10671562903)) (lf 17114325151) (lf 111830139851395718072385586) (lf 1135002772535476270)) (node (node (lf 52228882915343) (lf 1144052852273938544) (lf 52228882915343) (lf 52228882915343)) (lf 14161584277) (lf 9187586568371679461560) (lf 1135026961925505114)) (node (node (lf 15637815465) (lf 1153006177068728342) (lf 15637815465) (lf 15637815465)) (lf 69825364418591) (lf 3244315) (lf 981871587702292510))) (node (node (node (lf 10403029131) (lf 8043744285419708792884) (lf 10403029131) (lf 10403029131)) (node (lf 16577405079) (lf 140753058463836) (lf 16577405079) (lf 16577405079)) (lf 1958125) (lf 3441021)) (node (node (lf 5972959257) (lf 1035953265466703948) (lf 5972959257) (lf 5972959257)) (lf 125357547602052) (lf 8389599349) (lf 1144013270325116980)) (node (node (lf 2214846489) (lf 140754334498910) (lf 2214846489) (lf 2214846489)) (lf 103367511432038939215151126) (lf 14020088513050675347548) (lf 138547525812336)) (node (node (lf 11879669901) (lf 1153049058022850582) (lf 11879669901) (lf 11879669901)) (lf 1827033) (lf 3391797) (lf 9372080983420424912926)))) (node (node (node (node (lf 1138821) (lf 981880382318805038) (lf 1138821) (lf 1138821)) (node (lf 105015240155279) (lf 1153018272636338212) (lf 105015240155279) (lf 105015240155279)) (lf 9003074085041039229124) (lf 3424599)) (node (node (lf 3288473613) (lf 9372062981116543303732) (lf 3288473613) (lf 3288473613)) (lf 32439015923739) (lf 1941733) (lf 963857190736281630)) (node (node (lf 12550627467) (lf 1117010363386036310) (lf 12550627467) (lf 12550627467)) (lf 14698504387) (lf 8523800663) (lf 125353251864652)) (node (node (lf 1368103) (lf 8191048001141289992206) (lf 1368103) (lf 1368103)) (lf 1549304248486395928) (lf 3162371) (lf 810734799445983262))) (node (node (node (lf 1155205) (lf 1026916380069101614) (lf 1155205) (lf 1155205)) (node (lf 3959857203) (lf 140749300269104) (lf 3959857203) (lf 3959857203)) (lf 62129454243941) (lf 3424613)) (node (node (lf 1220629) (lf 981886980865081402) (lf 1220629) (lf 1220629)) (lf 16980091067) (lf 13577312605488510992432) (lf 837765197128482862)) (node (node (lf 103364831690900) (lf 9372063002007264231514) (lf 103364831690900) (lf 103364831690900)) (lf 6107586579) (lf 13872496543863466033208) (lf 1135024762768031830)) (node (node (lf 3825541157) (lf 1153040261392826382) (lf 3825541157) (lf 3825541157)) (lf 1126021967331868874) (lf 3244303) (lf 981871586225782814))) (node (node (node (lf 598057) (lf 8486340042399976734772) (lf 598057) (lf 598057)) (node (lf 103916265447573) (lf 108864402587718) (lf 103916265447573) (lf 103916265447573)) (lf 893027) (lf 3539315)) (node (node (lf 14429642899) (lf 1026938369496236108) (lf 14429642899) (lf 14429642899)) (lf 21475295280) (lf 2007251) (lf 837768495797583924)) (node (node (lf 105014032031895) (lf 140754333843470) (lf 105014032031895) (lf 105014032031895)) (lf 134154915823812) (lf 1040507) (lf 1035953267547095140)) (node (node (lf 3959775267) (lf 1153012774138593302) (lf 3959775267) (lf 3959775267)) (lf 1827031) (lf 3244321) (lf 1026907583976079390))) (node (node (node (lf 7453250302387237781643) (lf 8412697181293080428596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12819161239) (lf 1941675) (lf 3359103)) (node (node (lf 12416393367) (lf 1117019159478976588) (lf 12416393367) (lf 12416393367)) (lf 14430036163) (lf 8389566517) (lf 981886982408585274)) (node (node (lf 1319065) (lf 1153009474932572172) (lf 1319065) (lf 1319065)) (lf 119311441649815) (lf 1139548161054703804) (lf 1135043454599921784)) (node (node (lf 12685025421) (lf 1153022670011826202) (lf 12685025421) (lf 12685025421)) (lf 2105561) (lf 3440955) (lf 8043591159733843034158)))) (node (node (node (node (lf 1204359) (lf 8043744282121173909550) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651726) (lf 1153022670817132582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9003074083391570215076) (lf 3277145)) (node (node (lf 1812111379) (lf 1035930175722324026) (lf 1812111379) (lf 1812111379)) (lf 11585104749883086422042) (lf 7584210991) (lf 981871589245796382)) (node (node (lf 102815008776331) (lf 9372062999808240975958) (lf 102815008776331) (lf 102815008776331)) (lf 12249124504285601153036) (lf 16712130775) (lf 138546787221509)) (node (node (lf 127005338443943) (lf 1153009475066789902) (lf 127005338443943) (lf 127005338443943)) (lf 2040025) (lf 3547567) (lf 810734801861902366))) (node (node (node (lf 1105927) (lf 9150620984139798331438) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 999903583229689912) (lf 12148170899) (lf 12148170899)) (lf 62129454243881) (lf 3457383)) (node (node (lf 1220755) (lf 9298185936127558189114) (lf 1220755) (lf 1220755)) (lf 2072765) (lf 958547) (lf 963865983540641799)) (node (node (lf 18144022454295) (lf 9298276031209849946212) (lf 18144022454295) (lf 18144022454295)) (lf 1728659) (lf 141303956283625) (lf 1026940570734198874)) (node (node (lf 7046897705) (lf 1153049057485979662) (lf 7046897705) (lf 7046897705)) (lf 9224371956382669815962) (lf 3277077) (lf 8043744273325080887326))) (node (node (node (lf 1253509) (lf 9371783757939645825076) (lf 1253509) (lf 1253509)) (node (lf 9002857884217955877012) (lf 1153049061109858372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 909411) (lf 3424633)) (node (node (lf 1677910037) (lf 1135024762163740748) (lf 1677910037) (lf 1677910037)) (lf 175925618933792) (lf 2023635) (lf 963869285364187188)) (node (node (lf 105014031999119) (lf 140754334122032) (lf 105014031999119) (lf 105014031999119)) (lf 134154513055892) (lf 2089211) (lf 1144039658738401380)) (node (node (lf 1532075) (lf 140750106050582) (lf 1532075) (lf 1532075)) (lf 1826975) (lf 3227941) (lf 9150620975343705309214))) (node (node (node (lf 1155211) (lf 9298140896832749518900) (lf 1155211) (lf 1155211)) (lf 1107986675349635222) (lf 1859787) (lf 3473791)) (node (node (lf 14564139161) (lf 138546787516492) (lf 14564139161) (lf 14564139161)) (lf 1035945575395639430) (lf 16712114357) (lf 102263507779642)) (node (node (lf 8338730055520019054755) (lf 140750105968652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 135804653068439) (lf 1720444884832141406) (lf 1144052852877934716)) (node (node (lf 15906349197) (lf 1153043560733065242) (lf 15906349197) (lf 15906349197)) (lf 827491) (lf 3350935) (lf 9297969756748374245422)))) (node (node (node (node (lf 1597579) (lf 9298122879135705120814) (lf 1597579) (lf 1597579)) (node (lf 3288719377) (lf 1153022671488221232) (lf 3288719377) (lf 3288719377)) (lf 108203214782563297027211302) (lf 3440987)) (node (node (lf 5570256915) (lf 1144016568389828666) (lf 5570256915) (lf 5570256915)) (lf 9224227824150620029082) (lf 17114718439) (lf 86870479208478)) (node (node (lf 12684894363) (lf 1035947768579670106) (lf 12684894363) (lf 12684894363)) (lf 1630351) (lf 2089207) (lf 139647037456460)) (node (node (lf 15503581351) (lf 1153018271159943182) (lf 15503581351) (lf 15503581351)) (lf 52233044189211) (lf 3260681) (lf 837756397210255390))) (node (node (node (lf 581639) (lf 1135002771931398190) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 17181425852) (lf 12550824099) (lf 12550824099)) (lf 136904835916005) (lf 3375473)) (node (node (lf 1237015) (lf 9371981919621785370682) (lf 1237015) (lf 1237015)) (lf 105015911243935) (lf 974899) (lf 95666438012974)) (node (node (lf 52229017165847) (lf 9298276032309361573990) (lf 52229017165847) (lf 52229017165847)) (lf 14698569923) (lf 136904835801273) (lf 119855828041818)) (node (node (lf 11879653541) (lf 1153043560330412052) (lf 11879653541) (lf 11879653541)) (lf 1826911) (lf 3227927) (lf 9298122870339612098590))) (node (node (node (lf 1006739467) (lf 98963563315252) (lf 1006739467) (lf 1006739467)) (node (lf 12819308711) (lf 999917870841036888) (lf 12819308711) (lf 12819308711)) (lf 811051) (lf 3219847)) (node (node (lf 2214797333) (lf 119854284357708) (lf 2214797333) (lf 2214797333)) (lf 11953832472922519257092) (lf 1859795) (lf 1116991672560844852)) (node (node (lf 8191210140627843104910) (lf 140752723673156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 52232775720983) (lf 14020088513050675347548) (lf 1144040758250029158)) (node (node (lf 11745452171) (lf 1153040261929697302) (lf 11745452171) (lf 11745452171)) (lf 14967070879) (lf 3408175) (lf 1134993975838375966))) (node (node (node (lf 10671480971) (lf 9298185932829023305780) (lf 10671480971) (lf 10671480971)) (lf 66524279119913) (lf 1941613) (lf 783713205506916382)) (node (node (lf 50031738707979) (lf 8486484176279750525014) (lf 50031738707979) (lf 50031738707979)) (lf 5973286981) (lf 2007269) (lf 1116994971229945914)) (node (node (lf 88255274414891845003001860) (lf 1153002877996924942) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 9076798002144061571222) (lf 9445881521099734106302) (lf 8043564129339985739806)) (node (node (lf 1062952877965000844) (lf 104464342810656) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1859779) (lf 3522881) (lf 8043618181331607306286))))) (node (node (node (node (node (lf 548875) (lf 9297996778346138517550) (lf 548875) (lf 548875)) (node (lf 61026184060967) (lf 140748226527264) (lf 61026184060967) (lf 61026184060967)) (lf 107598678076773038304280612) (lf 3260743)) (node (node (lf 2214731791) (lf 1135006070466281524) (lf 2214731791) (lf 2214731791)) (lf 16711622809) (lf 7315693645) (lf 837756401169678366)) (node (node (lf 14698143899) (lf 1035945569556414550) (lf 14698143899) (lf 14698143899)) (lf 1663171) (lf 8121147495) (lf 1144016568994218042)) (node (node (lf 15369314469) (lf 8191029986742780477454) (lf 15369314469) (lf 15369314469)) (lf 66526426882073) (lf 17249067257) (lf 9297942726354516951070))) (node (node (node (lf 172037) (lf 9298140893534214635566) (lf 172037) (lf 172037)) (node (lf 11879702697) (lf 1153030368069730352) (lf 11879702697) (lf 11879702697)) (lf 9076843046387410583718) (lf 3342685)) (node (node (lf 14161207443) (lf 9298122885732774887482) (lf 14161207443) (lf 14161207443)) (lf 12685107381) (lf 1958063) (lf 1144001175697211422)) (node (node (lf 12684894357) (lf 1135026961187209306) (lf 12684894357) (lf 12684894357)) (lf 6107619411) (lf 66527500640313) (lf 117656670568534)) (node (node (lf 3825541159) (lf 140750240202766) (lf 3825541159) (lf 3825541159)) (lf 104576584816600607743361050) (lf 3326221) (lf 9297996769550045495326))) (node (node (node (lf 204817) (lf 837768491838160948) (lf 204817) (lf 204817)) (node (lf 11363716797751741530132) (lf 17181409372) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 136355080093864) (lf 3359091)) (node (node (lf 118208171548823) (lf 9372062984415078187066) (lf 118208171548823) (lf 118208171548823)) (lf 140200551768223) (lf 2023669) (lf 1135002772669693998)) (node (node (lf 52228882882575) (lf 9372081032898448162936) (lf 52228882882575) (lf 52228882882575)) (lf 14564237461) (lf 9445854497302006923448) (lf 1144034161046044762)) (node (node (lf 15637881001) (lf 720658409925640214) (lf 15637881001) (lf 15637881001)) (lf 14967070935) (lf 3277083) (lf 9150566932148176764958))) (node (node (node (lf 10403045515) (lf 963869283820683316) (lf 10403045515) (lf 10403045515)) (node (lf 12819259559) (lf 1153049062854688862) (lf 12819259559) (lf 12819259559)) (lf 1941731) (lf 3473789)) (node (node (lf 5973155865) (lf 125351842578508) (lf 5973155865) (lf 5973155865)) (lf 1630279) (lf 8121131109) (lf 1144013270459334708)) (node (node (lf 2214846481) (lf 140753059471464) (lf 2214846481) (lf 2214846481)) (lf 103367511432038389123694614) (lf 1153060609606975724) (lf 139646903238768)) (node (node (lf 12684976269) (lf 8191075029336124031002) (lf 12684976269) (lf 12684976269)) (lf 17248805081) (lf 3424565) (lf 6862999539014284247086)))) (node (node (node (node (lf 1204357) (lf 95665028431918) (lf 1204357) (lf 1204357)) (node (lf 7010555477762724118670) (lf 103365099618340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9003074085041039229092) (lf 3178841)) (node (node (lf 3288604689) (lf 9372080995515052818484) (lf 3288604689) (lf 3288604689)) (lf 1414197357163462698) (lf 2072813) (lf 981871586225405957)) (node (node (lf 14698111115) (lf 1135024762163953750) (lf 14698111115) (lf 14698111115)) (lf 14698504331) (lf 7986798679) (lf 8926396492)) (node (node (lf 10846892702916925472774) (lf 1153006176531857422) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1777879) (lf 3293443) (lf 7896017198347805163550))) (node (node (node (lf 1220741) (lf 9150611976940543574062) (lf 1220741) (lf 1220741)) (node (lf 1482931) (lf 1153043562209460272) (lf 1482931) (lf 1482931)) (lf 66527500755045) (lf 3457381)) (node (node (lf 1243006692703223812) (lf 9298140900131284402234) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1548469) (lf 1657386792662171696) (lf 837765192095219719)) (node (node (lf 103364831690892) (lf 9372081016405773746266) (lf 103364831690892) (lf 103364831690892)) (lf 1761491) (lf 13872496542763149099064) (lf 1135024762902249558)) (node (node (lf 7046766629) (lf 999877188910809102) (lf 7046766629) (lf 7046766629)) (lf 1126021967331868826) (lf 3260687) (lf 86868935409694))) (node (node (node (lf 79791760605869320014184452) (lf 837768494254080052) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936804533563976614036) (lf 122058542137436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1007725) (lf 3252619)) (node (node (lf 14429708439) (lf 1035945568885194828) (lf 14429708439) (lf 14429708439)) (lf 21475295264) (lf 2007219) (lf 98964972601396)) (node (node (lf 122606218076311) (lf 137999044804634) (lf 122606218076311) (lf 122606218076311)) (lf 118761350267028) (lf 1007707) (lf 125353251962980)) (node (node (lf 3959775243) (lf 1153018271696814102) (lf 3959775243) (lf 3959775243)) (lf 17114587351) (lf 3277089) (lf 9298185920734395400222))) (node (node (node (lf 1206973497100812292) (lf 8486484157588052852788) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 16577454231) (lf 1958115) (lf 3383707)) (node (node (lf 14563877015) (lf 1135033558256894028) (lf 14563877015) (lf 14563877015)) (lf 15503777987) (lf 7852564533) (lf 1035930177802911802)) (node (node (lf 2617548835) (lf 8560081960708442816524) (lf 2617548835) (lf 2617548835)) (lf 122609976631447) (lf 2089087) (lf 1144050653720461432)) (node (node (lf 15906349233) (lf 140750106083354) (lf 15906349233) (lf 15906349233)) (lf 1777825) (lf 3473723) (lf 8486313017503677579310)))) (node (node (node (node (lf 1335431) (lf 8486466139891008454702) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715618958) (lf 103365233836070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 57731273252903) (lf 3342681)) (node (node (lf 3422724115) (lf 102262098198586) (lf 3422724115) (lf 3422724115)) (lf 11585104749883086422042) (lf 8523735143) (lf 1026907585385365534)) (node (node (lf 8043618172539877081226) (lf 9372081014206750490710) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 100344827939107644646129676) (lf 2040055) (lf 138547391594572)) (node (node (lf 15503532199) (lf 1153011674090078222) (lf 15503532199) (lf 15503532199)) (lf 1777817) (lf 3383707) (lf 9150395795362336374814))) (node (node (node (lf 122887) (lf 9298194936729743179822) (lf 122887) (lf 122887)) (node (lf 1532083) (lf 140750240546872) (lf 1532083) (lf 1532083)) (lf 66528037642341) (lf 3359083)) (node (node (lf 12147957909) (lf 1035930176393625658) (lf 12147957909) (lf 12147957909)) (lf 12819325103) (lf 958515) (lf 963865986829303854)) (node (node (lf 18144022454287) (lf 9372081021903331885156) (lf 18144022454287) (lf 18144022454287)) (lf 14698602707) (lf 136905641238713) (lf 1026940570868416602)) (node (node (lf 11342766245) (lf 1153018271562596372) (lf 11342766245) (lf 11342766245)) (lf 68725718605901) (lf 3326229) (lf 8486466131094915432478))) (node (node (node (lf 1384581) (lf 963869282075770932) (lf 1384581) (lf 1384581)) (node (lf 9002857885867424645268) (lf 999907975236386886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 909387) (lf 3449251)) (node (node (lf 2214797335) (lf 1144031961552699468) (lf 2214797335) (lf 2214797335)) (lf 4765294659) (lf 2023603) (lf 981883683739484212)) (node (node (lf 122608365592727) (lf 16845865052) (lf 122608365592727) (lf 122608365592727)) (lf 134154915709076) (lf 2056411) (lf 126452763590758)) (node (node (lf 1400971) (lf 104463671722006) (lf 1400971) (lf 1400971)) (lf 17114587295) (lf 3260709) (lf 9298194927933650157598))) (node (node (node (lf 81604190059559036492267526) (lf 9371927873127721943092) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1107989973884518550) (lf 1859755) (lf 3506559)) (node (node (lf 1269787) (lf 139646433361996) (lf 1269787) (lf 1269787)) (lf 4899528773) (lf 16980549861) (lf 102262098051079)) (node (node (lf 1351717) (lf 104463000633356) (lf 1351717) (lf 1351717)) (lf 135804116066455) (lf 1720444884832075870) (lf 6641611579735509680158)) (node (node (lf 846773498378748044) (lf 1153018272367902752) (lf 846773498378748044) (lf 846773498378748044)) (lf 843875) (lf 3375425) (lf 9371756733043346669614)))) (node (node (node (node (lf 1335443) (lf 9371909855430677545006) (lf 1335443) (lf 1335443)) (node (lf 7583703087) (lf 140750106263600) (lf 7583703087) (lf 7583703087)) (lf 128108608413863) (lf 3473755)) (node (node (lf 10134659219) (lf 8412679170193105797178) (lf 10134659219) (lf 10134659219)) (lf 9224227824150619963546) (lf 1958119) (lf 1116979578067157022)) (node (node (lf 10403094669) (lf 9150621008329054142554) (lf 10403094669) (lf 10403094669)) (lf 1826959) (lf 16577781975) (lf 981902375437156438)) (node (node (lf 8486285992611741450374) (lf 8191183109130111352846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 51133398278171) (lf 3293449) (lf 7896044219945569435678))) (node (node (node (lf 1171591) (lf 1144009971320356910) (lf 1171591) (lf 1171591)) (node (lf 12550824083) (lf 140750643232836) (lf 12550824083) (lf 12550824083)) (lf 136904835915945) (lf 3408241)) (node (node (lf 10256524826167014998022) (lf 1116994970223247418) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140200551866527) (lf 811091) (lf 95665028186119)) (node (node (lf 52229017165839) (lf 9372081023002843512934) (lf 52229017165839) (lf 52229017165839)) (lf 14698569875) (lf 9445854497302812360920) (lf 1117012563281772634)) (node (node (lf 12416524453) (lf 1153049057888632852) (lf 12416524453) (lf 12416524453)) (lf 69825364451415) (lf 3277079) (lf 9371909846634584522782))) (node (node (node (lf 1812045835) (lf 1116991671688069172) (lf 1812045835) (lf 1812045835)) (node (lf 12819308695) (lf 140751984623704) (lf 12819308695) (lf 12819308695)) (lf 1007659) (lf 3375485)) (node (node (lf 3825410069) (lf 1117012562409111628) (lf 3825410069) (lf 3825410069)) (lf 97926681079912863791333380) (lf 1728691) (lf 1116991672695062580)) (node (node (lf 8191210140627843072142) (lf 138003205554264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 48934106488855) (lf 1711436586065756268) (lf 136348368306288)) (node (node (lf 12550758563) (lf 999881586957320214) (lf 12550758563) (lf 12550758563)) (lf 17114587351) (lf 3457327) (lf 1144001175227334686))) (node (node (node (lf 11745222795) (lf 9371972909123995729972) (lf 11745222795) (lf 11745222795)) (lf 8120639513) (lf 7584194661) (lf 783713199668314119)) (node (node (lf 10404224882845061103626) (lf 981902374027870294) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 7047028805) (lf 16443547829) (lf 1135009369000722437)) (node (node (lf 11342749859) (lf 5682272792713718054926) (lf 11342749859) (lf 11342749859)) (lf 9076770979996205891734) (lf 9445881521099733975230) (lf 8412499010814847860766)) (node (node (lf 1062952877562298508) (lf 999903581619077152) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 1859747) (lf 3547567) (lf 8412553062806469427246))))) (node (node (node (node (node (lf 548883) (lf 9371783754641110941742) (lf 548883) (lf 548883)) (node (lf 11142328842871013457958) (lf 1153043561135718432) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 134705812644005) (lf 3457357)) (node (node (lf 3288473615) (lf 1144013269855240244) (lf 3288473615) (lf 3288473615)) (lf 1116994424494424216) (lf 8389501005) (lf 86870478913566)) (node (node (lf 12550627475) (lf 9150621006130030886998) (lf 12550627475) (lf 12550627475)) (lf 1794251) (lf 8121147479) (lf 117656670355532)) (node (node (lf 15369412773) (lf 1153003977508569102) (lf 15369412773) (lf 15369412773)) (lf 1549287205854838808) (lf 17249050873) (lf 9371729702649489375262))) (node (node (node (lf 303109) (lf 9371927869829187059758) (lf 303109) (lf 303109)) (node (lf 11879694504) (lf 1153040263674527792) (lf 11879694504) (lf 11879694504)) (lf 9076870067985174806694) (lf 3318163)) (node (node (lf 12013756563) (lf 9371909862027747311674) (lf 12013756563) (lf 12013756563)) (lf 1548475) (lf 1657386792662171752) (lf 1144001175226662919)) (node (node (lf 12684894349) (lf 1144034160576168026) (lf 12684894349) (lf 12684894349)) (lf 5839151171) (lf 13872496543863466164312) (lf 117656804786262)) (node (node (lf 7046766631) (lf 1153029266276384782) (lf 7046766631) (lf 7046766631)) (lf 104576584825607806998102042) (lf 3162383) (lf 9371783745845017919518))) (node (node (node (lf 335889) (lf 7896044232040197341236) (lf 335889) (lf 335889)) (node (lf 11363716796102272647188) (lf 140752388063326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 136355080077480) (lf 3391859)) (node (node (lf 14429659287) (lf 9372080998813587701818) (lf 14429659287) (lf 14429659287)) (lf 1144019321196232862) (lf 2056437) (lf 1144009971790233646)) (node (node (lf 105014166282395) (lf 137998105280524) (lf 105014166282395) (lf 105014166282395)) (lf 16443449493) (lf 9445854496202495295672) (lf 1144034160575987719)) (node (node (lf 1400875) (lf 8191075027137100775446) (lf 1400875) (lf 1400875)) (lf 1827035) (lf 3178785) (lf 9298140884738121613342))) (node (node (node (lf 11476885643) (lf 9150548929844295155764) (lf 11476885643) (lf 11476885643)) (lf 12819259543) (lf 2056429) (lf 3506557)) (node (node (lf 10268893333) (lf 1117018059967332428) (lf 10268893333) (lf 10268893333)) (lf 56630687883331) (lf 8121131061) (lf 102263641702458)) (node (node (lf 1297054836638023696) (lf 140754334580840) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 119311441748119) (lf 9445872513900345131196) (lf 139647037456496)) (node (node (lf 12685025445) (lf 1153009475872096282) (lf 12685025445) (lf 12685025445)) (lf 2105567) (lf 3359035) (lf 810743595539005486)))) (node (node (node (node (lf 1597573) (lf 1135002771931103278) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651750) (lf 140750106165284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8707908163813707907236) (lf 3211609)) (node (node (lf 1204243) (lf 963872580610654266) (lf 1204243) (lf 1204243)) (lf 1414197357163462682) (lf 7584211047) (lf 981871589111578654)) (node (node (lf 14698373275) (lf 1144031961552912470) (lf 14698373275) (lf 14698373275)) (lf 51132458639373) (lf 17114800375) (lf 9060614220)) (node (node (lf 11342766243) (lf 720654011879129102) (lf 11342766243) (lf 11342766243)) (lf 16711885015) (lf 3416479) (lf 8043591150937750011934))) (node (node (node (lf 1351813) (lf 9298185929530488422446) (lf 1351813) (lf 1351813)) (node (lf 12550840499) (lf 1153049059767681072) (lf 12550840499) (lf 12550840499)) (lf 66528037642343) (lf 3359079)) (node (node (lf 10182836929063844724740) (lf 9371927876426256826426) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16980091061) (lf 974965) (lf 837765197262700590)) (node (node (lf 103364831641740) (lf 9298194966416557129828) (lf 103364831641740) (lf 103364831641740)) (lf 1794259) (lf 141303956300009) (lf 1144031962022789206)) (node (node (lf 3825606697) (lf 140747018567694) (lf 3825606697) (lf 3825606697)) (lf 1126021967331803290) (lf 3178773) (lf 1134993975838081054))) (node (node (node (lf 1253511) (lf 9150422829054728552500) (lf 1253511) (lf 1253511)) (node (lf 9002857885867424759956) (lf 17181425756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 893003) (lf 3375481)) (node (node (lf 7895918115861830975622) (lf 117655261069388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 21475229728) (lf 2056439) (lf 98965106819124)) (node (node (lf 105014032031887) (lf 1130525562596212762) (lf 105014032031887) (lf 105014032031887)) (lf 134154915823764) (lf 1007675) (lf 1135032459349426276)) (node (node (lf 1433771) (lf 8191183113528157863958) (lf 1433771) (lf 1433771)) (lf 14967038111) (lf 3178789) (lf 9371972897029367824414))) (node (node (node (lf 9887797105876965343236) (lf 981883682330198068) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1107989974287270054) (lf 1958091) (lf 3408255)) (node (node (lf 10805780629) (lf 1144040757645852748) (lf 10805780629) (lf 10805780629)) (lf 127008023044291) (lf 16712114405) (lf 1035930177937129530)) (node (node (lf 11208532131) (lf 1153018271025725452) (lf 11208532131) (lf 11208532131)) (lf 118211661586583) (lf 14093884496544902529118) (lf 1144050653854679160)) (node (node (lf 15906250893) (lf 999903581216423962) (lf 15906250893) (lf 15906250893)) (lf 2105505) (lf 3506491) (lf 810743597954924590)))) (node (node (node (node (lf 1597575) (lf 963865985285799982) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 140750106181670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 108203214782563847118798918) (lf 3359067)) (node (node (lf 5570207763) (lf 1116994970222952506) (lf 5570207763) (lf 5570207763)) (lf 105016045559963) (lf 7449927727) (lf 1035914784640122910)) (node (node (lf 10805797013) (lf 1026940569324912730) (lf 10805797013) (lf 10805797013)) (lf 1663119) (lf 17114783975) (lf 138547525812300)) (node (node (lf 11745419427) (lf 1153012773601722382) (lf 11745419427) (lf 11745419427)) (lf 16711884953) (lf 3211529) (lf 9297969747952281223198))) (node (node (node (lf 188423) (lf 9371981913024715604014) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 1153030368606601272) (lf 1466531) (lf 1466531)) (lf 66528037642313) (lf 3457387)) (node (node (lf 1253525) (lf 9150620990736868098106) (lf 1253525) (lf 1253525)) (lf 12819325087) (lf 974947) (lf 981880385204600878)) (node (node (lf 52229017165851) (lf 1117019159479058534) (lf 52229017165851) (lf 52229017165851)) (lf 14430134467) (lf 136905641107641) (lf 1035947769988956250)) (node (node (lf 12416524455) (lf 140750106034196) (lf 12416524455) (lf 12416524455)) (lf 191321265094732) (lf 3162391) (lf 963857189192777758))) (node (node (node (lf 1384601) (lf 981883680853688372) (lf 1384601) (lf 1384601)) (node (lf 12819308723) (lf 140750776664134) (lf 12819308723) (lf 12819308723)) (lf 909355) (lf 3473785)) (node (node (lf 3825410071) (lf 1026940568519524428) (lf 3825410071) (lf 3825410071)) (lf 13356277955) (lf 2056403) (lf 981883683873701940)) (node (node (lf 8191075032088930599054) (lf 17181925564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1761367) (lf 2056379) (lf 1117019160485757030)) (node (node (lf 11745452195) (lf 140750240268310) (lf 11745452195) (lf 11745452195)) (lf 14967070935) (lf 3162407) (lf 9371981904228622581790))) (node (node (node (lf 9961376916589078724614) (lf 1026919678603984948) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 1515577) (lf 1663147) (lf 3539327)) (node (node (lf 32437673615379) (lf 1135043453861691468) (lf 32437673615379) (lf 32437673615379)) (lf 5973286983) (lf 2072821) (lf 102263641997370)) (node (node (lf 10773132748219717271556) (lf 140746884349964) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 9076798002144061571270) (lf 141304358756543) (lf 6862972508620426952734)) (node (node (lf 1062952877965000868) (lf 8191183119025716002848) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 1876195) (lf 3408193) (lf 837765193303277614)))) (node (node (node (node (lf 1597587) (lf 8486484154289517969454) (lf 1597587) (lf 1597587)) (node (lf 7583703081) (lf 999903582692818992) (lf 7583703081) (lf 7583703081)) (lf 9076870068535266394310) (lf 3490139)) (node (node (lf 10403094675) (lf 8486466146488078221370) (lf 10403094675) (lf 10403094675)) (lf 9224218816401005428890) (lf 16040911023) (lf 1134993976442454046)) (node (node (lf 12684845205) (lf 9298194960918998990938) (lf 12684845205) (lf 12684845205)) (lf 1958031) (lf 2023655) (lf 981902375571374166)) (node (node (lf 1384489) (lf 1153022669206519822) (lf 1384489) (lf 1384489)) (lf 104576584825608357357961290) (lf 3178765) (lf 8486340030305348829214))) (node (node (node (lf 1237127) (lf 9298276001523035996206) (lf 1237127) (lf 1237127)) (node (lf 1482805) (lf 140750777450566) (lf 1482805) (lf 1482805)) (lf 136904835899561) (lf 3441009)) (node (node (lf 84023517438318590189256710) (lf 1135009369001164858) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226783) (lf 811059) (lf 1116988374025961518)) (node (node (lf 17044242358287) (lf 1135043453861691504) (lf 17044242358287) (lf 17044242358287)) (lf 14564352197) (lf 9445854497302812360888) (lf 1135026961187028997)) (node (node (lf 15637749925) (lf 5903651740395191353366) (lf 15637749925) (lf 15637749925)) (lf 52232909938719) (lf 3326231) (lf 8412697169198452523038))) (node (node (node (lf 1812062219) (lf 1135006070465986612) (lf 1812062219) (lf 1812062219)) (node (lf 16577454265) (lf 1153043564893814872) (lf 16577454265) (lf 16577454265)) (lf 614443) (lf 3391869)) (node (node (lf 5972893717) (lf 1135026961187029068) (lf 5972893717) (lf 5972893717)) (lf 11953940559313576148996) (lf 9224480056518695862450) (lf 1135006071070359604)) (node (node (lf 8191210140077751713934) (lf 17180680284) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 52232641372183) (lf 1711436586065756252) (lf 136348502524016)) (node (node (lf 12550758539) (lf 140747555438614) (lf 12550758539) (lf 12550758539)) (lf 14967038111) (lf 3309873) (lf 9298275992726942973982))) (node (node (node (lf 11745353871) (lf 9150620987438333214772) (lf 11745353871) (lf 11745353871)) (lf 12416622761) (lf 8389533805) (lf 783713205641134110)) (node (node (lf 10404368998033136959498) (lf 9150566962934502342742) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 7047159881) (lf 2007221) (lf 1135009369605242938)) (node (node (lf 12148056227) (lf 5903633721598635327502) (lf 12148056227) (lf 12148056227)) (lf 9076798002144061472918) (lf 9445881521099197104318) (lf 8486285987109820284958)) (node (node (lf 1062952877964951692) (lf 140750240350240) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 1876069) (lf 3195205) (lf 8486340039101441851438))))))
set_option maxRecDepth 524288 in
private def p18798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119c1e383aa86030c0443883d9060221c423484671681163e234846707550f5e555865c841f12a410c820e86030c04427846708c60f5c24688890ab6197433685e70c2e159c3ca83d50586299a2b3c54f01f229d4147845f1565156e2a7847b0ab613a4245887887af160c58943018ace0c044448871166e11ac521857708ce0f5c07a8b0c87af0c044388a4307ba219c19284690ace22242a48acd08f6118c1d086170cda0f5a2b3c29d1116160c59643d78cba2c8a180c567053a0f64445429d853a18642c7866f0c2e165432e8a7d11122b34546429d94fa22242a58567159a217414e8a7f08aa0c041eb8871073e12e42b943d7853a29f44448567159a0f5c59e886686030ed41e38870853b2174180829d08d229f44448acd0aae2bd45368870860329f44448acd01ea29bc1804a938a1212542b74a6f94fa2bbc444429d854e0a72180cb21156a2c2a14ec29d01ea29f44448a6f0fe207642a58acd0aae1b7436d8107021e042c4388b0906022cdc1d143018602129423c4a7d855629bc3f881d90aae29f45494a9d885612a253eca6f16550a7653787f103b2155c15a829c94df0a9c5378b210aae2a7453e8a6f01ea1264566854b156a15d253eca7d16272cdc4444a7d891a155c59b8a71111129be2ab8a7c94d7155c535829f14de08ec11e8b12966306d40264a6b8aae11dc0ee81df14d529fe2a58b308acf2d2c2b384710aae29fa5a5cacd14862d2c14b8a5096972b345218a468acf159c15a8acd148629422b3c7f11696222c24c8a9f10e215342b3888916622b345a7caf510b92d361928362964f0e345934b4b9486155c5a4c51b0af12d1e26a8298968b12442b745678556159a5a1c63708c1159e521856696830cbc1d54a9f821e2a7a59fc5190af12cf62a4850b0ae5290e5218871021e290c54f88708cbf163c32f4a9f8aae2a7a59dc23515d12a062ab8a8095eb1534181848715e9290e1538a429673040c14d4a438aae290c54eca9d1111290e59a8acd0b0622245218b37876a217259ac5590b112cce3368616961715341d183a108aa2c2a598cacd0ae92cbe1788a68965b0aac2b3c5570acd2a7627b8a9c96570ad43f84a7d83a629f2594c65f0cc217da55ac5490cd619bc2ca858f0cba186455a4b27865a0dea592c10315b30adc2ab8b0c8537155c11a82b705352b46198833300412b360e98b25159a0c1c4384acd95b22c9c4338ad111160eec2ab8acc964b2b64593886715a2222c1dd8557164a21c4566c3bf0f2a0af42c084d515992c961dd855716522b64568888b0776155c2698b2495b32b4456c4b29821e0eca593cad1111614641dd855709422c9615c85809647156c2748abd10f12c0629080cd04e92b465808557046a0a84568879507822c86087887095a3155c5808ad086ff18ec256437986fe134c1bc4b0196422c02182c309060a0082590c1030f2a0f0454c8870963f152c2ad8b1d95ce2c6e2a58509092a15c220dc3f508352c062ab8b0107760f041e1887114f6219a58cc3f9093a0bc428e8426962f0b042bd46358b2a18d4230461f88c2197433686348b23164430f4b158cc21862589c30d06160082588c2a909ea122c2ab856a95532aa430c4b0f8c6219c2586c23505412c2e25c856e96130fec1fe8020960f152c2ba46078c86181a582c4a91607197c330863c96030adc3ca4aff94e618ea57ec32d06f92bee57b8af9891a222257bc3030a962bd6337858f0c3219ac2ca865d076a156c259839e95e71244578c54b0ae12bbe087885d076a21c2576c3f709ea12242064aeb856e074c11a855715992af61fb848b15792ba629080cd04e12b9e2ee866a95cb19ac571c5950cba1572570c509032a21fa318c6550c612b7e0e4820695bb121c42e4adb871a0dda56cc4a111152b5e23f8ad58a9215722b7c54b0add2b4e27b856495a308d45664acf839208741034acd82060a82565c6170bbb19b432e42558c8617720dac6390b3505be01781b502de0622126c24d099a0952564c5b1158f196c2e44ac5845e0a62561c521019d29a628f8a689583135426e8376957f13fc1274abd8aae074c23c4abb808206dc02c4ab9808601622e8c65b0ba1180e32c8602956f05a41ea83f0956b0e841d184b3089e158a559c4c107492ac655785630cba16542f38645051a116c2614aaf88961144261828d0c9219542f54a99865e15541e38a98955b12941904aab8cda179a554c58f0cdd057e066815e954f03341bd43db8aaa0f6a552c4f7091a2a8e2a882b30ad50f6e08283db153d102e1fb840a9543148426f4a9f865e0eb22fdc0b90255164e2c985fa852b03e414a4a9d891a15aa54dc56108a20a3219ac555066a0f5c54cc30707552a5e2ab81d3053d2a562ab8a93846a0a62546c54b152517a62a58a8d0b2a197454485e90b1e19bc549c5730aea12bc224855c95130a3c25a8a88952319bc547c6610bd12a362a585e70cd60a3c25d8572951708ac1464567891a13dc2b34a89852211442ae4a878a96185c30c85950b1e1974337855b089215ba542c1d305392a0e2ab80f51503074c53fc2a714fb08d414f4a7b860e0cd41d94a7989c6121c2ae4a7789ce09e42954a758a9a03e41484a738cda19aa538c4f70ad529be1d884dd053d29b619783b094d70ec419d833d004129a61fc849f0336109a533c51b0b01) (ReplayFast.packedGroup 6 0x15ba5b3ca73073e11542b74a37946e0d744e84b658706149a5b1cae715a92d861158b5e86c704cc1b14b5f95aa2d761eb828e96b70cb41a54b59962a0e7a313c6270c9d2d5e323866e96ab01940404b538cbe19425a5c4e5085a14a214cc1d905312d2655883a28be317c430c4b4384560a3a59fc30716812c86279824e962f13ec2054ad3890e158a561c4e3156b121c1da8aa715632b2c2b14aaf89422b0a553c325076a2a6e181839e951312841e88578950b143c336c4a10af1198623283608cb70b5c179462b8a9218aa233c54f08cd19662a48ab08cab152454d435594de0d52226c44d155d194e2a48a88852b153c14a464d87ea2d2a325c521154d19162aa8b208c87154c58b45dd8a9e1772320c037150918e61fa8ad28c5f070455a43a18a960e82148c54f0521100e1f98402882f0fd420b4179804e05e20bdc02702f505de013817685bb00a416e42db80520b6a16fc02905bd01b6011806c80df008c0374071804601c2060c037018102fe01b80be817b00dc05e40af804a02ba03ac03500e901de01a8076831b00e40c640b1804a02c2056c02501590ba601d82e88ae7152c2b9441987ea1062314c6610c51165e33685968c4f19b431745d58c7217522d6c6390b59181631c86048b7719342dd46258c862d0a30ac6430c81180632a86528bcb19542f245f38be618922ffc5f30c0117f62f986148bbf189c2ef45d98c4e17622ebc65b0bfd170632d85c08673196419c459d8cb2175a261c64b0985165e32284c2809b1674026458d8b2e0132004c58d001117c62f885fd0cee15ba30cc3c101f20a3c260854b0522117c25d84570ade19bc3308619074d0a362a7828c851f153c14742938a9e0a4a2b1c5490ac515862a4856094f3152453c43a38a9a0e8a1d3c54d074d0e7e2a6839e874b15341d2440587e6101223dc55708f52b0e2a98b3e94e300fc56145518aa229c253dc55514f52b162ab8ac4833b01040ce42f380860bca2bec5530af915ee2a9857a8aff154c2bf45798aa615e22c0c5530b01299e2a98a66875f15541d743ad8aaa0eb2150c55705410ece2aa83b2875715541d543b18aaa0ec25a0c555168105ce1fe8172884f0fe421340cf807e033a040c03d010110361fb840c88230fdc208442587f21092211c3f9084510861fc8420883f0fe420f4189805e0622171c03105c50a662ab8298853f155c14f440f87ee103a209c3f7082515ae2a8856a8ad315442b445658aa2159258ec5491691162e0178b1c8673162c0044337866e0ce40104b5193f228c41648a1c9697125420c4b01846a0adc5804b498a9a152c4964b4780860de2595c5090a162422553c3cf154d0a0e14282828a8f144c278838f0a8115162a284c50a8d01ee184807b00d52c8e07680eb0a812c86278832f09bd0a0e1418058963b014400a81889627145414280c304e1179e2a485e68abb15242ae4a8b805a00c45454b0d89d2120c56a4a8b87260d32536c02b005e07f22afc5490abd17760e48a8a83c3078423c43a1864a0ef41d0455d8aba17745364ae3877a15ba2f3cae30bcd2c2e334859305952bee2a48b1d0ab92be6115824295ef13cc016802f045a0a041284aef955617d2572c32f06a52b861c783768c5b190c31645a7806a19642d3807695a7125420b45998c9a1664026462b89d2120c1f9825102ea18ac20246118c9a18441c54acd81d60162563c60d0b6f19642db4ab581e20162323c6610c8e130a2cdc59b0099182e0b3860b0b75183e30785b18cb616c2559c04d00da174c2cb462b8c561954331855c950b024405f4a7f872e01622d0cac70b4129be01f804104e91d4e27686498caa192426145e38cc2178a335c5c70c6f19642d346178c22182e32685ca8ba7196c2d045d1809a05e42e885968b37166c05686390b65165617b858f871606d602681b50c2515d632685d28ae31d443a980588ab703cc02c44678522119c1d3435584ea09bc05080eb019d0d361a684cb06a911ee1538a8488cf17c42fe8620878b155456943018aa22b4a14ec29d078a0a9c427429d878a213c14e888b060211ac233846305722d1c2bd44658caa182a1e2c3c515f111862fe85f0878b11841dd885d0a9e0f1444584650ab61974336861707b221c41f083030f2a03e41d14465876a0f2443843c588c20eec245887909d2220c2a7847b09220f14572856e878b220c2488461077621742a7847b0a16219c2ba8af7078a21c2230c85d0a9e29bc44585950ab61974336866b08c211942c7887088cb220c2488b07077a219c232857088c3220c537888b10ba16542ad865d0cda185c33286430c6e1244245887907e6153c23d8323065e21c41818461074a0e7c14583bd14fe11944334595876a1654197887088cb142443f850108ca118c1788ab315c2109a559c48b08ca118c1788447083d29fe4418a6f111612442a78571091621e427483f310ba153c33586710cda195432e86490ab6130c19185948c67190c3194a6f8602119c2318b488b2b11a423383b5075621c2180c88310ba29bc335866d0cba0c04445859510e20a74427848d11120ed42ad4a6f8602222c53783bb0b2a21c41de886707821e5458d887f05e2033453ec3eb06f129be180888b0922152c2ba885d0602222c2ca887108f62bea536c66b0bce290e2a5857109760a322cac32f08d2)) (q (ReplayFast.packedGroup 6 0x30ee1618c3a8447145c1114b7589fa2dd2644c4a500fe085a643c21d15dd321609c813b13392a5610e8b0b17e508ce15c8a94846308cc1184c1589ce3052577caef0bb9320e23086690abd2f76555828c8b4b2aa42b74599889211445e9455b8382156a211c49f0845104627d8410881b0d0c1a484de85bb00dc06c859880e3069c2008bdc809713bc20640478096011c03885a505b914961c88378871710240c440e581ca14941c54c8188e211dc1904c7f848202c263ec03100b2005c171406983860162033c06900ce11e2118c2310041178611585dd0bc2091263dc48706060ed41884c7981d201625b8c55716e131de13c8b0d16a62d2a63acb03095931ce10e84a8842b18dc2db8077000602f2106c21508e20832622c43b17d9184e33b8b06853308d414c4271899a09c2301c09118890e260698be481532cc43098388814f02a4053406f80b6020c03745cd82da06320ffcb310b9a059a0fac1f508d607fa174c60305d118162de860505d1101e27f840698e3036c09d8c668c170354099860b017d31be0e2805887630cbc1d84c4581a63112636c469064131ae02d808300ed028e05180ce98d3099c13684de988b02b42d785b71889319e0488c468293052462a4c6584be095c26f42db8ba6175c16d4c63865e0eb2354c6a90d4a0162630c1c5050d317e1a0834717bd0b6e18782db000a01ba006c00d0026016262bc00b002201620a6c14d18ad3176187806e98b7144c28882f2987b04ec61e465b8cb6316624e842097b7036c5ed4c5786d23152101c40905c501d609f820300e92f2609f8bc88b3700942cd4c5581da2ea2629c317063e11e2628c4a10b012abe2718ad48ad70f7455742af855e15aa30bc1670c2e0e1a203c40702dd313e0768369019d06b601380d9006e0bfc0d64c4d81aa0264099860b0179183e06f80ad0c1e0e1a625c36d014a033a0bdc1a102da05ea624c32d071e13c41a84c4782ce2b240564aa3891a13245514c45812202f2475c42b11d5310e044806d80ba01b2620c20b044d1686044805d0b412ffe5ff85c8958f02fc5638386987f020c59845a180da16840b345e19556178261ec0d5017d04363108461051d04260868109004130ee25083e114cd30e6248850315e12e2627e8b8886eb00dc1ba8986836b06d41c343758072265c13589a486df0dbc1ba84de986f266c164899e84d329c4134440389ca100a61ac325074d30ce15c8a668b8b16b42e24b9f865a2e7a618cb630add30be07480ce985b2b2c1d24c2b8ac62d4c2934c29882e149c172838306ed309e3328c258c2a129a611c2f10a3a0dda571c50b15c5308628a8ba0983f122c0fd4c1d886a149a5d0c5571741170e0e881d50b85306e1ef80cd06f1306657884570519305e29486010c7d305613c8af88517116c1458646982709e411586470ca214a2608c3c90af1303e07c8b4295df2bbc1654c0d8aa6146c605c22d09bd30262c183008c5318a431e4bcf979e19c2603c435080a30142944403886a100a602c6290ca1300e269854295ff2bfc2b74b8989162e220bbc24102ed028e05280a309bd0dae076836b019d2e362218b8d088d17fe0c085df89161032111c49b0b01013602685df044516962ff85a49803146c161857c80af015c1134bff8ba601b25fec2270382070c2a24bfb898a134c1a74bf98a3619b25fbc0df17b52fd628d857c8beb2aac2fa82cc8ba3009c218842b0ba1169e02f85a6960b11fc5824bf388fe2fc62758ad497df08b45e84bed8a3e127c0cd842097d718542fc456b891a13e627c856a97d3071429d8446814f029c26f4be7893a147c2104be5812202b20b8c17103112f8e204844697c317540bc4bdf84c6096426f426984d2137a5eec16d02f12f6e04980ac97b319042dc85b10159173e2ce85ce8b8708cc01045bb813203fc05f85bb0b85290e5398aab14852f5e2a78bd50c4a17b43398a4297ab12dc25f8bd395e22ee6548828c960b2c142b14305860a2ee25e8c51504dd16ae2d585bb017d2f3e3008528950f0ef45434bcd89760a325e5c09901792f2602f8076978f073c1084bc58a3e109a5e1c33706f52f062848b1b161e18e25dfc4d509ba0dea104c1c904112ef63008670977705b40bb4aa18aae08d45504bb3846a2eca057c0af0b6216e25dcc49d08f12ede24c856e835b06b45984bb5846a0ae45d18ba497670ad40ec82a09763140c2b94baf8a1615ca5d6c19b04e92eae2438560975302840674b2185022c8233ac6750cce2c1c2b98449095e158a5d3c1c914e92e9628d82b90af52e8e23882a0974308d426f4b9f89fe137a5cec49d0a3a0bc420f4b9b88be0a4a5ccc499160d2c861168b208c87146c2518642972f072414a43a387460a4a5cac1cf04252e4e04480709723061c1294b8f81722afa030c06100412e3628884269717061c1264ab1890e2ac25c4c18708190e8e22f83a2970f10a42104b8589d6157a5c1c5970cb92e0623b81fa96ff114c2b74b7d89fe02e41a74b7b869e0d3427d82e296f3117c1d34b77865a0d3a127c22f049d2a5e1538a9696eb061c5b9c48b082529ae0878a6a96e308bc26f4b6f8b2219d42b94a878a06138c5434ac583a62b125b6c1dd03be2b4256dc51d05e20cb456d43c5968211a41e24b6b8a2e126c2bc4a87950e0e7c22784550ac62b9c2b74b698892) (q (ReplayFast.packedGroup 6 0xf2c44f8ca507a222ea6a1cd43077622c43cf83b5154e0e7c44f84b9079a328c45d46ed9a561bb445c4d47890e35161da85609a8711541e583d1113e2b8c45d45fb855a17ea377c6ef17f222ea377c6ef11532a644544d41936204e44f046ef91621e7c1e08d2b11721bbc5304d3b885234ea604c48d181134fe13c84e70a5134f61838d289a7709dc69cc5150a8522c655288b9116230ec45d4c0187aa300269bc3bd156922c6699889f0a162a6445483bd11262bd45a288b48ddb1bb4377c3b511251bb658688b10dda1bbc2af84eb03fa212a69acaa5117134ce1c6832d0c9534c6196838f06f534be2c1857908c630222a8cbbd15c50aa615485509a5b02e464cc4ff04a518961df8ab48b870a9405c824f89fe093a17dc2fb18f507f615680b916ea07f427e82e10b8511061818624810f0fdc2204075810e01d223ac3cb15b5106e284841a822311d40884c11846e3262602c583182108c60b483cf1a1107f624582ad01722dd40c381fd09fa0b840398230969710b46028b4a8aa312342a84ced81b6166a608c3c91a5a159467684c508de3042696c3c908c611a460884d3075534ae2468300891312243054d2980fe2ab2693c48f094d347602f8d1c9a4b1f5421787da9a4704140ab4d2183920a325aecb5d0abd341e28e8d069a2b0bfc0da4c05980a34525c5c0b91715347e16b82e297372a3c58a8b9a9a3b04fc2dd4d1b8922129a563c0d9158d2e6e5cd83a69a2f0fcc2428d169a330b8c1a94d178a9e12640e48624983b139460e4d1589ca12142024d13855a1fca646c61915223232688c3c31201343e196838d16f9343623086770bde164419283bd0ade342e22a83a69a130e341f84c23871a308a683c2f107013416080807902b5307e0e98c1e9a0716645b14d018392158a676cd010ac90ece1ec8307076633b22b1c28d07ae158a680c4cb0755105e217841699ff140c5a24aa995522b8a4b2c49115c511061fc844112c9107e28f841e99fb08ac123436387860d8a5e9c49903922f4a27cc2b109f133ee07c854f172e186c22cc5eb08b20e9a330c07f02b911c6330867083f711c40fd4c1994e62aac60c441b892a106a5c1c22b17062fc2031c12b025e018c08a4cf9846a33de0878a968cb708dc32d4cf58a0633c2679c02f005a094a64dc0e71935057e15f815e88b7152c22d46478a9e2a3c3234b6f877a2dbc1d04cf189322bc2677c491098711fc5b1445b88a6130c32484610ce23062229c45b08a5320e64185dc99db0f643364c5184f22a52533c2790bc115ee28d857a8c8f336432342c38586299a1f0c4a118650b1616283e118a108ce0e982329967087465945f584f217d42ee4ceb98761e02674cc3b0f25339610e8ce499cf09e46434ce5892612b2305c031005e104a268c51906ed044e0c0860a8223134411a82b715b2044c53781111611338e0468ce1836207fa054c2ff0151337e15f820e883f127420f4cdd8462137a66dc0e30b41336622d84bf051913ce28a84f30502150a601c4cb1805335e26684d50a8533562518820884f01040218426841308742498291041204d41674cd38b7203f62e080fc99a30c0c1894ccf89461fc2666c48f085e141420c466b80ee19ac0b34ac99592059a665c42f0a0a14a25c3c7f9173a1ffa2ecc3f5170d00262ec8008999308dc3054cc7860e0ec25d6c2bf17590a460e48290998b0f3c06681588cb708e401044258cb6109264bc4a5060e0f1c08481d7192d330e5f6892099830e9422f8290997f147c0cd8272997b0afc653445988b219225c3c50d0c91081e12a8615040e12a40c58b869977126c28b84208c37153c30d86210c92118422d8292997303e4233412d80e604b2642c3d118a12e46234847703f9280e017802b03e9128e25182c114cd273e00f8114814f029c08a44fd89fa2e424e2c7db043a1e124c7c98f138a05145014981990a273c09e8980958b0a8c56242d18bf20b4265bc93f126210b449c4cb5886a24ea1d9c4d30765301e289837a8c5311f4603440388fa10d42018629095132ce24984a8996314442104299856a0a62657c7e104f21e62656c04305de00820cec23515d22c040db819c995710ac49e4bad8a3e2eb264bcc97075532a6282848f085e10643138528994f0f4c03f815a994b0f0c59e42bb83b20aec1504ca3878215ca650c3c1160d2d665718325077a2d643374c9f81d6033a64ec2770a51326e04e80ce8c17075c0cb8172875f2c3432e8aab14e613a42418b5f052212ec22b8af0867b124c3054109867604241d683af067a0c340104c99833205ca19dc33b06160eaa64bc4db08f132560818c93845e2a5a0fbc1d303ed324621a8bcf1871323e5d284710465083e24f8bed033610a41074bdd8cba115c5ee4c8d878203e4583857308ae115425c8466953b087454e4c73846a0a7a5a4c303076a2d2260bcc1709512d8e5b18af098cf2fc41eb85dc8ba310cc2e8430587f20c1230bc0e30c2d311e06a8c6697ab036c623460b88fe31ca22ec0990c150b6e04482da80eb017c03a428b88ba0a2a229c45317a917c61e085f081cb0bfc0724c7f81ba31fa63cc03f18f1322e06d80ac82ef06ac0bb4b4b8a0a2d2a1c5c1bf07152f8e0df8be2977706845dd440388fa100a5f7c28117dd1936284864c8c83034c32046398a1218e21bac03506e9) (ReplayFast.packedGroup 6 0x104c0cd846b1911084e39083bd0e65083603f84a5057e084c1068477033619aa34ac707077a1c22305c2bf001e0eec69e82f30336073c6444271870201fc15f830700b20eec066815f02ba1484066802d0062046c344832d18920d4c14382708a5b2d4c296415982d20562222c76508561d62207c00f005e00c433584690c16103c277844489eb2d941a8438187020eec59f446f805a00c4237448989ea1222158c2b10d111a3e159872e89ef08ac6814381860e01641dd84a307021d1434783c30e3a2cbc39b8509092a13dc3a08af10cde197c34a873d15ee1b545f987388d2b29e438444f7805a13da344c4ff045a33ca1c0c381060e01641dd84a30d4a0f043448b2f0d2a1a5a397c1cf091a29b234ac02d00620e3427b83510d3e13ec58186948d4b00b401883bb09461a941df872f08df0e341a64381801a0e0419680ce87030c1c02c84d30776128c1c0846f0d1e0f0c196871c88df0c1c02c83bb09460f04593868887031a943a283bf065a1cba183c3bb094600fc01e804316762ab4183846f0e920afc35483bf07021cc2237c041007a11dc23782169677010c020803d007e0eec2528aad060e320410b82bf07022cec1e183c10e3d2cee34583bd0d251a26354868f077a1a2201ac023006a30fa478c341068e137a1fec51b15110186059802b07fa0fec030460592b60b644784045808a0124302420b82a6082c04046058c0a02fa587c2f916612c2e0998ac696030d740da45a78b4e171a563c099158d256e580895a8b770e6c1af85ba9607120c2748afa96030fdc1fd82e292b723c41f5895a95b300fc021837c80c300f40304ad381aa059a550c3f907f60bca036c5d300d92a1e045806c950b10b421582a8928312a45818ad6927f3524371493784f22bba491c5d31725242e5858b0c8a1b32ac49a44198a1a1062478c4db09920d2a45ec3910a8515f61fb88bc89ef0cb41c684f7069d0aee1e6857c833b0aec0ce48bd865a13ec550441b95262c3c20d4645865a191215dc053005a00c458082b7167606dc64a8c49050d067615b8521046a29bc08182bb0339220e1c7853c90730c9454345a5890e138c2178c2715a515962d283e3008600f427b83eb0aca118c63645a58e020f8c01e803f0dce169438283eb1072349c53089b113c204e41da868507b61baa41cca990dd60ef441c45a58e02145c17d86f70dce0f8c021803d07061f641f586eb150a0ed437d84e30b4920e61c686e887030cb429083808fb30c1c5dc45178936145c213466b85e634a20efc47f1a6a2aba0eec21d17d633920cec0cd07be0adc56c81dd03be067419b8d068c8b13c455046198a2a19122c0c05b0cd515de19285d88677142c686861885530aa445e85770b021f6419d8c8d12450aa6154893f0aee0cec49185810fb20f0449b8af511e115de4a08577117a1d7e15c8cdc8aef25042c087d90a36337416088390aee2a222c0c581187625023aec499047519662858d0c8b032a9449f8aeb117a2f742c0888309d608ac22d850b1a66242a2c0c56d154a162449f82ad148a0cec6858922878b0ed4569433b878e0cec1ed87d88677318c1e2893f0676250408788bd01ea19642f443c58b020f1232cc3c30cb1160663180f507b61f6419d810f117a160432cc335121516064a083c30a1615cc3378a8f0b122d0c157888286770f2419d8b9b18c603d41978c05127e23c4243846f07921d7c3ae851b0b02196444184eb15aa19745558b43057222f25cdc3c9168115de3af875d0aee160c49f8b9b12460cbc19d83ab11e219642438c6711052e6e5d384610cd22e6c685c3b511e1337628d8c8497372e6c2b04cd1865e029a5dcc4a106412e6e24388f0926f2c1c2b98b1b0932142c49b8839165e242a584c3bd064a34345cd82930cde115c2b7464d96362c3c326465989fe1554239830d19b915e626983a90af1187e1f984830c3e2c322f3c5e7052512f625e84b1096e12fc32c455d890e0ed4668423b8aba08ec25a8bb884772bc4257855c83bb08ec0ee82a0958b274c09c89a084a729cc5998325077a342c571417f9926042c0838b0905462b1411784ff0aae170c05c825302fe2b446324bdd898212e425985998b32340c5ee8ad49a9313fc017802d04a12fae5f582ce9a870c9407c83a6985314146144401944610045054d358cba29cc61c4d2787d60fb45034b6796662d9a5dec50319fe2ef460e4ccd97da206a573cae7160d2f36583857308ae2f32057c09101a602ba615c491160d2f3e3ff8ad2954f0efc55349338856349a45dc29107ae2aba45cc1bf088d22de01d803908351696282847f085e30aa1d0c3bd0b4a0e8245ac2bd07aa15f2458c503179e33fa454c6650c2a0cf244fc63f0c623332449c42f085624ca425c39309e21502053c30707b20eaa033c067014d1ffe5818ce48f3f019408a46ef816e0d3217dc2fb1a691bb613c82ca85f722a445a86ed11621e7c17d83bb07820efc45d889f0b0a22dc687884b04f22a5425187fe85f71bb437788bb0b0a22dc27188b90cde352433286630cba181c2f28b331126350c56183b50606227c1cf838d1a1e13041958a5b10960bec13c860f0489352645b88b508fe2aba45cc8b508fe197c55746ef916a22c43cf84910dde3282376c6ed11511bbe57a88928ddb22c43cf8d2b11721bbc376865d14e6)))) (q (q (ReplayFast.packedGroup 6 0x2b4a30fc5490c3d18a62858b088743142c1d0456788fa18a2272c4eb15f10c26272856680d70c240354355856a0d522e6c1a10b990aee28c82ba87b30f643ec464f89fe2dc2315c4ff18190d8e28583628c53123c54e460b89fe18aa2fcc4eb190515c627286288acf140c6484551989609a2295c65f151e08ac5f884510519149e285859884df09d413780a5193d13d64ef89af02722812266c32d071e0ac2255c043007e144c1c78afc8913038c070852a88df0554067425189fe0942235c0eb18962f7a208c22d0821111e0058c6e88270d7c22e44118a422e7a05fc133017d0b7e16a82f505bd103e09e8166880709e40584401865a144c57043818a06142448e42b189e20d3a151caa51085084e28984f1110507764ff82c91469020606c80be80d7076c03e806a80ab17bc23085910cd20e94227856080a72ccc55585668063002c01f8acc801711ac005402d91522fca015c4eb1a01002e005802d0eca0ac41098055044e00b415886c700621dc45f9865d15561774207870280170ac4005802b05661afa015c1dd043a00aa017c47f18cd002e10985230056077410c80310562014c02a821d04f20a1c3618bf30cba19a45558593081e1aac1158c3b0562002c040867b059a0a3c09b813507a22672015c1dd043200ac01781f50546084c018876105621aec63384870e190a8e15386f283bb30ec01882a30ec20ac43618055044e084c029800b01021a7c1e882b3050e1da438a8279090228644cc813d03b90a8e15182b38a1e161454442a384260ac425082a305521aec13c8aef0de60f4461942a384260ac45f986690b260a8c37686be8547084c5f9865d1556177454a821304f21d7c37c4213805a1b8c61d8681005a1b8c1e886cd0546084c33642a388de1b4401886df005a1b8c2c286db15321b541df8ac2842700b428d86e282bb0c941d240319516122401682b10056015469585830d8e1d443b68765044e111c249821d086a100c514896d061e1c62016c2b100aa089c159802d056200bc02a8031044e12ac505403184261d8410e8410805b084c3b08411043a12ac1098761056200b4017803100aa0a8c11389b515ee1b7c12082cb02ba17e43a7861508fa10041c042a389561334109876900a6015450184130dfe0a8c36f828704f2286a266c2b100aa089a255c56d15161622242c22b17a5104e281841104262f4c11582ad0dbd10461588213154a1b0a159c2b314050d4623f8476842700b4018834d0706121410984ab06a21a5454584cd092200bc38884e308262ef421484110e15084e54c84fb09e21384266802d00620d34237838315ae1334331865d0c0229cc27a8503183a084c67f44f5899a12443948ae30e791216266848509ea138456b44f5890a133423f8491095613d42228ad709c62a2c39e44f589560d446a2871c890b2a2c2428a9909e91216545852709f613342488445005a00c41a6846f07061ca424287208a4f2a2c32e8a73099a12441588351095613d422286b119ea1ca227ac65d14e60ac435b8cf50e791336266846f0e49133615886bb09321c342228a990e7111de0e4875c88d70ab4344440f854e280a1c0c49109510576017803102b90dae28a8bed14d2066c29d827317a20afc1b542b195160ac21a8c02d00620cb41c6835085631a3c235840f056215b402a8477070216242238527099a0ed441c84f48a4f00ac0188a5312f20c3c53144f589ea10b421a8755173a1c9227ac74d0e4210bc23a874a870300bc018838088ef1a3c23582b1153211dc39c44cd8e9e10d43b044ab805a00c45724485886a12442428503183a309432b446b88d61a3c3b4446b88de1ca420782b1055212442228a990e79111618183b516b1103e38882b1005e00c4207870b0912104427d871508521c3427184910827140c0168031069a11bc1a983830e0e0cbc29385510e11103e1588503081e0e0c1c684130c9e30743864413856229cc54c86950ae5103e016803106990d560ec8bb3046a2cbc0cd851f19120d521c0c4fb16e50ac6179871905e61d9402a8a8b07021224223876d081e0ac45f68759091e104c3a884e5090200ac01781cf091a07e410c8279182d0ac617986e305620e02209c2f315161db42828bed0eb10e06179802d00620e0437184ff08262b943a2441387020bcc3b28a8b0eda1dc4271840f00a6015418183b5078a198c32e86011666104c25c800f073d104e37184ff005a00c42938529070609dc1a884dd127d0e06179876515161db43b884e3081e014c02a8a990e8a0c0c1da83c50cc619743008b33070213ec0078751088e0e7c5f684b918ee1d62207c053005e00c402a8429086a10442b8438185e62a2c3b684e300a600b40188055001e0e7c19184b909e90c1e1f9875285e70f44251427188fe1582106c4871691050e0a1813f138d057e4c8814112fd05762778b72801f0eec1838059006200b41c082bf00fe09c400780cd02be0cb4624815d02361a241a98287099a2ba2007c3bb001e083410c84a300fe0afc20787190eca1d442098481088a0bcc3ac8c81091e2a2c64484ab0eda062c44f4271860e01641c082710c1600b400780310776103c209866b08d22a2c235830107d60d32235c46b077a1ce439e847783be1d02235c7250e52077c395441397da2a2c223440f857e00bc01884fb081e) (ReplayFast.packedGroup 6 0xcfe21a842f11c50cc650f82c913f900360068c5702290b8e27d85de84ff11fc6138bf2849b224c65a892e8037006c4e74203827a25f20f4c13b0cad07064fa899b027227320c1c9a513fe04e44eb414f80ca053c08a401784062e2405c801707da093200bc20317120ab419f80b9047e04bc17183eb072a060c13f81c100b2005c0f4870a83830ab419f80b903822872171c0b9049b2df41a6833105c5005e27f8c99049a13740798016872f05042dd41c183760704126435393ce264c09f89c8840702e41a982ad09fe080c29d8397171609345c781bf09ba005e00b8058840702e45be834d09ba0cc41018c9889fb05ac02c435381720ab438c835317d208b427e470d88fe138c4a0470b807a266c4fa89b5139a021409c870c86a702e427f8b8f049a137438e433f87c20a0438583e106a61c545f4833f16e91c5638582ad0e310d4e116870b017213fc1a98be30e29005e00b8d18884f127c213471d97c60d4a38cc0b916fa0d3426e8be319311c561568c988e230ffc68f470b855a1c2a060c09101811c3606d8ac9016119ee01b867a8e171c2c1f680b916fa0d341988b8905c51c2e1f0870d0e160f8c13f8711044227e44e98c71148d1c4605c870d136d09fe13f80308e1b0fac385c0b916fa0d3426e833109fa0b8a384c03b161d1c1e048835b0c1d060e05c84ff171e093426e8b7d06a60e540c18b8918f90f8611683e08817122c277840a8347284c0d18a1a8a3b14741be452d89c609e42968aae8e070c0c65c414382be050c09981371309057e381814302bd1c0e4c489bf028a279237fc1ab035e282a2a6c1c90a991be607c8b3315562de453a46f3885e30a2376c0f1088d1b8e01e80588dbf00f407984468db7024461e46d18a922e0a293c22b09d6149a0a1c135028519ae5488c2a8c6b01040dc80588c17270409c898a861b140c69f430b86160c3401045fb85722fd22d4c303074d15c6115828c8ac729dc29482ff036206d2128c22d050209422a6c4930c6912f632e8560893b0f1c0844421859a09dc1f0430784560c1a064c19b01910f861568b8e878b2bc45488b42859f07040de81f48447008c0458b30840f026409f80fe8097122c02540c9893a2f14176807f057e085c0ed81d70cb600840648bac840b13041474063840a018c28d83bb040e34bc61d87d4840f081c10280630a360eec1df82cf07c20bec28d84a31a1e088c697883519ce24e2167cd2f1211088e6978880840f0acc10280630a360eec697893a840b018c1dd84a31876081c1df8205056620cc48382a9094211fc61982fb18ce0cb41c68b7d10fd081661d8207077e018c1dd84a30446205410289048447128c1f082fb01f2088c41888bb090e23a2111c0f909c611fc45d8b5f0456343c3f642058942081461982fa840b11fc102420780c6081c15987d2840f018c1dd87d108fe128c3bf84a118660bec102c8bb07361afa031c3bb00c6081c1df82050946126c61982c30eee2dac3d085850f46138c3cd83b50cd503f607e85a8840b081c1118b6b09360b0c25183250a2e15342c2820519d61e0c23f84e30a0e2abc331865d15563364324822904561dd423f8aaf0cc6180427180b900161df421a8c9d0c15081624d851b0da2072415484e30f5a121c1e283b5060a319c3328669097a158c07a8ce90b26110411480b9059e08141568abf04b62852167c2cf04cb05842fd420784462dac24d8c330586128c28d8265040e1de43ce86d10f6d081e5b5822304ca081a182c303078a0ed4616426596320bc41358a7c840f2dac2c2849b1866128c28d85710db61fe410e849b18662dac2c288a309c6128c3fc849308fe088c28b83f90a36154c44783c5076a19945828207085210d40e38421113a066413284fb0916137c19983048db711fc3688819155e197402983b5101115c6450881701f204041da88ce80c70eec5b58571077e160c0318adb1219018e5b585850b06126c61984a300c62b6c168c8a51222206c673886880c72dac2c1849b18660fe42a9806308222292031c55309460fe45b5858305a20e6403142d18822206a031c3f90c5608b45b58583093630cc161851b0aa60724249821d055a1b6c46983330172120455f8063040e09dc0b082d08db70fe4208457187762dac24d8c330586145c25185830b0a1e143d287df0fb611d467387bb0f2e141c1168ce70f2e02e4156800b157e32643e6827702ea15c236acc510f111b460e48493043a11fc10385ed0cca1b3669084b515ad1b1e55287ba896703340eac5211a610406148846100aa19a4259855e80f70754039810100f51b0e5528914801300e400485cc8d7f11fc3ff85608883153422041fd89d607f218ac4870629150627883930b0a143c2a044c38a121254261465595e219bc547865f0abe12d432a46bb81ea331a18ac02300520c0c1da831483fb009c0128cfc815b0a9c14c4097812e02b2005c00b03f9196e005865a8223002c08846b7801632b2358c00b192d042600581088d57002c53546a5801631e22adc00b0ab501a600580688d3f002c5b6430580160c1234bc00b17850cde00583368507002c1414695801629fa317c00b0c5d1a3e0058ad08d13002c55d468180162ae2010c00b0041016600580588cf70364580417f801605fa336cae715ad19ae2438bce805708ac01546578112)) (q (ReplayFast.packedGroup 6 0x34fc184842911962bb4588817515f2223a3d4c4ef1a56234a386c4ef1812234a277c82d119e11fc277888f10aa0cf446a83d118ce128c40444ef919e0cf446a84ef05662342277c01710aa2fcc331860109de09e466588cd06aa2a5440444ef867a235427184eb11a221541408540867b0cf43d488cf0e1a223c27783d509d620aa386c33d0f52233c23f8c8d11921c3425784bb0d762d7a386c8cf092213dc41544ef878233e4464433d867a20b442a433d95d6223c61d88d517ba156419e84eb0456116c28480c911990cf6447880911a60cf4465848309de234423b82b311a913be24181c9155e11dc633865d11aa2154555862b18761ea453a832f11910cf64698809111e0cf446884ef0e1a24dc42a470d91a2234c5c48429119e124c38644ef89de202219ec809067a13be10e88ce867b0cf4277827705022bbc42a433d8852233c19e863d0d9b2a3c32f86cc89df13bc69c872b11aa11dc23f88ce905b005c467482b802e2152414c51309e21ffe19684de866f0c941df86f884eb0cdc13a87dc88e3142c57183bd064a11c23b6c76d150a20c421a88328edb20b43b6882a8f1b03e42f4467b81b202445ec41e583ca1c62325c3bd0f1909d613a867a866f09d43db83c3077a1f0a13ac3c1078623f2039c3cf0c96137429080cd057e341419b819704e901ae039806a897f07245cb84bf0881151e412821d1249084e19684d083cb2d5426a40318426151c0e2803080c301840f2473780c21cda103c061040d14be030852e88d30184234474f80c21d3a051c0610145078603081e08aa301842a8446b80c211aa208c06108211f660308bde8f770184478477f80c2317a30cc0610c31019e0308066881b0184206464f80c2193a3bec06118a51dc60308c6486df01841b7426980c209a23a6c061174118ae030862a8e8b018461044df80c2137a34bc47f1a351916030864489970b6463d40cb8196132a326c491092a24e2264c4c90c9919ee49383bf121d10b624a842d1851193648a83bf125918163dd83bd0f8d178e11682728bbf0c943de453589d613a442c44db87820e7a269c5e3082d12f62488ae704e1105e282841680a7014c25e44c98782344220bc48f082d11e65f682fa88e701843a2446383161932201c06118d100c6018854687f70ef43a643f9893214d21fbc493159d09be269826e8327127c0c9439f876a2bd45a284af060612e4558839e867f036c201432185ee19ea043c0270bbd01861fc860507d60f8c23984db12b60fdc1fd84c9071a3464043830f12920184190408788c60cfc04343f98c0a0fac4b0433f88c60fe41fb833f11ca2a1447444638726181216ec2ff05b907ce0aa8c9a835f1a3c1a741a3835e068a0c4c1fb03ea118c55e8188806300c40ea41e583ca07cc23c41ed83da34e2265c37900861a5a1bdc4c509960dea3b4caa30ed11db6217843510511da60e9848d03f6118c23c4765865e0d3a3a6c3250e99125e1fa8497088110ce2148d38883310a420c418d886606323b0c4e309d6219a3aec4f10a85066628f841f18b20bb40cc473789e21a3c610462787ea1cda2f1c627199514f60c08cc88a6b07245eb443d849a32da195c511087a14d20c9c193087a32c202acbdd00aa194c565875c865313bc29e42938852102a004c42f0a0a0fd42a784e704f208ac69f876119521944194832b151e178c1498243039a072c004476189ce304a3aec20519811d662c8866717550a86275820c82230adc11a81110542145453746d19482274c1ad8a468d3f08ac314461b8456139c30d40c98a3e109c06445c5885e1c321d8c4eb0da101fe03f84a507622e52236ccf115220a42190c46d15420c8229ac19518b106be0d281af14210a862788c21046a1a7c150453180ba017c4b442078a6a14c426f417d840e17145e4417382fa05ca2d4c3250b51179e275822b0bcd1d5652e89df06ba295a3a9c4d3069514be299852f09bd1d462148bc08e9f13fc60547218e422e323a6c49115520e9a323c22b0c8d0c1e2a783068e970c6451f453b99ae1454279853a8e8b2f7c69c40fd813203f220ac9d913c610544e5461388c2184a0ccc19900411cde2a5850916ae2a4a305c43b0815080e4c7873713ba04e44d6415f88fe31d413841438286057c305813b04051d06635899a8aff34943ef40bf813202fa26ac4d50afe350239ec3890b5e16dc060466d94c2281409d89de881f021420743d5892219b2137c4dd04dd0af61ea82bc828703d40a140bf81aa02fa060c0d30181012e21f804a89ef13ac27b45a5891e1692358c5550d611ce617d842b11651cde09d813d130519ae335828e8e6703340ab4721837e05ca0eec1dd1441081e02f820686630cc4519433f867e1c820c2c18505c50ec6112805886170c2c1d8404b830a012a397caff09591cae1e883eb17f11c6638c89e71392050450347198e3204cc09b89e08e532fcc5a98a768e4b04a45a8472191d6239a2bfc13d0276261a26ac9c9140e05144c942bd857a22d42bf84d517451c7623f8c7515ad1c664e1813b13e51c5656289f88be717cc2da470b810a02244b44657891e124c3bf45df82da00222ddc32519f50d4e1a985bb131a04e44e145bb826a04cc4c3441d887a01620f6c41d04e507860f681e08a7705bc139446983c607bc23c446388d22e020fdc46303f5) (q (ReplayFast.packedGroup 6 0x2bc4bd824b0252047c4b4898d0182018401180470b7a26540d08b3081631c2c04681eb000102be01f8603130d01be01f89871326035414489a1009e0144098835309aa060c0b2800d023e0ea44bd8025002a267c02189a90082265c01f8987009e01444a5837504be095c3b8874f050e148c1038537136626ac0d3835d0151011e011858b07fe00fc4c380d5008626a4020899706ea011c4d38409068a26cc4d581a706ba3452023c04313520304011837505aa0b7c2eb858d008e0c3c4d74015807e261c0578015016201bc4bd40c185ea0bdc4d38345135502c605c8015015e00fc02186d30a420cb41c6837c802b02c44ca801503e2268200ac23f002a02c44ca80af008200fc4cb81a5130e035c02189a906ea25a401180cf12f603042de89a103ce000404582230e120bd44d9838b134d033e4b4803f130e035c02189a9135e033c4c98117131a001600283e91361033e4d080b1132a09dc0f38c36816302bc01f8987048225ec4d081250252047c4c9870b08ba2632057c03f130e010c4d4835f13620d741f189aa8143089c000406f815e0302032c5bf0b6e17f41d9406181aa2f2a002c05d072d00060008005144e037c4da80e3014227d2002c00100c227d40708a1b000a273406d89b512a61dfa030c1691442000400289cd071a326c12e89b501ba286a000c005139a000451380b113ea01844f48065029601bc0ee4065800a27340008a2700c227a4076838d1751018605889f500ca00144e68001144e0f8c51680cf133601840a98a2080c300045138005139a03b405889f500ca0f8c51680cf13361b8c0cf8a2b073603d44a98317198e0c6c18f868d0d221eac512816d145e0be40ff808912de0184095838d1935033e04285a7081d02c600083ed144d011643183c310e9000600089b5008a02860928a1c808b0e0c4fa83f100ca068c404813d000a27341c183f1000226d4073809d08de2882000c001000a0282000c04517ee27a4000811b143901261968b7a8003011450d8025070627d41f880651916068c40480b10002033c0ff85cb04f61842022c3830b62172402289f507e2068c0674045943601144b78127143901162da85fd01ca16c42e485b30baa0114024808901060e1c4fa899b07d20c6c5168359144901165178005139a033c02289f4819f01940b3404581d21a9431a81bf1422282c1208bba800b00141f48a2d07da289c1ad80cf01d626d433d8145008903ae067831b07d228b41f68a2706b60364515899b022e27a41cd8d1c819f0fa451683ed144e289417b8707136a045c1f48a2d07da289c51282f70e0e26d4067835b158e27a2067c141022e27a2002c9f500ca00141f18a27063203ac51289b506ba19ea002c9f500ca28ac51683f1000a05444cd817d1446033c4da811d12de07a418789230b91033e06a806517ca16bc2db80cf0c8105f60a8899b019e0d140be89b50b5e16dc36d40cf86be033a0bec345071226d20a8c0d500ca103c2e3863702a231ac4b74151810a047463889b4800b28ac4fa89e907c628b41cd8005082605f451280458636266a002c09901aa02144cd831b144a0d7c1cb8005008903ae075896f023a27a418c8a2505ee0d74585413d86ae185a075c0e300ca02240b385c70c6e0c743a040cf86362892037c06f0143161c4e6406f8142047c08e834512de288c03785c903d228ec0a88a2c80df28ac18785d305b601bc17e899b0dbe28ba050c9b50c06019603289cd027628b40b0831d038101960328a2d027a04dc4cd89e91442028412e816116a20a5c59f814e80cb04c40328a27019e0d5c1b88a25075627a40e189b5004a068c17b803b04c603ac0da41a3810a0d9a075c131019e0db4388895301d6286c0d181b30dfe28bc20380c704d103ae067836d0262254c075846b04c2096427f8a11034e28bc1038c608387058408f81c2819f0c740328a27101204c464d8711019e03ac4da837513360214510826b03461c92404c2f706322892392ca1b004a04c4131833f966216cc19f858e8e230284388406580ca0534388c9e9075704d41b3c31d13350196510858701da04c4516813713d202845d48367145a04f44cd813713d20194098816116a20a5c08a83170755161e12e8a2084c7254c07180e101aa036c5138a1b139a26d464d826304b20d1c1b384de864321ec43583b510b1070e5a8817784ba28ea0b6c1c3038a286c0df8a0b037228440b0832114460c3c4b7816d0baa16cc392882a82db05b4418817713690c860e18587105a0d1451381c3038a286c07081bf1416009c0dc8a110072067c418896f01120c844048711144920c60948a1c905b070c0e28a1b037e282c0dc8a1102da26d40bb85878386071450d81bf141617542d98587068a20ae63f89b48b0f05842c34809838606fc50581b9142205b40cf817886430bdc19081ff036a273409883571935041e11e8107152d1ea655288f68af3005c15444ef89de0efc3d843b38b8e0e1c0248166814f12841d98579014d16ee1df85ba8e1b0f4439583f081472c8c05146f995ae199432e866904aa2aac2c9820884fb122413e82cc8b0f0c741f8441f807e2d1a102caab01f2081437c4073872205a40394199883e010c0cc430989de234c18482af10a90c2627788d30f52161c46888cf0e1a235461c86710c02179428184e704f2) (ReplayFast.packedGroup 6 0x1c8c21186b4800b2a940068013150201440278287002215b42c4800d0e021b2c37d86f709d609e424880050e39004e64980170ded001601e8005008200fc4f589d11426017c09f801280b72a0436540338a061662009c0fd00e90036552800d002600cc0088091014e03ac02d40a7876a03ac19e409181d61cb2019c01301ea0044019810f020602443a1876300461c5a048c01101221a4c39d817d1949024600883b504a61c3c32e8bf3002e1b3a019ca990022142c07a8033077a0c942b9866f162a0e9c18187170bd21b9a019c0110dd61d0c39d852702c900361e983c7002600cc1f483e7009e00f401f8051001a060c14b803f07ce0fa401e871480670f9c0278051012200343498b2d0d420ed4343401380260f8c1f38033014e06841e5868a814f0f4c0094091877603d4008810f0d0a17a4350810908c219dc615869a8067004c1f48013007a00fc1f384f4802700f401f80130406004c0088043007e0fb41bc83ef006629841e0805b95321c7a019c043007e0f0c4ee8a5506ba296a009c043007e004c0b081170066051c1f6837907de06843454033808600f401f80a7137229344ea8a4b1346016c041809101a60d7c2d580768027004c07a80110ada013c021805100661a4c087868502020b1c534800f0d3217a454986a10cde2a3c084c48d168613e43414101808600fc52689d514960d7c19a868a8067004c07a803301d61a2a019c0110742124434d401381ea0044021803f020a040c00985650dd60de437483a109221bda009c10501ea00cc55284610cd200442b68043007e042400985250b120402084c74304e21cea009c659002500ce019801100822d0c36b82af055a1d0c1d78291142a1cd40b88187141900ce0198101807a00fc0028a0513be021406a8167042a171a019c011008600fc1f583790066004c5a182af0da500ce2858b6e802701543964011809e010c01e803f00a200cc00883e707de0fac1bc87310e36004c10186a90212055c3a480f502060c0c19283a50e0a18842c884610cce194c09e401380221c6c54c8749076a04f2008c03307ce128c021803d07b200cc0b683e707de16142c185170022128416140118026004401e803f022a050c34d86570d421a7433f84e301db087438e403387fa00ca050c51501d900ce019804f007a00fc0288005014204041f189db140204e41e986a8820300cc050817b009e00f401f80511a120fc426a873107261aa43b7810902ae138c3a480f5064a0c1438d40a1807a0014027803f00a205a41f483ed0d52276c0a28a5e806705ec3b380170dca13ac33c8043008200cc01f80a117e61b2433186010256148c080875b091e1c7413f8221036210a4218858f01b21052095c6e50706013c021803f00a21dbc1438279146e332c09541a1808600fc3aa417d8cde197c5f9816482f734ac3b94111820604420b6c51b057205b2076c041007e03b20b8c17b0b9e17320b6c23514dd059600b86d682a70cb456c415189561cb20a5ca810e0104f655287728257010c01f875b0e620cb428e4109807a00fc0b48d228203144421340ed8502178a075c38d083d02860288201043a0282072cbfb16ee0d341bb84fb1a3d01261f88117009103765ce8b190372107c0638058819f0b2c5948a78818b09e427185070a5617dc328827d05960b3469f8a77011a0bfc67040c18d5e0d5c17d8b8705e210740628378815f05c429740a793f604644ba4015802a0184444829d06010186057887107b61e540578871014e222c06083c700c103061e1833510cd0186057887100c2213c2f480f518c5029e0578871002a029a057c015015e222c600885d076a121c030884f00a61e52057c0af0fe201844278015191a1e5415f8b37149d02be030884f15ba11da030c2a7019e018414d879480c31b743558871053a00540608889015e018444540cf8dba1aac438829d002a030444480af1116040c3ca806187822d3c03040c1855615a2057c015015e21c41e485fa815f00546478015015e040c15e40af802a1e545da8015052e0aec433885d00df2a9c1da8758802b005442782a716722174060806f015d030644580150ebe213a037c015109e01bc438879507822bd403040b18bda19cc5e64015802a02be5528888802b02c40378871015e05a400a888b10ba0c0c24383f9197a1fc200ac0af00de21c415483eb10ba0ed45d586bf0cca1fc430382c5002a31ea058c0f501620eec2f483d1111502c607a806f10e202c442e83b50202333a058c06f10e2222c59b8054815f1e54154806f10e211fc59b805280df1b745528889078e0424037888b05520f6c5a08c6307d61e54087884f015e1384274876510f2047c08e8181172102be37c8cce80df0f1c0378a9f109d01be552888910ba121c36e829d08ee1ac43f8401585b20052031c3950ddd01865cc8a930fe20d5443f4047892e018a011c30307f500562628752800b00fc4c389a1002a00144c9802312f604a408f898d06a60184298809919a5008e00280151342010c4d4803f130e0244057835303060a5c2b289ab06ba0bdc3074005808626a44d0812712d2046c4c6803f130e04944bd80d3000a26ba00ac9a1008626a401f8987002a0494093811b12f625a44d7898d01a6001200ac9a1002a267c02189a90082265c01f898706ea264c06a806f0162))))) (q (q (q (ReplayFast.packedGroup 6 0xafc03c40318aae1da2013c1d1028900962ab80c0803f14440f64007879a05ca001c01f000e274c001873d136d007e00f8a41000e274c368835d0e95007e00f83ed13f20274012401f87da007a012c00713a6000c62389b6803f27e400389d30e2a04ec0be40038006007c001800713a600940a083e9148d00960018025000e274c04c80270179009600185b90ba617040128a41068a28f4522812312e6017401a8c5c804b16e42e080250062268201ac00713a6026402e817b01fe0e6c5234031800e274c04c8003024625cc02e8a4501fe0e6c0be4025800600940418070804b001c4e985bd000603bc0128a1d009e29240d68a0f0376004a012c00713a603642d6800301de01d450b863514920bfc0d8803500e1007e08b89ec8007000c00f897313f2027418e800713a627e406a89a10e2a160200fc01f13f202740038c4d13a5007e08e89ec800727e404e801f000e274c523813b01aa059c2e385c90b6e174c62680bd13da000c08e8a4512e63174069401f800e1b4452089f9148e001c4e9813b01aa019404080bf000627b408e897303d202245ff4007800e007c0424007804a007c4fc809d000e255c052816700ee26dc1a38341006101de2e485b10b8e18dc0038093003e27e45ea8bdb000627b403b81491341029600f89f912ae038406d8a31136e09643dd40078126007c4fc8007148e04c409b8c5513d90276044817f12e5024e00f80071a11021600383f08063100c51d401f803e0fb4003803113da045c0724031800e007c07a8a7b148a0fb403689b7006202740038a470736007c0748957024605a4687897314e202142068a3d061e237442b8279147609745184071824625ca036c0ab01c9007e1f68169185e326c00f80a516f500a610f806c804b09b451d400787d21d2c4fc8025029a27b40bb8a31000e04c409a8c4f134228ec00c820b05920002003c025029a27b400389b7012627e40388bd4800f001c0144025800e0094014c1f31475009652082f713f200ec0388177136e29044fc80251462038c19f8a31034a285c1358a3a800f00a44db836914820dc451f82f713f2038c1ab83870c1e183400382e880530dcc4fc8071005205dc06b402992ae00a451e840d010b099c51d4071810a01c206bca3106d229041b88a3f05ee00ec4fc80e306ae035c0da80e7013a255c0d281b30356285c5248a0f080e154206bc1551475034e1a28a3c804f034406b80d3002628c44db81bd004d05fe4ab808d010a28744d081e303de1df20bec31d148d05ee0418071863a2682013ca0f036e285c0e28a49007e0004013819f022e048c4f6897301162a1c2d1857500e228f41a4817b13a60d1416e8a4082f7255c1a187d882e71464593417185f233b2072c32d01c905b6586885b001623920b2c3cd14f501e624f819b14d204ac10b82ef00f201420a9c513117901b6036858c82a30efc6a1414b8796308a060c333047a137a022c0c1008a1e3a060c3c10c95018627584e30af2018204ac801002e02544038a990ff605442c188050182052a0a8c095100e1cac54c87fb181220140608ab70eed03060a887f900de1fda04ac09515321fea04ac0c1100a12340608805012a0c02060c1510ff20ef406087e509ce2ad43fb409582a21fe41de80c10ada1f9413c84e70a0e148c35688010b1212444b288b10ce619c42148435087210dc30a85e50c021ff453b8aed070a05d43fb84810492090c04a859b044212b20a8c153018220040ef80c11002138c40383cd065a0e3426882e502a2055e269847505f5054606082790c561f920a5cc3b0eed03060a9880302ae1fe4400847f0566201c1c8815107a60cd40a587f70ff6030433283b50606181c30a83111266346c16c82930ff9055e40182b3100e05441ed87fb077a1fdc1cf880082a3200c15988070eee05443fc8aa5100a3294337865f029720045f9814a82a72a94402415187960acc16388070eee05442aa895907821fea0a8c2b3100e13c4196838f0802075461182e508e61d4417d4147865a051a0a5c0170fc9051e278840303a905160c78172828722e465d413f87960dda09ec21d0ed904e60c88bc6821b03e4115810d186904ae0668bac822b13ac2438b628213123c2e2410185c20082039c21d00010016002807281fb00142ad40eb800a1bb2058c005035d029e002841c8143001439b407f800a01fa048c005061501a600284fc80bf001424e405b800a05fa02cc005088d0146002865a80170014005404f800a01a2021c005050501060028694807f0014317403d800a1a3a010c0050041004e0028058802310a42788d38801f309c557400d89221cba002c005154a00440078763001a1b6411584eb0a4e16643938501071a054a006caa5001e1d8c008800d1a1e1c9c05082a909c61c3c69b8cc70e75003e0088aa5000a00342488017001e077c009801509561b4c2858655198e1b3c1da86d6802700440ef847f008600fc275805f15f60e34255832d0a3a1d5a007c01700221b84007801308c219dc61c8af30ed6142c0a84013802e1b840088491008200f42ee85710d8a071c22884ad04321294108400f809e014431e8615151e02c42ee800f0d890016002800d0026016c54086f680b712ac552800d0296003402d805f88fe00442488043008213ac38e8b6304fe2bec10e850b0852) (ReplayFast.packedGroup 6 0x3b61e083d481d3152c5398b7f0b2d038629087fe81bb330c41340d982620f0c1e0808081af10a421780cf88f20252060c0070b11018604b806100e22cd2030c0c100c10316156800281832a9404e87df17e619745558a7308fe01c43f080c10f8a1e8c11584eb179a149c5af83bb0f7203d453d40c18fbe2fcc32e8a7300e21f84275847f12ca1ee457d84750fa502761538002812f2a943ef4071800e0ff2036c0f90d3d018600b801480930f2c024405d824a0d3a026c0b90699011e58d84751235003e11584e70c91001e61d875f0b0616141e88047000e003c02688c3002e0e34109885105ca139c13c8156809b1d7c1e880070b0a160c61d8047001e128c04a8061092603b2007c4a3012a0d5c2a982a90f4222fc37886f509c610441c6884d04f222540728a79019e02ac3318669043617943008593048a0b3425d81630ac5001e02383d10946160c2c28553000e0aa4007883b08220e3444284e704f201b42f0400f87a2128c0238007001e121c40685850552138c2a98411071a013427d8b7710b602ac533404d890621dc2ee83d70139003e61d83d10946001c2c282a9008e154c557865d1556003c3c084110fde2d0c07a80f902ca3352007cc3b07a2001c2c282a9008e154c63388bb0822035a003c04707a230ec3af85830b0a003c10e804d000e11fc3668c670bb618f400a83f71966138c084818b08521be465d8790800f01342c285830ebe30ec1e88047001e001c24088f719ce217a003c5850b061d7c61d83d1008e003c02684a3153202d467284930392146c31f863d0c62180454785dd002a1e5c14a832d000e0e3425a86f300ba2202026c0470aa61042007c5530822128c00780150fe6138c1c6821315ae0b943328633082e11d43f6400f894608ac0268bf309d6198c2f2800f0f060e3413c806d04890136251878515321b0441f80b501f2002423a8834808f0f442518c3b0ebe160c2c280c10a9e011c0268071012e08ac06282d10f0a2a6441f8507016a139c07c83bf064a186c22c828e818b2fcc33185e503fa003c3bc87830cfa0312007c4eb08fe08ac5af80f501f2003c6318822801f2fcc32e8aab0ae2072c22b84eb08fe08ac5af86690b26198c2f28279182a0b2c166824503522f6c2d985d5001e10d40bc4097802a1fcc3f4877508fe2abc32e8337167e1faa038c04d043a124c04b801500e2138c38e407189261e5c4348a9910e60364038885e81b3120442f409799ce17742f685ef08c218542c8866917e633941688a990fbe113c0a880b4809b0aa402680970fb6221454c890d0456139c49285070b75025e04b886518ce032e2438308812f032c24380970bea216a04bc0cb090e141c27180d9052217ac23085e50c0219a4244855f10b608ac13c844d048a0c9404b85f3076d036606584870a0e138c07a80d7045617e42268323073a0eb446d40d781ea1e4c63180f910dd032e55788bb18ce197407a8793066e318c437404d90761fbc35e86b9102e13ac13c852b0a0e17dc328827d05960b3469f8a77011a06c417f804c817b002c48b40478b0a005c15480cb045a18ac06083d1065e011c66a88db090e29e445d866901ea164c1328420808f161400b82a90196138c060862b06460f442518c3b017a1edc3c081c901a62abc33287ad008e2ad2069c4870f5902f627180f9060a0c2407c83bf066e197455784510179032e00b862b064603041e884a31876160c3ed883b121a07241978925077e1c0c4794071860601c2060cc3b0ebe160c2c280c1002e1e8445f88a100c22a644558625112903063af83d11876160c2c28a9901821e8445f88a1115601bc44a40c18946025410e84930182230c030871c8183128c04a851b190a032c54c80d30182141c1df80d901ae124c10e84e704f2314444c8481182e10a421782fb17ce096c0ca8c411431036625180950a36321454c80d3077e141c249821d01ae139c13c8c511132120460b8429085e0bec5f3826b04b606544c0806913ed035e428884500c22ad2069c8ad18a22122065c7a30daa1e92060c8a518a2211a05fc06115ad02f62278466816b21cc412892919ce22b2007c47f001d02be3398af2814b03d42f4409d89c62b5c53c88e481330e4403b4035806a04ac53481d703b608e435b403183a631cc08c8099072600c204cc0310132027405283ef0a89029604e82cf01e2004a04ec0990062155c04e8cd7105200c404c809d03a607d460f8cd7053e040c052853a813b00c41678285002502660fa81d30062307c0df84430a2202641f8809d09ba0a7c081803103ea06fc04c83f10a7202bc12780b5002502be2ab8031183e07d40df81d30886144404c83f10a66027426e853903f605bc0c4872104e60dbc052cc9b025d02760df85570c9e02ba04cc1bf00d1024e04184ef11c100c61198031011316240014085899218143f1408386120f0c1de87aa803b038c2ca40198032007429080ca81031ecc55284c90106240c1dd8275010202140ef88fe81031ecc55284c9120623ec284808106110216195804180d201041f840838ab2240c13a84910b12005c2788393008a09fc02184328103124408a8017008901e6285832516ce19742b08449089e2d6203bc169079e0fc203ac50f065101c60a8861d0c42118425f40658a9e1532022c56d008901761e580dc806b)) (q (ReplayFast.packedGroup 6 0x2a640bb80bb02fa0f040cd8067042a030205dc11700cf02ec071817700ce04140cd406781c605dc0338189078633440be40e380ce06241de83bf047205f2033c0e302f602ec07a8189153205dc03381a9168617bc2c881e080cf038c05d8a9902b205f461d84a10a36154c27f822d00ce046415480c10af60ab42458b8f1a5a061c0ab827704b605d40a18b4b02e5056654c817701c605ec05d80f5031218a4114822b03520ab411380bb01ea062454c8177055208f45d840e38176038c087817681c71d7c0be80e30336062428583bf017603d411e8ca281c7040c05dc0bb00e205f205dc18901760ef41e1817707b6066a05dccc70312142c0bb80e30176056415f82b7030605ec5db86730cde2a3c2ee81a902b6055c68b800b030d05660bb819b02b2062411e8baf031108f63378b1503c330d40adc30302ad056607c8a8102f5038e0c4850b0c12119458a867115262edc2b78173030611545d980c9186a05ec07c819a81770624285823d02620f4c4ac89ef02b205a405d815b14a227f45a680c101c60c7c18b80430662168423481e112e108f60c4819b08f605ec07c833a82b30f4c0ac42399876066a0f4cbb30532047c27886450726042c1a741a798562ec41544075809e069a02bc38d01ca0fc40928002809f0bcc0f4823d0472001c395800100ea015c02742398256001c0cd82f3038208e412a81e90c2a124c23e84a90852159c11f81a2847b0bcc060823904aa066c0e0823d085207cc11fccbb0936062c1fb8ba5034908f617982390c2a07040cd8cb30902053211cc5ed05e607040cd875f047206920a3c147018108e600b85dd02cd039e02183cb03aa0e341968513027e13c42a182b116b6039c68f843f002508de115827916860b345ed8244832f2c3430f8b030cca07243e086150ef62fb421486970f85061613b81850a2a212a0c2c3fd195d06063bc83550f69042e5d982b50532047c085826f032e02c2096c6690cee2a32050c0f5012101a62458107162e061417080690042042c096404b853208d4025811503020282119c3eb0a85089e1408b8e844713c43a241418932050432a865d095e157a0fbc4290d2d078e295866f179a0f5c546404b8916012c11381f6803b00741b241bf81820272065c475106500be017891303c6228c0df80cb01ea088c00a8761055211fc5f984770cca197440c861514e62aac0e7802f1226078c45181bf08fe11dc40c8491179a2bec1dd890719be1ee463180d88197032c111c2ad0437030400140cb83c6228c0df80150436032c2f3421b83c6228c0df801504561d842288b5e805f001c062801503c6228c0df8643103200bc1544217876a0c220f1caeb0ebe244c3dc81e3037e33e447f8309073e0aa20f1ccf901b105060e4849914850426003870c80c3018415440ff915608ac43740ed8f860ed43d640dd8a06198c3388b69155d036e69983088113225406d80dd01fe2244044821506110226038889b0a16050400b884509d6124423f808881bb1e6c00b8141108a13ac038889b153203b444840db80e2226c0a0849108fe225c28184e31532224406d879b078230c206dc14100e2226c44b850309c62a64448849108fe34cc1848089877a30c2043c10902f2021c15388e1090e0224493839309e2036c14c882681b705e45f986650c2a2a5465982770852300c3a24089810e0a9c044408782f213ac457821708ae07244938bf30cc61804043892b04f2332c04d80dc810f0e4c0bc8927115e085c0e4882708ae021c490809b17d9021e0bc88af0456085c275892717e619a42c986630bca072c22b8747010e09dc16582cd09ca091411080db0ba209fa043c179124e2fcc33185e5115e08ac27581e3010e091c05584cd0562240c19185d8810f05e4457822b042e11442758b5f124e2fcc33286330cc607240e68457010e240c0bc8217124e115c2788153013710a413f408783c6176404d832709e2021c20c8d38842f22bc0bc84eb0ae211843348ad5090e238210ac3df0965024e049808484270e4c27883cf16b61004340804b1a3d0846079801281df2a94077420b954a0b4205acaa501690216552808481132a940444207954a0c82101caa50a8d07fe552864c83fb2a9426441fb954a10f20facaa50a1907ce552857e83e32a9439c41ef954a09320f6caa5199907ae5528d1283d32a944e241e7954a2caa0f1caa51639030655280c083bb2a9436041db954a1cfa0ebcaa5126907465528824838f2a943f941c3954a206a0e0caa50f0906fe552891083772a9446141b9954a22920dbcaa510a106d655286fc83672a9449441b1954a1f1a0d7caa5115906b6552890083572a9448f41a9954a22120d3caa50fc5069655287a483472a943ea41a1954a25120cdcaa50fb5065655288c6831f2a9449e4189954a24320c3caa51261060e552883a82ff2a9447c417d954a250a0bdcaa5117d05e6552892c82ef2a944924173954a24e20b7caa51119059e552879682cb2a944394163954a22020abcaa511e50556552880e829b2a943d74149954a237a0a2caa510bd0506552889882772a944764135954a1c4a097caa5123104ae55287cc82472a94417411d81162aca08cc28107c1009e11b8026822f001c2b5411582162a5a084c927002e21d207fc1050123186411c8237012103be17d84751149) (q (ReplayFast.packedGroup 6 0x1f040538d08808301640278097004a124432a85090a16077c03084bd0776050407387b50132064c020409780b22a64012804f00060ab403a878f076a1e2a03ac04f092211fc11d845f03be018423b84eb0456078c57d8b5f07361dec0cb87c1188a1efa02cc04f15321f2402c83b50f61016654c87c90d461a9c027800312be0ab43cc807504562e143de865d071a2ccc555809701f60f2c52e804f170a19a42c986630bca13ac00182ad07e206140b08127004a05ac1228a3905a625dc02c80df043e088408e8a63086e02a204bc003074627c41dd811b07e101d6192804f0a921e64275822b170a198c32485010a0e0184021884a806708ac275803280530bf4014404f80ea036404b850301ba2bc406c80e30852013c5ce81f281c7013c07180750ce2180406c830d012d038e687816681bb013c03a8499092a070459781a2809f01d402784910049013e01280e301ea331c03a80d9012e140c02780e301ea03742b7866f0d8e06c4192801702ce139c54081a5051608ac07640e38d8e013c071866f162a2a640d880850b520532071c0e3009e03fe54c808481db013c07a828d08c219dc06e80e380ea03645d8809681bb0eec631808481b32a6407381b10d8e0c9403a850b09e205341818393004a0fec4b2801701ea19c43378167151e2a040d283070bba04ac0e080d380d614f4059c0b1007a02cc080834a818b0b5c62d875c817b11fc29583b10c7a14040fb85428173138c275801481571d7c087810301ea1f2400b879909d602ac03087b1076a0c1419183250f7a16940a587d68157040c3af80170f3213ac08787c901ea1ec407385df0609026604c83c1077a1de204cc787077e2072018c2a7006101e6112813880ef15b406c4067838a0842026c4dd08e5011e09881e4804b015c03b8025008e21343af8886808f01c4012804d008e019c04c890f00de01e204cc0250132198c2f2807711820e3403c8a8300ce13ac023820d060a0eec26080e50156091413c8645055101e601288f480ef0094026804701f201dc03c81170132221c32e8aab168501e60268079008e03e4033886509d608ac10b8b5c80f301340238067077e01bc19b865d10b604342278bf080ef343c03b8007018901de012804d0262011c1cc809904ea081432e405781720ab40018b210181009602680470782019c0128af50ae612e402a4025809a00940238c8d01110096012866f0cbe019c023804d07822bd458682a70006239402580c0804b08d40268047078204c40338b991526328c65281a70a0219142788745004a205c482836b021501561da86750b222a6a026c04d15d6015a026c04d1a66015a026c055017a013406080670552138c02b8169008e01e448788f5064a121c1da830501da01da03cc0c100ae05a41e983f1070602f4154806709c6011c03c80e3061211dc1da8b1f020a241203cc0c100ce0aa42718047077a34dc06e4055817a013403382a909c6011c46088a11a6e2252026c067017a011c02688c111420ef403c83b5011101361c98057017a05a4033804700aa243c04c88f50cca19741da83030c0e2ccc5558c7b02ba0b6407a804d110e177465e883c80ab015c0b48067008e034c071830908ee0ed440b805501db03d465e40d380ce011c1de8079167a0ed4337865f01fd02f661d805780e2034c03380570f42155c07687b7017a138c27582a90f2608bc41440d381a6019a05ec7dd01da1edc23a87d107960cb403380570f422b5433286630c66180432285210afa02f2076c0670fba011c1cc83bd01da01e202bc05701821f74023839900ce03b407387b704ea01e202bc0470fba019c5ee83990f5a03b45d5865d16662a6c1dd805704e90376154806711ea140c06e80030c020ab453b885a81ff019c18480890a4e05b204cc04700ce351c47a404781320cd402340bd855210b43e54047813202ec455832d017a19bc07f862b008d03fe04c80bb115602f4337806710de13ac08c865d1556177402383dd19a9011e0238926817719140df40999532026407a806711fa050c07f82810a82249c28585c3115617a423680bd04ea208433780ba81ff019c15480c109c6000c08c865d01fe0a94455414380ce23f443784eb0232197453980ff11561d7c4938ca502061f0a08cc06715aa121c46d4099953223f403380990cba2c3448b88db090e29e456a82a909d60e4c43784f301720944204834c813329cc07f88ab0ebe2ecc04c892681ff2aac539806701fe249c2858ca519e21f0c41080bb963602ea07fc28919ba001c16080031042348415680fe817b019c32f852b161a02f443741058192205a071c067090e233a023c335008d02ee064891a8133142c678882080ef019c001883d00560ab4443406780ee019c04c817a80cf019c071819b00ee02ec00280c081c701dc003817d153232340bb40bb80ee001c0be80bb00ce060c5cc866f151e038c0bd85dd1a1e06a2071c0770133019c32280c080ef038c033811700ce0264082807701760aa40cd81a902fa2a640bb8bb10cde2a3c607817b04f2140c27386710c0214a42be847503f50266033811702fa04640b9850903fe2a640bb80990336050c2f8817a82871914033411988ea019a053c39102d6029c021854481c7343c03340bb953205dc03380bb02fa0f040cd80e300ee04161c6806681c7) (ReplayFast.packedGroup 6 0x3c6998071001e0f6c0bc86c3064a00b41518195000a087400483f307ea12c425b81d7031e147c00b816f19ce191c0d085db08762b7c305818b084900260e483db02f2120422085ed0bba0022016c00f003f0afc0b483d30cc2030c03f400f801614840388017071a0cb40b783cb15b604fc0c782e5001e0684273827909a5003e073800b800e2a6403886c3000a01c40bc8303032a0544310846101f20a3c1158009802e05ba002c009000a01c40bf40098012022402d80090112009400580c109e20e4c00f800f00160304038800510c2204401f8d3b0059007e038800510c2009400580c1001202240188429005a2044007c1d9164a00240f480888017002404e80888013002400380db000a01c4012801710c22fcc32e8aab0bba2044331822b09d6002400383db11c2152419285d9001500260388005001e007c1848071000a0cdc32e802517e6002200fc071000a007c19a88e0803f03e40388005004a343c23f804110c1003e54c88e0801703244774009802e2182002c025001206fc00481111532001c0058005001e235c2748b0307aa236423a8082801f001400583c107aa005c29a400b801200f40048cf9001630ac3398615000a002401c8696801704c4004857d01050026044800b000e32340048089000a2a6401283511015002e06d802500120224002847f002e11dc29387e68013022400280091532002c18483bd0a4e003c012400b9a66002454c8089000a001c04183c1165e236424a8509160613dc46b800b10ad002604480050012001c3c68089000a078c2f4812d01ea11845e6866f0cbe007c01280bf0009007e0128091001f005c42b4009857e05a40448005014a329a002c025000a0c2400780070012022400b814500da2a640a4400f804a011c00f87a909ce0024044822b006a0afc0e7800506120f6c0a48325077a142c2a5849119fe03a431386710c7604ec007844b041d007e01a800506120f6c0a481690012022400f81450456013465e403582aa0014184850b07b605241de800901122edc3378a8f0bba015c0a2401f857e08b45f78b130322004a004caeb004a06fc00481e902a90026003800506122a0c0048cf9029100261e18c2b0cde2c543398615186a113c6724005800a05546878145004a002406683cf033a02246738c87090a1ea413b85090722149409d8bbf06f6007a004cd0f028a2a640a4804f000e32843378a8f181e02ec04440059a1e05140128a990292013c0028007194219bc5478c0f015a0222002c2011532052409a8005033a05a401a82bf198a1ea4044813b01ea0022027c49508ea04ea026c0f5020618a40444047802e0512022c095078a071a020c4eb16c100fe0208810807b2bac0034039885200c201bc12f006313ec15385ff00d1009e01b80f107da03ac012804504ee00e4009803f0d1206f40388043004e00c45f382c7094a33245e381cf063601f41bc8003000e0584092812703f2122c16685f70cbe02c42708ad70099009e013805e807305a401bc043004a01141f880f3002606f40cf80fd00021a240338d0917ce00dc023800700f60b8c013803d027a259c50489e30ee202346238347137900de54c80370002042415a82bf094a001c5e387190cda0c6c0a7808f013e000c0908039009e07f403b8093076a021a027ca0714b226ec0b88a64809b07f40f78a648073022c046896a806f00e401b89ca808b010c0604041952a0874485887c80670e342658b5a800f00940038033046a013c0558a96806700cc0038057009e010411a86450c3233bc02784eb008a1e3c1cf878a808300cc0208007009e11fc257850b0a122b5c3328615196619140c040418082001c02b804f07aa12f4275878b076a33e43c74041885200cc00383bb009a0104027847f09d62fcc6778afb0cca142c30a8ce5030101362ab839110520754278804c808300cc00380570c8a2a6402240338182000c1538007809e015c019878917e6198c30080070f46010469f8c5101ad010601985030a0e1e9c08b879c800f0e4c027805700661e245f986650c2a11fc6728033000e1e9c02b8789008200cc00387a70922013c02b87890136033a020c04f09d6130a003c0070c8602545fe8072806701041f580570082016402a8097153200cc3d880a9010500ce02e80971532013c2a4848700661f243cc83b5060613ac115802b17e21e1c33286630cba073c3168b3301521ef419285d902ba1f5c07a851f17da29a4035842905da014426f803d1822044c0ba84050f9d00ce027847700aa025c0208a9901520114275852715f602041de804f08a62f7402280990f6a00cc5f680610a7202f4012405580ba025c54c807501ba029c0278bdd03c601543c740a7809e121c3e48799076a13ac01582a1156a1e1c07a87bd00d603841e58ac105d6014203ac059008101760278041014e135c06c8a9900ba0ed45be80970f621e2c03a802481bb013c3d881e30f15017626b84c7069e25544ae811f00ba04a44a6895119b6251a06cc393018102a602080e70181029e54c8097010e010406084d909ae133c0278025072611fc23b82b10ef6029c214853901ce326c65f827308c61f02053c04f09e62fb43c787c109d62bea04bc0070081016627880c0808301c40278a9900b2025c01284bd03be12441dd80610caa142c28480410f66)))) (q (q (ReplayFast.packedGroup 5 0x13c428a800b014614fc0138a5080170054278800a80570e4c69c4029898e002c4b1401f800e06dc6468a9902c9005600b8001000e00240df821b003e10a400a8c39085e19cc337867704aa2a3c2c98029036e058c1048bed03d500a661c86770b2619bc54786710bca10e421a82790596087406b84e7182a15c411b81cb17c216ca00ac015037600bc1158c8d078619ac35d81b2803f124454c8077160e19c4300801f191a059418681b2803f06ec18681b6801b2b6c0d54009802e01c40068009003e214c5f986650c0e000454c8087000a001c1da806f114e11d417d85a5118a13c4019401f8002001c004847f1532021c02983b500090026004800d801a11fc3af82a7037e074c67c8005010e0ed418185610cba2ccc11a829f01ea0e941918222801b1d7c11a8001037e33e454b80050c8a021c07a83030d86021461a861d0c2a1d7c15382990546120411a8115020e32cc2148031033207d2001c45508be08ac309828c8003007c01483d3000a12040018ce50c7600ac5398cf1096e01942858001005a2bac0dc400387a6000c1c984f107b600ac24880050902005c00081c7006a0744115807b005a070c28583251832116c31d84ed094e048c21485ff0165000e0b483d300561244002848107b6005c0008131018208c41f88383037e02d410584710a160ef4192803b001a000c10e81dc8057000457580088053007c22a844f08be30ec1ed8001000a0c0c101808715d606bc521837e8007124457183bd090219c423286730c2a142c1f88a0707060d845a6800d094e0be406a8ce280030f6c61d8001010e11fc00f8003095e13ac5798673002e185467287ea800711fc57d8003033a11d440f847705f5000e56b86650c2a124423f8b630a1633944094001803e2bac0008029187605a41e98003006a11fc00283b50ac219943318607002e00b43fa802b106e31ec19582d900c6004a001c47f0182210400183f1055a0e0c3fa87290a5a14142838429106e2e7440e4029800200a410e849308fe1b3431e84ac805308742498c3b002e214c275871c8003124400283b502be001400080c1043a0ed4181847f0ac219745998a7315e612e41d280f516360e7c1dd8491088a00e435988150656088423f83b50ac2199430383150c2a004c68d855d18f60344014403982d21ccc1c8831b183500060ef849102d200e4000821d006a0f4c00283f1076a111432a85090726032c01740398432124400283b502bd00d6575809480571524275822b005615dc40e402d871a08c407280c1016e084a007c1bf054e012a005c515008608ca004c0710012124c151848f031e0324597800a8013) (ReplayFast.packedGroup 4 0x5402283230732000c1c884a507960064603879f018e01e400940158002001c0048491194212043398615000632cc21484f10086054a005c0bb000700040048491002a007458386730c2a000c1538107046a0a6467b8115152e001407a8481001632cc214801f033206ac2b38036803f1244583866f162a145418183a7064613c43a6400b8386008c0e84003800200240018491003a2c1c339800b0c2a10a468d401d8ada03fa005c4810009000e00a80010012000c10e800b0cee164c165827709e200aa005c56d01fe30aa001c0010012005c00a801f000e124400581e7000602ba005cbed03da02542858c8d078a02840e840038002002400b8015003e001c248800303ce0bec64683c5014206aa001c001000e002400b8015003e079c2488003037232341e280a10359000e3198009116e000400381e715e619dc2c9867108ca005428a852307862a6400284f1000606d40d7832500460e4c2a1827705960b34110821f026600741b140038002001c0048017003e079c1e18a99000a12043198af30cde2a3c3038491191a0f142b88003039607340ed80f7004e167c311800b18860ee4189400b801200540f384f115e619dc2c98515059a09dc29f8d3907ca002a013c8b70b3a0ce41738639031a106a005c0150002001c00483c30052)) (q (ReplayFast.packedGroup 3 0x124427084af096a13a427580b915e221ac424866f0d9a2a3c3f5828f072603d406940038026000c0048335001630ac58d83bb0019002e005801700260024001833502ca0e3419685210ce619bc3198a8f1686177407a81d108ea0f2c09f806b0356006417282eb00a2008431c8113085604ba005c01300162a640d74013800a000c00080070012002c00983cb0922328433986330782005407c89f313de253c0a34015871a0cb4290835708ea04fc07782e5082e18e40dd842903e2010c062840a802700041cc800b0006006c009838d01820122009c00b0012124400b83030002001c1e08ca10cde2c5407a83a70972) (q (ReplayFast.packedGroup 2 0x33e4001864500ed000e00b80050012000c67c83d5097a13a4275800f040d001654c80170012000c000800708fe124400284db00162b5c5b183d515f6199432e8669077601dc30a8aab0b26003403b83bb09b62b6c1c082fb07222d0c09b82cd04ee004434b400d95b621b2005c0090002001c001800509b6) (ReplayFast.packedGroup 0 0x250002001c0048005037e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18798 : (runProg 6 (evenMask 217) (s18798,get4 s18798 0) p18798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h64 h78 h86 h91 h96 h103 h104 h106 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u112 (R u104 (R u103 Z2058 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2061 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2064 103) 104) 112)
  have u72 := (R u112 (R u104 (R u103 Z2065 103) 104) 112)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18798 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5231 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z7482 u64 64),Z1129,Z1129⟩,Z2576,Z3641⟩,⟨⟨(R Z328 u72 72),Z5410,(R Z328 u72 72),(R Z328 u72 72)⟩,(R u91 Z1424 91),(R u53 Z2756 53),Z4058⟩,⟨⟨(R u78 Z627 78),Z5794,(R u78 Z627 78),(R u78 Z627 78)⟩,Z1871,Z2999,Z4416⟩,⟨⟨(R u86 Z897 86),Z6906,(R u86 Z897 86),(R u86 Z897 86)⟩,Z2241,Z3263,(R Z4933 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5288 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1202 32),(R (R Z7659 u31 31) u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2661,Z3741⟩,⟨⟨(R u65 Z424 65),(R Z5555 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1499,(R u117 (R u103 Z2846 103) 117),Z4116⟩,⟨⟨(R u78 Z686 78),Z5831,(R u78 Z686 78),(R u78 Z686 78)⟩,(R u103 Z2029 103),(R u121 (R u91 Z3041 91) 121),Z4598⟩,⟨⟨(R u4 Z973 4),(R (R Z7000 u30 30) u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2318,Z3373,(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5311,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1302,(R (R Z7762 u30 30) u64 64),Z1302,Z1302⟩,(R (R Z2713 u100 100) u120 120),Z3829⟩,⟨⟨(R Z517 u27 27),(R Z5583 u120 120),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u91 Z1597 91),(R u57 Z2928 57),Z4245⟩,⟨⟨Z718,(R Z5870 u120 120),Z718,Z718⟩,(R u106 Z2166 106),Z3101,Z4642⟩,⟨⟨(R u68 Z1013 68),Z7185,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2417,Z3443,Z5031⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5362 u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1375 91),(R (R Z7850 u64 64) u110 110),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u53 Z2736 53),Z3875⟩,⟨⟨(R u4 Z563 4),(R Z5686 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u106 Z1746 106),Z2946,Z4308⟩,⟨⟨Z758,(R (R Z6698 u64 64) u110 110),Z758,Z758⟩,Z2210,(R (R Z3182 u30 30) u64 64),(R Z4714 u120 120)⟩,⟨⟨(R u86 Z1104 86),(R Z7291 u64 64),(R u86 Z1104 86),(R u86 Z1104 86)⟩,(R u103 Z2447 103),Z3563,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5249 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1153 u31 31),(R Z7488 u64 64),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2602,Z3718⟩,⟨⟨(R u4 Z345 4),Z5415,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1447,(R u117 Z2784 117),Z4086⟩,⟨⟨(R u78 Z632 78),Z5809,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u117 (R u103 Z1913 103) 117),(R u57 Z3010 57),(R Z4482 u102 102)⟩,⟨⟨Z914,Z6917,Z914,Z914⟩,(R Z2267 u48 48),(R (R Z3312 u96 96) u120 120),Z4938⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5298,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,(R Z7683 u110 110),Z1235,Z1235⟩,Z2666,Z3776⟩,⟨⟨(R u65 Z431 65),Z5561,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u86 Z1535 86),(R Z2881 u64 64),Z4120⟩,⟨⟨(R u78 Z695 78),Z5835,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u57 Z2100 57),(R Z3074 u64 64),Z4610⟩,⟨⟨(R u4 Z982 4),(R Z7021 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2334,Z3384,(R Z4993 u102 102)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5332,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1314 u30 30),(R (R Z7768 u30 30) u64 64),(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u53 Z2721 53),Z3837⟩,⟨⟨(R u91 Z531 91),(R Z5672 u102 102),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u32 Z1623 32),(R u121 Z2932 121),Z4252⟩,⟨⟨Z742,(R Z6026 u64 64),Z742,Z742⟩,(R u106 Z2182 106),(R u57 (R u53 Z3110 53) 57),Z4648⟩,⟨⟨(R u53 Z1038 53),(R Z7201 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u112 Z2430 112),Z3470,Z5035⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5388,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u91 Z1381 91),(R u117 Z2740 117),Z3879⟩,⟨⟨(R u68 Z577 68),(R (R Z5698 u102 102) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1787 u39 39),(R u57 Z2951 57),Z4388⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z6730 u64 64),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,Z2222,(R Z3208 u110 110),Z4722⟩,⟨⟨(R u86 Z1114 86),(R Z7342 u64 64),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u112 (R u104 Z2489 104) 112),Z3591,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5257 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,(R Z7577 u64 64),Z1178,Z1178⟩,Z2610,Z3727⟩,⟨⟨(R u1 Z389 1),(R Z5524 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1471 u30 30) u31 31),(R u53 Z2808 53),Z4091⟩,⟨⟨Z637,Z5814,Z637,Z637⟩,(R Z1945 u40 40),(R u121 Z3027 121),(R Z4502 u102 102)⟩,⟨⟨(R u91 Z948 91),Z6943,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u112 Z2274 112),Z3337,Z4947⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5303 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z7696 u30 30) u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2672,Z3787⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5572,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R u78 Z1545 78),(R u57 Z2916 57),Z4218⟩,⟨⟨Z705,(R Z5858 u120 120),Z705,Z705⟩,(R u121 (R u106 Z2117 106) 121),Z3087,Z4620⟩,⟨⟨(R u4 Z989 4),(R Z7035 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2346 u110 110),Z3413,(R Z5001 u102 102)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5338,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1338,(R (R Z7795 u31 31) u64 64),Z1338,Z1338⟩,(R u53 Z2725 53),Z3859⟩,⟨⟨Z546,(R Z5677 u102 102),Z546,Z546⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u121 Z2936 121),Z4278⟩,⟨⟨Z747,(R Z6336 u110 110),Z747,Z747⟩,(R u106 Z2186 106),(R u121 (R u117 Z3136 117) 121),Z4690⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z7247 u64 64),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R u112 (R u103 Z2435 103) 112),Z3489,(R Z5047 u120 120)⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),Z5394,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,(R u91 Z1390 91),(R u117 Z2745 117),Z3883⟩,⟨⟨(R u68 Z589 68),(R (R Z5702 u102 102) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u103 Z1808 103),(R u121 (R u106 Z2975 106) 121),(R Z4405 u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z6845 u30 30),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2233,(R (R Z3233 u31 31) u64 64),Z4730⟩,⟨⟨(R u86 Z1119 86),(R (R Z7394 u64 64) u110 110),(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R u112 (R Z2503 u110 110) 112),Z3596,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5282,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z7640,Z1182,Z1182⟩,Z2635,Z3735⟩,⟨⟨(R u1 Z398 1),(R Z5530 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1495,(R u53 Z2821 53),Z4104⟩,⟨⟨(R u78 Z680 78),Z5826,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u104 (R u103 Z2008 103) 104),(R u121 Z3037 121),(R Z4510 u102 102)⟩,⟨⟨(R u91 Z958 91),Z6971,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2295,Z3353,Z4951⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5307 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7729 u64 64) u110 110),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2684,Z3823⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5579,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,(R u91 Z1592 91),(R u57 Z2921 57),(R Z4237 u120 120)⟩,⟨⟨Z710,(R Z5864 u120 120),Z710,Z710⟩,(R u121 Z2125 121),Z3096,(R Z4634 u120 120)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7141 u31 31) u110 110),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2371 u14 14) u42 42) u48 48),Z3424,Z5026⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R Z5357 u102 102),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨(R u91 Z1370 91),(R Z7831 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u53 Z2731 53),Z3866⟩,⟨⟨(R u4 Z555 4),(R Z5682 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1712,(R u121 Z2941 121),(R Z4300 u120 120)⟩,⟨⟨Z754,(R Z6592 u31 31),Z754,Z754⟩,Z2194,Z3158,Z4706⟩,⟨⟨(R u117 Z1064 117),(R Z7277 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u103 Z2441 103),Z3505,(R Z5051 u120 120)⟩⟩,⟨⟨⟨Z321,Z5405,Z321,Z321⟩,(R u32 Z1407 32),(R u117 Z2752 117),Z3970⟩,⟨⟨Z615,(R Z5707 u102 102),Z615,Z615⟩,(R u4 Z1828 4),(R u121 Z2979 121),Z4410⟩,⟨⟨(R Z887 u22 22),(R Z6883 u64 64),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2237,Z3258,Z4928⟩,⟨⟨(R u86 Z1125 86),(R (R Z7452 u30 30) u64 64),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R u121 (R u117 Z2544 117) 121),Z3617,Z5226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5232,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,(R Z7483 u110 110),Z1135,Z1135⟩,Z2581,Z3642⟩,⟨⟨(R u4 Z335 4),(R Z5412 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u91 Z1429 91),(R u53 Z2758 53),Z4060⟩,⟨⟨(R u78 Z628 78),Z5795,(R u78 Z628 78),(R u78 Z628 78)⟩,(R u53 Z1879 53),(R u57 Z3000 57),Z4418⟩,⟨⟨(R u86 Z901 86),(R Z6913 u110 110),(R u86 Z901 86),(R u86 Z901 86)⟩,Z2242,(R u112 Z3293 112),Z4934⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5289,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1205 u22 22),(R Z7666 u64 64),(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2662,Z3742⟩,⟨⟨(R u65 Z427 65),Z5556,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u86 Z1531 86),(R u117 Z2847 117),Z4117⟩,⟨⟨(R u78 Z689 78),(R Z5832 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,Z2083,Z3052,Z4604⟩,⟨⟨(R u4 Z976 4),(R (R Z7005 u31 31) u110 110),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2319,Z3375,Z4976⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5312,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1310 u30 30),(R (R Z7763 u30 30) u110 110),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R (R Z2715 u100 100) u120 120),Z3830⟩,⟨⟨(R u91 Z525 91),Z5584,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u91 Z1598 91),(R u57 Z2929 57),Z4246⟩,⟨⟨Z720,(R Z5871 u120 120),Z720,Z720⟩,(R u106 Z2171 106),Z3102,Z4644⟩,⟨⟨(R u68 Z1015 68),(R Z7187 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2420,Z3445,(R Z5032 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5382,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1377 91),(R (R Z7851 u64 64) u110 110),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u117 Z2737 117),Z3876⟩,⟨⟨(R u4 Z564 4),(R Z5693 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1761 u100 100) u102 102),(R u57 Z2947 57),Z4310⟩,⟨⟨(R u32 Z764 32),(R Z6708 u64 64),(R u32 Z764 32),(R u32 Z764 32)⟩,Z2212,(R Z3183 u30 30),(R Z4716 u120 120)⟩,⟨⟨(R u86 Z1105 86),(R Z7292 u64 64),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u112 (R u104 Z2485 104) 112),Z3564,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5250 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1163,(R Z7511 u64 64),Z1163,Z1163⟩,Z2607,Z3719⟩,⟨⟨(R u4 Z346 4),Z5416,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1464,(R u117 (R u86 Z2786 86) 117),Z4088⟩,⟨⟨(R u78 Z633 78),(R Z5811 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u117 Z1914 117),(R u57 Z3011 57),(R Z4490 u102 102)⟩,⟨⟨Z917,Z6929,Z917,Z917⟩,(R (R Z2268 u42 42) u48 48),Z3317,(R Z4940 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5299 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1242 57),(R (R Z7684 u64 64) u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2667,Z3778⟩,⟨⟨Z440,(R Z5562 u120 120),Z440,Z440⟩,(R u78 Z1536 78),(R Z2882 u40 40),Z4198⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5836,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u57 Z2102 57),(R Z3075 u64 64),Z4614⟩,⟨⟨(R u4 Z984 4),(R Z7030 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2342 u110 110),Z3385,(R Z4994 u102 102)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5335,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1326,(R (R Z7778 u31 31) u110 110),Z1326,Z1326⟩,(R u53 Z2722 53),Z3841⟩,⟨⟨(R u91 Z535 91),(R Z5674 u102 102),(R u91 Z535 91),(R u91 Z535 91)⟩,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u121 Z2933 121),Z4260⟩,⟨⟨Z743,(R Z6100 u64 64),Z743,Z743⟩,(R (R u106 Z2183 106) u110 110),(R u57 (R u53 Z3116 53) 57),Z4674⟩,⟨⟨(R u53 Z1041 53),(R Z7226 u64 64),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u112 (R u103 Z2432 103) 112),Z3471,(R Z5043 u120 120)⟩⟩,⟨⟨⟨Z225,Z5391,Z225,Z225⟩,(R u91 Z1384 91),(R u117 Z2741 117),Z3880⟩,⟨⟨(R u68 Z580 68),(R Z5699 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u103 Z1802 103),(R u57 Z2953 57),Z4392⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z6792 u64 64),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,Z2224,(R Z3209 u110 110),Z4724⟩,⟨⟨(R u86 Z1116 86),(R Z7352 u64 64),(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R u112 (R u104 Z2497 104) 112),Z3593,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5277,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R Z7587 u64 64),Z1179,Z1179⟩,Z2611,Z3729⟩,⟨⟨(R u1 Z392 1),(R Z5527 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1472 u30 30),(R u53 Z2810 53),Z4092⟩,⟨⟨Z639,Z5815,Z639,Z639⟩,(R Z1948 u40 40),(R u121 Z3028 121),(R Z4505 u102 102)⟩,⟨⟨Z950,(R Z6945 u64 64),Z950,Z950⟩,(R u112 (R u106 Z2280 106) 112),Z3339,(R Z4948 u120 120)⟩⟩,⟨⟨⟨Z88,Z5304,Z88,Z88⟩,⟨(R u121 Z1271 121),(R Z7702 u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2673,Z3789⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5575,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,(R u86 (R u78 Z1546 78) 86),(R u57 Z2917 57),Z4219⟩,⟨⟨Z706,Z5860,Z706,Z706⟩,(R u121 (R u106 Z2119 106) 121),Z3089,Z4626⟩,⟨⟨(R u4 Z990 4),(R Z7036 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2347,Z3417,Z5021⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5339,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1339,(R Z7817 u64 64),Z1339,Z1339⟩,(R u53 Z2726 53),Z3860⟩,⟨⟨(R u4 Z548 4),(R Z5678 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u121 Z2937 121),Z4280⟩,⟨⟨Z748,(R Z6492 u64 64),Z748,Z748⟩,(R (R u106 Z2187 106) u110 110),(R u121 (R u117 Z3142 117) 121),Z4692⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z7256 u30 30) u64 64),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R u112 (R u103 Z2436 103) 112),Z3491,Z5048⟩⟩,⟨⟨⟨(R u86 (R u78 Z262 78) 86),Z5395,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,(R u91 Z1391 91),(R u117 Z2747 117),Z3884⟩,⟨⟨(R u68 Z592 68),(R (R Z5703 u102 102) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1815 u100 100),(R u121 Z2976 121),(R Z4406 u120 120)⟩,⟨⟨Z859,(R (R Z6847 u30 30) u64 64),Z859,Z859⟩,Z2234,(R (R Z3234 u31 31) u64 64),Z4732⟩,⟨⟨(R u86 Z1122 86),(R Z7396 u64 64),(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R u57 (R u53 Z2512 53) 57),Z3613,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1190 32),(R Z7642 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2639,Z3737⟩,⟨⟨(R u1 Z405 1),(R Z5531 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1496,(R u117 Z2843 117),(R Z4108 u120 120)⟩,⟨⟨(R u78 Z681 78),(R Z5828 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u104 (R u103 Z2010 103) 104),(R u121 (R u91 Z3038 91) 121),(R Z4512 u102 102)⟩,⟨⟨(R u91 Z961 91),(R Z6981 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2299,Z3355,(R Z4967 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5308 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2694,Z3826⟩,⟨⟨Z493,Z5580,Z493,Z493⟩,Z1593,(R u57 Z2922 57),(R Z4238 u120 120)⟩,⟨⟨Z712,Z5866,Z712,Z712⟩,(R u121 Z2126 121),Z3098,(R Z4636 u120 120)⟩,⟨⟨(R u68 Z1008 68),(R Z7171 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2401,Z3425,Z5027⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5359 u102 102) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1372 91),(R Z7843 u110 110),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u53 Z2732 53),Z3868⟩,⟨⟨(R u4 Z557 4),(R (R Z5683 u102 102) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,(R Z1734 u42 42),(R u121 Z2942 121),Z4302⟩,⟨⟨Z755,(R Z6626 u64 64),Z755,Z755⟩,Z2196,(R Z3179 u64 64),Z4708⟩,⟨⟨(R u117 Z1065 117),(R Z7286 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u103 Z2442 103),Z3538,(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R u103 Z322 103),Z5406,(R u103 Z322 103),(R u103 Z322 103)⟩,Z1409,Z2753,Z4054⟩,⟨⟨Z619,Z5791,Z619,Z619⟩,(R u4 Z1833 4),(R u121 (R u106 Z2980 106) 121),Z4412⟩,⟨⟨Z888,(R Z6900 u64 64),Z888,Z888⟩,Z2238,Z3259,Z4929⟩,⟨⟨(R u86 Z1126 86),(R (R Z7457 u31 31) u110 110),(R u86 Z1126 86),(R u86 Z1126 86)⟩,(R u121 (R u117 Z2550 117) 121),Z3619,Z5227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5233,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1136,(R (R Z7485 u64 64) u110 110),Z1136,Z1136⟩,Z2582,Z3647⟩,⟨⟨(R u4 Z339 4),(R Z5413 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u91 Z1430 91),(R u53 Z2759 53),Z4068⟩,⟨⟨(R u78 Z629 78),(R Z5807 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u117 (R u103 Z1909 103) 117),(R u57 Z3001 57),Z4420⟩,⟨⟨(R u86 Z903 86),Z6914,(R u86 Z903 86),(R u86 Z903 86)⟩,Z2252,(R u112 Z3296 112),Z4935⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5290,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1209 86),(R Z7672 u64 64),(R u86 Z1209 86),(R u86 Z1209 86)⟩,Z2663,Z3749⟩,⟨⟨(R u65 Z428 65),Z5557,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u78 Z1532 78),(R u117 (R u103 Z2848 103) 117),Z4118⟩,⟨⟨(R u78 Z690 78),(R Z5833 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,(R u57 Z2095 57),Z3072,(R Z4606 u120 120)⟩,⟨⟨(R u4 Z978 4),(R (R Z7008 u31 31) u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2320,Z3380,Z4977⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5328 u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1311 u30 30),(R (R (R Z7765 u30 30) u64 64) u110 110),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R (R Z2717 u100 100) u120 120),Z3833⟩,⟨⟨Z526,Z5585,Z526,Z526⟩,Z1599,(R u121 Z2930 121),Z4248⟩,⟨⟨Z723,Z5872,Z723,Z723⟩,(R u106 Z2177 106),Z3103,Z4646⟩,⟨⟨(R u68 Z1016 68),(R Z7198 u110 110),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u112 Z2428 112),Z3446,Z5033⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5386 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1378 91),(R Z7852 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u117 Z2738 117),Z3877⟩,⟨⟨(R u4 Z566 4),(R (R Z5694 u102 102) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1765,(R u57 Z2948 57),Z4312⟩,⟨⟨(R u32 Z766 32),(R Z6710 u64 64),(R u32 Z766 32),(R u32 Z766 32)⟩,Z2215,(R Z3205 u110 110),(R Z4718 u120 120)⟩,⟨⟨(R u86 Z1110 86),Z7304,(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u112 Z2486 112),Z3566,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5254 u102 102) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1176,(R (R Z7527 u30 30) u110 110),Z1176,Z1176⟩,Z2608,Z3725⟩,⟨⟨(R u4 Z351 4),Z5417,(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R Z1469 u30 30) u31 31),(R u117 (R u86 Z2788 86) 117),Z4089⟩,⟨⟨(R u78 Z634 78),(R Z5812 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u117 Z1917 117),(R u57 Z3013 57),(R (R Z4498 u102 102) u120 120)⟩,⟨⟨(R Z938 u27 27),(R Z6931 u64 64),(R Z938 u27 27),(R Z938 u27 27)⟩,(R u112 (R u106 Z2269 106) 112),Z3325,Z4943⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5300,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z7686 u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2668,Z3780⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5564,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u86 (R u78 Z1543 78) 86),(R (R Z2883 u40 40) u64 64),Z4199⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5837,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R u121 (R u106 Z2112 106) 121),(R Z3078 u64 64),Z4616⟩,⟨⟨(R u4 Z986 4),(R Z7031 u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2344 u110 110),Z3386,(R (R Z4998 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5336 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1335,(R (R Z7791 u31 31) u110 110),Z1335,Z1335⟩,(R u53 Z2723 53),Z3854⟩,⟨⟨(R u91 Z538 91),(R Z5675 u102 102),(R u91 Z538 91),(R u91 Z538 91)⟩,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R u121 Z2934 121),(R Z4266 u102 102)⟩,⟨⟨Z744,(R Z6280 u110 110),Z744,Z744⟩,(R (R u106 Z2184 106) u110 110),(R u57 (R u53 Z3122 53) 57),(R Z4678 u120 120)⟩,⟨⟨(R u53 Z1043 53),(R Z7237 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u112 Z2433 112),Z3472,Z5045⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),Z5392,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,(R u91 Z1386 91),(R u117 Z2742 117),Z3881⟩,⟨⟨(R u68 Z581 68),(R Z5700 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u103 Z1803 103),(R u57 Z2955 57),Z4402⟩,⟨⟨(R u1 Z814 1),Z6827,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2228,Z3211,Z4726⟩,⟨⟨(R u86 Z1117 86),(R (R Z7361 u30 30) u64 64),(R u86 Z1117 86),(R u86 Z1117 86)⟩,(R u112 (R u104 Z2498 104) 112),Z3594,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5280,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R (R Z7593 u30 30) u110 110),Z1180,Z1180⟩,Z2623,Z3732⟩,⟨⟨(R u1 Z395 1),(R (R Z5528 u102 102) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1473 u31 31),(R u53 Z2817 53),Z4098⟩,⟨⟨Z651,Z5816,Z651,Z651⟩,Z1949,(R u121 (R u91 Z3029 91) 121),(R Z4506 u102 102)⟩,⟨⟨(R u91 Z952 91),(R Z6958 u64 64),(R u91 Z952 91),(R u91 Z952 91)⟩,(R u112 (R u106 Z2281 106) 112),Z3341,Z4949⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5305,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7704 u31 31) u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2677,Z3801⟩,⟨⟨(R u78 Z478 78),(R Z5577 u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,(R u91 Z1590 91),(R u57 Z2918 57),Z4220⟩,⟨⟨Z707,Z5862,Z707,Z707⟩,(R u121 Z2121 121),Z3093,Z4628⟩,⟨⟨(R u68 Z999 68),(R Z7117 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2356,Z3420,Z5024⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5354 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1340,(R Z7827 u110 110),Z1340,Z1340⟩,(R u53 Z2728 53),Z3861⟩,⟨⟨(R u4 Z551 4),(R Z5679 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u1 Z1663 1),(R u121 Z2938 121),Z4282⟩,⟨⟨Z750,(R (R Z6556 u30 30) u110 110),Z750,Z750⟩,(R (R u106 Z2188 106) u110 110),(R u121 (R u117 Z3148 117) 121),(R Z4694 u120 120)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z7261 u31 31) u110 110),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R u112 Z2437 112),Z3493,Z5049⟩⟩,⟨⟨⟨Z302,Z5396,Z302,Z302⟩,(R u91 Z1393 91),(R u117 Z2748 117),Z3885⟩,⟨⟨Z599,(R (R Z5704 u102 102) u120 120),Z599,Z599⟩,(R u4 Z1822 4),(R u121 Z2977 121),(R Z4407 u120 120)⟩,⟨⟨Z864,(R (R Z6852 u31 31) u110 110),Z864,Z864⟩,Z2235,(R (R Z3235 u31 31) u64 64),Z4921⟩,⟨⟨(R u86 Z1123 86),(R Z7433 u64 64),(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R u57 (R u53 Z2518 53) 57),Z3614,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1191 32),(R (R Z7651 u30 30) u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2649,Z3738⟩,⟨⟨(R u65 Z415 65),Z5553,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1497,(R u117 (R u103 Z2844 103) 117),Z4112⟩,⟨⟨(R u78 Z683 78),Z5829,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u104 (R u103 Z2012 103) 104),(R u121 Z3039 121),Z4590⟩,⟨⟨Z966,Z6989,Z966,Z966⟩,Z2302,Z3357,Z4970⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5309 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z7747 u30 30) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2701,Z3827⟩,⟨⟨(R Z514 u27 27),(R Z5581 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1595,(R u57 Z2926 57),(R Z4239 u120 120)⟩,⟨⟨Z714,Z5868,Z714,Z714⟩,(R u121 Z2128 121),Z3099,Z4638⟩,⟨⟨(R u68 Z1010 68),(R Z7172 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2413,Z3427,Z5028⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5360 u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1373 91),(R (R Z7845 u64 64) u110 110),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u53 Z2734 53),Z3873⟩,⟨⟨(R u4 Z560 4),(R Z5684 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1735,(R u121 Z2944 121),Z4304⟩,⟨⟨Z756,(R Z6676 u110 110),Z756,Z756⟩,Z2198,(R (R Z3180 u30 30) u64 64),(R Z4710 u120 120)⟩,⟨⟨(R u117 Z1067 117),(R Z7287 u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u103 Z2444 103),Z3540,(R Z5053 u120 120)⟩⟩,⟨⟨⟨(R u103 Z323 103),Z5407,(R u103 Z323 103),(R u103 Z323 103)⟩,(R u32 Z1413 32),(R u53 Z2754 53),Z4055⟩,⟨⟨(R Z620 u14 14),(R Z5792 u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u4 Z1834 4),(R u121 Z2981 121),Z4413⟩,⟨⟨(R u86 Z891 86),Z6901,(R u86 Z891 86),(R u86 Z891 86)⟩,Z2239,Z3260,Z4931⟩,⟨⟨(R u86 Z1127 86),(R Z7458 u31 31),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u121 (R u117 Z2551 117) 121),Z3620,Z5229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5234,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1151 u31 31),(R Z7487 u64 64),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2601,Z3675⟩,⟨⟨(R u4 Z340 4),(R Z5414 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1446 u96 96),(R u53 Z2761 53),(R Z4076 u102 102)⟩,⟨⟨(R u78 Z631 78),Z5808,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u117 (R u103 Z1911 103) 117),(R u57 Z3002 57),(R Z4478 u102 102)⟩,⟨⟨(R u86 Z908 86),(R Z6916 u64 64),(R u86 Z908 86),(R u86 Z908 86)⟩,(R (R Z2264 u42 42) u48 48),(R u112 Z3302 112),Z4936⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5291,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R Z7681 u64 64),(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R (R Z1233 u72 72) u96 96) u120 120)⟩,Z2665,Z3756⟩,⟨⟨(R u65 Z430 65),Z5558,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u86 (R u78 Z1534 78) 86),(R (R Z2880 u40 40) u64 64),Z4119⟩,⟨⟨(R u78 Z692 78),(R Z5834 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u57 Z2097 57),(R Z3073 u64 64),(R Z4608 u120 120)⟩,⟨⟨(R u4 Z980 4),(R Z7015 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2321,Z3382,Z4978⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5331,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1313 u30 30),(R (R Z7767 u30 30) u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R Z2718 u100 100) u120 120),Z3835⟩,⟨⟨(R u91 Z529 91),Z5586,(R u91 Z529 91),(R u91 Z529 91)⟩,(R Z1603 u96 96),(R u121 Z2931 121),Z4250⟩,⟨⟨Z734,(R Z6016 u110 110),Z734,Z734⟩,(R u106 Z2178 106),Z3104,Z4647⟩,⟨⟨Z1023,Z7199,Z1023,Z1023⟩,(R u112 (R u103 Z2429 103) 112),Z3469,Z5034⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5387,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u91 Z1379 91),(R u117 Z2739 117),Z3878⟩,⟨⟨(R u68 Z574 68),(R Z5695 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1779,(R u57 Z2950 57),(R Z4376 u102 102)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6712 u64 64),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,Z2219,Z3206,(R Z4720 u120 120)⟩,⟨⟨(R u86 Z1113 86),(R Z7306 u64 64),(R u86 Z1113 86),(R u86 Z1113 86)⟩,(R u112 (R u104 Z2488 104) 112),Z3589,(R Z5196 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5256 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1177,(R (R Z7530 u30 30) u64 64),Z1177,Z1177⟩,Z2609,Z3726⟩,⟨⟨Z387,(R Z5523 u102 102),Z387,Z387⟩,(R (R Z1470 u30 30) u31 31),(R u53 Z2807 53),Z4090⟩,⟨⟨(R u78 Z635 78),(R Z5813 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,Z1942,(R u121 Z3026 121),(R (R Z4500 u102 102) u120 120)⟩,⟨⟨(R u91 Z945 91),(R Z6942 u110 110),(R u91 Z945 91),(R u91 Z945 91)⟩,(R u106 Z2271 106),Z3331,Z4944⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5301,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1268 121),(R Z7687 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2671,Z3784⟩,⟨⟨(R Z464 u42 42),Z5565,(R Z464 u42 42),(R Z464 u42 42)⟩,(R u86 Z1544 86),(R u57 Z2914 57),Z4200⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5855,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,(R u121 (R u106 Z2115 106) 121),Z3083,Z4618⟩,⟨⟨(R u4 Z987 4),(R (R Z7033 u64 64) u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2345 u110 110),Z3412,(R Z5000 u102 102)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5337,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1337,(R (R (R Z7793 u31 31) u64 64) u110 110),Z1337,Z1337⟩,(R u53 Z2724 53),Z3858⟩,⟨⟨Z541,(R (R Z5676 u102 102) u120 120),Z541,Z541⟩,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u121 Z2935 121),(R Z4268 u102 102)⟩,⟨⟨Z745,Z6284,Z745,Z745⟩,(R (R u106 Z2185 106) u110 110),(R u57 (R u53 Z3123 53) 57),Z4686⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z7245,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R u112 Z2434 112),Z3488,Z5046⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5393 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u91 Z1389 91),(R u117 Z2744 117),Z3882⟩,⟨⟨(R u68 Z583 68),(R Z5701 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1805,(R u121 Z2974 121),Z4404⟩,⟨⟨(R u65 Z840 65),(R Z6828 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2230,(R Z3232 u64 64),Z4728⟩,⟨⟨(R u86 Z1118 86),(R Z7367 u31 31),(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R u112 (R u104 Z2500 104) 112),Z3595,(R Z5204 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5281 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R (R Z7596 u30 30) u64 64),Z1181,Z1181⟩,Z2634,Z3733⟩,⟨⟨(R u1 Z396 1),(R Z5529 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1476,(R u53 Z2819 53),Z4102⟩,⟨⟨(R u78 Z679 78),(R Z5824 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u104 (R u103 Z2007 103) 104),(R u121 Z3036 121),(R Z4508 u102 102)⟩,⟨⟨(R u91 Z954 91),(R Z6970 u64 64),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u106 Z2284 106),Z3352,Z4950⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5306,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7717 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2683,Z3806⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5578,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,(R u91 Z1591 91),(R u57 Z2920 57),Z4222⟩,⟨⟨Z709,(R Z5863 u120 120),Z709,Z709⟩,(R u121 Z2123 121),Z3094,Z4630⟩,⟨⟨(R u68 Z1004 68),(R (R Z7136 u30 30) u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3422,(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5355 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1368 91),(R (R Z7829 u64 64) u110 110),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u53 Z2729 53),Z3862⟩,⟨⟨(R u4 Z554 4),(R Z5681 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u65 Z1689 65),(R u121 Z2940 121),Z4284⟩,⟨⟨Z753,(R (R Z6568 u30 30) u64 64),Z753,Z753⟩,Z2189,(R u121 (R u117 Z3149 117) 121),Z4700⟩,⟨⟨(R u117 Z1062 117),(R (R Z7264 u31 31) u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u103 Z2438 103),Z3498,Z5050⟩⟩,⟨⟨⟨(R Z303 u39 39),(R Z5404 u120 120),(R Z303 u39 39),(R Z303 u39 39)⟩,Z1394,(R u117 Z2751 117),Z3886⟩,⟨⟨Z611,(R Z5705 u102 102),Z611,Z611⟩,(R u4 Z1827 4),(R u121 (R u106 Z2978 106) 121),(R Z4408 u120 120)⟩,⟨⟨(R Z885 u22 22),(R (R Z6880 u64 64) u110 110),(R Z885 u22 22),(R Z885 u22 22)⟩,Z2236,Z3247,Z4923⟩,⟨⟨(R u86 Z1124 86),Z7441,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R u121 (R u117 Z2538 117) 121),Z3615,(R Z5223 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5287,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1200 32),(R Z7657 u31 31),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2660,Z3739⟩,⟨⟨(R u65 Z418 65),Z5554,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1498,(R u117 Z2845 117),Z4114⟩,⟨⟨(R u78 Z684 78),Z5830,(R u78 Z684 78),(R u78 Z684 78)⟩,(R u104 (R u103 Z2013 103) 104),(R u121 (R u91 Z3040 91) 121),Z4592⟩,⟨⟨Z970,(R Z6991 u64 64),Z970,Z970⟩,Z2316,Z3372,Z4974⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5310,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1288,(R (R Z7753 u30 30) u64 64),Z1288,Z1288⟩,Z2707,Z3828⟩,⟨⟨Z515,(R Z5582 u120 120),Z515,Z515⟩,(R u91 Z1596 91),(R u57 Z2927 57),Z4242⟩,⟨⟨Z716,(R Z5869 u120 120),Z716,Z716⟩,(R u106 Z2164 106),Z3100,Z4641⟩,⟨⟨(R u68 Z1012 68),Z7173,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2414,Z3430,Z5030⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5361 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1374 91),(R Z7847 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u53 Z2735 53),Z3874⟩,⟨⟨(R u4 Z561 4),(R Z5685 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1736 u42 42),(R u121 Z2945 121),Z4306⟩,⟨⟨Z757,(R (R Z6697 u64 64) u110 110),Z757,Z757⟩,Z2207,(R (R Z3181 u30 30) u64 64),(R Z4712 u120 120)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7289 u64 64) u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u103 Z2445 103),Z3550,Z5054⟩⟩,⟨⟨⟨(R u103 Z327 103),Z5409,(R u103 Z327 103),(R u103 Z327 103)⟩,(R u91 Z1422 91),(R u53 Z2755 53),Z4056⟩,⟨⟨(R Z621 u14 14),Z5793,(R Z621 u14 14),(R Z621 u14 14)⟩,(R u4 Z1838 4),(R u121 (R u106 Z2982 106) 121),Z4414⟩,⟨⟨(R u86 Z895 86),Z6902,(R u86 Z895 86),(R u86 Z895 86)⟩,Z2240,Z3261,Z4932⟩,⟨⟨(R u86 Z1128 86),(R (R Z7460 u31 31) u64 64),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2560,Z3633,Z5230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18798 ok18798)

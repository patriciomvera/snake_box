import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s27471 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 139646433361948) (lf 56628540153895) (lf 56628540153895)) (node (lf 139650796011694) (lf 1022413881831981068) (lf 139650796011694) (lf 139650796011694)) (node (lf 1876069) (lf 8117396136133673811988) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 8926167068) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 8264952087519248678956) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 1022418281623388198) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 7010510430214329516058) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 102263641767994) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 927840486801653812) (lf 12550824099) (lf 12550824099)) (node (lf 8781587041621250719886) (lf 6493947545257412608012) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114710206) (lf 8117450188125295378468) (lf 17114710206) (lf 17114710206))) (node (node (lf 33537051025429) (lf 102258473943068) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648923) (lf 8265105227498765598796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 7231817309306648477710) (lf 1810587) (lf 1810587)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 1026919677798285342) (lf 3825541159) (lf 3825541159)) (node (lf 499745) (lf 1022425976594284558) (lf 499745) (lf 499745)) (node (lf 108203214782563847118798918) (lf 8560280123490093989908) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891447050372) (lf 100064484048926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 1008900880974118956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695947) (lf 1044959919931719728) (lf 1695947) (lf 1695947)) (node (lf 17114718383) (lf 8117459189826991996954) (lf 17114718383) (lf 17114718383))) (node (node (lf 98966046916740) (lf 113258624057422) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447573) (lf 9371783759039157452854) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229322190992) (lf 8117288045344570212364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3383707) (lf 8117450194722365145136) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 1144009971319816220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 9298167932724164952142) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718491165) (lf 7010555459613533536270) (lf 68725718491165) (lf 68725718491165)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 1008918473160097822) (lf 15637815465) (lf 15637815465)) (node (lf 125907840311491) (lf 1022421579084578838) (lf 125907840311491) (lf 125907840311491)) (node (lf 893027) (lf 7010483406417541988374) (lf 893027) (lf 893027))) (node (node (lf 927837190414786694) (lf 783720902222528556) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781505959783715651726) (lf 9372080991117006307372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 1022435875822960708) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566549) (lf 6936804522011184791584) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 1026943869403299936) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407757334) (lf 9372080996614564446262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 7674701295563557027852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195157) (lf 8117540273311982485564) (lf 3195157) (lf 3195157))) (node (node (lf 10551816850382935736334) (lf 1135009369000722460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 138551150198964) (lf 139646433362004) (lf 138551150198964) (lf 138551150198964)) (node (lf 139653010866382) (lf 5682272796012252938260) (lf 139653010866382) (lf 139653010866382)) (lf 3342661))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 1035951066443415582) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 1022421579755667488) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071986468854513834) (lf 7674701301061115166742) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14026940559) (lf 1144009971790233646) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 1008901981559586862) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12322920481182758551622) (lf 6051198665889813790732) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15571026104) (lf 8560145022098342395936) (lf 15571026104) (lf 15571026104))) (node (node (lf 12416458905) (lf 126452763590758) (lf 12416458905) (lf 12416458905)) (node (lf 12416639157) (lf 8486511182484352008250) (lf 12416639157) (lf 12416639157)) (node (lf 972895731106496662) (lf 5682272792713718054926) (lf 972895731106496662) (lf 972895731106496662)) (lf 3408159)) (node (node (lf 12013838499) (lf 139646433132572) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 1144037459111051360) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 6789122476433113088020) (lf 15101272273) (lf 15101272273)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1008900880973791262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358177) (lf 1022424876948422668) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 7969840197942238478356) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7453250302387237781643) (lf 123154228576284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 8264961094718503436332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 1022425978204897318) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 7674638252865355120666) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 1008905280094470196) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192783) (lf 7231817308207136849932) (lf 62128917192783) (lf 62128917192783)) (node (lf 1040497) (lf 6936804530807277813808) (lf 1040497) (lf 1040497))) (node (node (lf 51131384569883) (lf 138546786844700) (lf 51131384569883) (lf 51131384569883)) (node (lf 855787295844221082) (lf 9298167931624653324364) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1663131) (lf 6493974567954688507918) (lf 1663131) (lf 1663131)) (lf 3522861))) (node (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1008906378532012062) (lf 7046766629) (lf 7046766629)) (node (lf 401441) (lf 1022413882368851988) (lf 401441) (lf 401441)) (node (lf 128108608413863) (lf 6789095455934860443670) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 43432789811215) (lf 117656804573214) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510351) (lf 963864885774172204) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 1022421581634715708) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454063665) (lf 8560280126788628873242) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836371475) (lf 117656670355540) (lf 47830836371475) (lf 47830836371475)) (node (lf 846777897163571348) (lf 9298086854736732602422) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 5839167571) (lf 6936768482219049484300) (lf 5839167571) (lf 5839167571)) (node (lf 3260681) (lf 7674692312553558081592) (lf 3260681) (lf 3260681))) (node (node (lf 34636831121435) (lf 1026919677798285340) (lf 34636831121435) (lf 34636831121435)) (node (lf 4094074909) (lf 1144027563506401358) (lf 4094074909) (lf 4094074909)) (node (lf 139103322218701) (lf 7010609502809062080526) (lf 139103322218701) (lf 139103322218701)) (lf 3277113))) (node (node (node (lf 335897) (lf 3375485) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 1008919572671741982) (lf 3959791659) (lf 3959791659)) (node (lf 1026932878448541828) (lf 1022405086678351898) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 614443) (lf 7969714098252183502870) (lf 614443) (lf 614443))) (node (node (lf 2214731791) (lf 94567060602924) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 9297978763947629002798) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301325) (lf 1022435876628267088) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852433461) (lf 8117396142730743578656) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 123154362925152) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091751) (lf 9298077849736501100602) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 8117504218126684389388) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326229) (lf 8117459209618201296958) (lf 3326229) (lf 3326229))) (node (node (lf 6509830175) (lf 1008918473160097820) (lf 6509830175) (lf 6509830175)) (node (lf 4228341815) (lf 1035945569556414550) (lf 4228341815) (lf 4228341815)) (node (lf 53332555800609) (lf 8117243013746342936596) (lf 53332555800609) (lf 53332555800609)) (lf 3391821))) (node (node (node (lf 1646745) (lf 94567060045852) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 125351842578462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466157489772093574) (lf 1022435873407041568) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194605) (lf 8560226081394077073430) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 98964972896308) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1144009971320356910) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 7010429357724455305228) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072701) (lf 7674737335355692335136) (lf 2072701) (lf 2072701))) (node (node (lf 17044376608787) (lf 138547391594608) (lf 17044376608787) (lf 17044376608787)) (node (lf 12416622745) (lf 1026922977138868282) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 6936651389728249266190) (lf 48934106603545) (lf 48934106603545)) (lf 3522847)) (node (node (lf 55528894341157) (lf 1144031961552699420) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638307647519) (lf 9371981942711529554020) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890961569) (lf 7305631310497920057364) (lf 123709890961569) (lf 123709890961569)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 837765192095219742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228259873) (lf 1044959917515800588) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 7674728321559367811092) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 80999653353768227677749252) (lf 126452897726492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 8264979109117012951084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564335817) (lf 1022421580829409328) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 7010609509406131847194) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 1008918475777507404) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 9371981916323250487348) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901350691461298454544) (lf 6493974566855176880140) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1024097) (lf 7231970450385677025328) (lf 1024097) (lf 1024097))) (node (node (lf 33537319477261) (lf 918828887084204060) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 9371981929517390020684) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 7231844330904412749838) (lf 68725987057749) (lf 68725987057749)) (lf 3522863))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 927843783054671902) (lf 11342766245) (lf 11342766245)) (node (lf 13624713411) (lf 1022424877485293588) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7305604289999667413014) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723237347941498886) (lf 126452897726494) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 1008900882047959084) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551661581) (lf 1022435875286089788) (lf 59928551661581) (lf 59928551661581)) (node (lf 811059) (lf 7010510433512864399392) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 9060614228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 8117360102938608271372) (lf 48933972369477) (lf 48933972369477)) (node (lf 3244301) (lf 7674701321951836094524) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 1144013269854748700) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107741) (lf 1026943867054456916) (lf 8389107741) (lf 8389107741)) (node (lf 2089185) (lf 7674701296663068655630) (lf 2089185) (lf 2089185)) (lf 3440955))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 125351037141022) (lf 11611234467) (lf 11611234467)) (node (lf 56630687899719) (lf 1022424877887946778) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941707) (lf 7674638250666331865110) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 837765197128482862) (lf 3288473613) (lf 3288473613)) (node (lf 7583703087) (lf 837765195719196718) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 5460875833932270125068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798679) (lf 7969840204539308245024) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 1144037459580928096) (lf 5973155865) (lf 5973155865)) (node (lf 855785096552530086) (lf 927843785336537146) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384979) (lf 5534689832924518449166) (lf 14564384979) (lf 14564384979)) (node (lf 3277079) (lf 8117540274411494113342) (lf 3277079) (lf 3277079))) (node (node (lf 123156108083344) (lf 1144026463994478620) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228309039) (lf 9372081014206750490710) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 6936669407425293664276) (lf 6510288977) (lf 6510288977)) (lf 3359055))) (node (node (node (lf 1006739467) (lf 98965106622492) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 138546787516446) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416071) (lf 1022413883442593828) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 7010483408616565243930) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 100064618512438) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 837768494254080052) (lf 3691405347) (lf 3691405347)) (node (lf 14027448463) (lf 7969660049559096819724) (lf 14027448463) (lf 14027448463)) (node (lf 16980476124) (lf 8117504229121800667168) (lf 16980476124) (lf 16980476124))) (node (node (lf 12550627475) (lf 139646433361927) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 1144016568390123578) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272279) (lf 7674521152677973508110) (lf 15101272279) (lf 15101272279)) (lf 3178789)) (node (node (lf 99517413499043) (lf 1135030259721961500) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309487) (lf 1135033558256975974) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 8560009907512451268628) (lf 1859683) (lf 1859683)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1144009971319816222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4094107681) (lf 1022413881966198798) (lf 4094107681) (lf 4094107681)) (node (lf 1044961022799544484) (lf 7969930269934786052116) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112711552835723) (lf 138547525812252) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 8265060173910305767468) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214411) (lf 1022431476434206768) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 7674701303260138422298) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371656237060) (lf 1144026464464650316) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973740197) (lf 7600896327959819272246) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 7231844329804901122060) (lf 123709085556881) (lf 123709085556881)) (node (lf 3416479) (lf 7674701315354766327856) (lf 3416479) (lf 3416479))) (node (node (lf 51129237020685) (lf 1144008871808172060) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107771) (lf 1008919572671791182) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057693) (lf 8117288046444081840142) (lf 68725987057693) (lf 68725987057693)) (lf 3473717))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 102262098051102) (lf 11879653541) (lf 11879653541)) (node (lf 8338874188302428700867) (lf 1044959918052671508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 6125039690877872898070) (lf 15638257893) (lf 15638257893))) (node (node (lf 113811198697611) (lf 138547525812254) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 9371972904725949218860) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1022438074443595838) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 7674638256163890004000) (lf 1859763) (lf 1859763))) (node (node (lf 963870386017198214) (lf 1135024762768031830) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772698647) (lf 1026920778115612726) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 7010609501709550452748) (lf 64327403610181) (lf 64327403610181)) (node (lf 3211535) (lf 8117450201319434911804) (lf 3211535) (lf 3211535))) (node (node (lf 86440483642843358226989070) (lf 1135007169977434140) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139100906021045) (lf 1144037459110920276) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761487) (lf 8117450176030667472910) (lf 1761487) (lf 1761487)) (lf 3350935))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 1008923970718318622) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821732469624815622) (lf 1022408385615937568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 7969822184643240591382) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 1035923580733145134) (lf 5436219409) (lf 5436219409)) (node (lf 97318524526761) (lf 9371864819434403758126) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854107422429315212) (lf 7674485122781442850828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1900760) (lf 7305766425083811184672) (lf 1900760) (lf 1900760))) (node (node (lf 14563877015) (lf 125353386180708) (lf 14563877015) (lf 14563877015)) (node (lf 855784546461073558) (lf 8265105217603160948794) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441649815) (lf 6936642382528994508814) (lf 119311441649815) (lf 119311441649815)) (node (lf 3375389) (lf 7969930297422576746566) (lf 3375389) (lf 3375389))) (node (node (lf 123156108083344) (lf 1144027563506122780) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341871) (lf 1035951067114553440) (lf 8523341871) (lf 8523341871)) (node (lf 12986944727638820388896) (lf 8117261028144852451348) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490127))) (node (node (node (lf 10403029131) (lf 112159112134684) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 8264925065921484406828) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286981) (lf 1022431475628900388) (lf 5973286981) (lf 5973286981)) (node (lf 15906676941) (lf 7969714100451206758426) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1135007170581987382) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8265060178308352278580) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 6124994649384040972300) (lf 16040714439) (lf 16040714439)) (node (lf 139104060407996) (lf 6936768495413189017636) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 18143888236557) (lf 1144052852877934716) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559987) (lf 9371873843126332932172) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272217) (lf 6493947546356924235790) (lf 15101272217) (lf 15101272217)) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 126451354222620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015844192430) (lf 1022398488668962828) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876195) (lf 7231916391796985692180) (lf 1876195) (lf 1876195)) (lf 3539287))))) (node (node (node (node (node (lf 286731) (lf 3342681) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1144052852273938460) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 1022418279878557708) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 7010609506107596963860) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624270987) (lf 9060384796) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 9297969755648862617644) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 1022420480646676518) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413527748780) (lf 8117315074638915878938) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 1008908580038639674) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1008905279020630068) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 6789095450437302304780) (lf 1712209) (lf 1712209)) (node (lf 8523849841) (lf 8560226089090658467876) (lf 8523849841) (lf 8523849841))) (node (node (lf 51129237069845) (lf 113254932398108) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911276699) (lf 963882477960216652) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832787611) (lf 7305604285601620901902) (lf 14832787611) (lf 14832787611)) (lf 3391789))) (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 98963563118622) (lf 7046766631) (lf 7046766631)) (node (lf 3825606689) (lf 1022431474152505358) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798886) (lf 5903651740395191353366) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891648401540) (lf 112159112134686) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 94565516869676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663171) (lf 1022420481854636088) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 8117504225823265783834) (lf 16040714415) (lf 16040714415))) (node (node (lf 98966248267908) (lf 1135020364721520718) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716973625493) (lf 918834387058524214) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322158224) (lf 8117306059743079727116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178761) (lf 8117504237917893689392) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 837768490630152220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 9371954909019137376334) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305037) (lf 7674638246268285353998) (lf 15101305037) (lf 15101305037)) (lf 3473719))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 112157702848542) (lf 15637881001) (lf 15637881001)) (node (lf 918844288368394372) (lf 1022424877619511318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892971) (lf 7231844335302459260950) (lf 892971) (lf 892971))) (node (node (lf 927837190347636870) (lf 837764097616855084) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 9371756733043346669614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 1022438074846249028) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566517) (lf 7010591498306157215776) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1035951068523839584) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 7600977394952135344186) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 8117423153333391573004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227925) (lf 8560280145480326545468) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 1144016568389681180) (lf 1318945) (lf 1318945)) (node (lf 138551150198956) (lf 1144052852273938516) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843297) (lf 5903633724897170210836) (lf 1843297) (lf 1843297)) (lf 3211591))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 123152819290142) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 1022424878290599968) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 7969849206241004863510) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 1144009971924451374) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 9298167915131978907694) (lf 97318457409680) (lf 97318457409680)) (node (lf 12322920481182758551566) (lf 6493920523659648335884) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1024123) (lf 7674728328156437577760) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 126452897808486) (lf 14563942553) (lf 14563942553)) (node (lf 12416639145) (lf 1008908578629353530) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 5903633721598635327502) (lf 1777753) (lf 1777753)) (lf 3440927)) (node (node (lf 12013854883) (lf 1008923970718318620) (lf 12013854883) (lf 12013854883)) (node (lf 34638576082975) (lf 9372081019704308629600) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272225) (lf 6936696429023057936404) (lf 15101272225) (lf 15101272225)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 94565516541982) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228325425) (lf 1022425976460066828) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 8117414150532183326740) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155085) (lf 123154362794012) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 819749697698054188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399365) (lf 1022431475763118118) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 8117360110635189665818) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 112159112200268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 9298167918430513791028) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192781) (lf 7674539165976971395084) (lf 62128917192781) (lf 62128917192781)) (node (lf 1040481) (lf 7010591507102250238000) (lf 1040481) (lf 1040481))) (node (node (lf 18143888187405) (lf 139646432690204) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844155546) (lf 9371954907919625748556) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120960373571738) (lf 6789122473134578204686) (lf 120960373571738) (lf 120960373571738)) (lf 3408175))) (node (node (node (lf 303109) (lf 3391851) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 100063074762782) (lf 3825606697) (lf 3825606697)) (node (lf 11806195463340117327904) (lf 1022418280415428628) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1071984270166999238) (lf 6936669408524805292054) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 43433863667727) (lf 123154228576286) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 9371909854331165917228) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 1022424880169648188) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583965233) (lf 6789140497428692369440) (lf 7583965233) (lf 7583965233))) (node (node (lf 47832447049751) (lf 117656804573268) (lf 47832447049751) (lf 47832447049751)) (node (lf 828761849185206420) (lf 1008906378532257846) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761491) (lf 7010555458514021908492) (lf 1761491) (lf 1761491)) (node (lf 3293449) (lf 7674701319752812838968) (lf 3293449) (lf 3293449))) (node (node (lf 18144022421519) (lf 1035926877187244060) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107765) (lf 9372081009808703979598) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 8117414147233648443406) (lf 138553499295948) (lf 138553499295948)) (lf 3309881))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 3154468899) (lf 1035941170838618142) (lf 3154468899) (lf 3154468899)) (node (lf 1026932878649892996) (lf 1022413882771505178) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 109412288176133264657432618) (lf 8117288050842128351254) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 1135001673023848492) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 9371765740242601426990) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323533) (lf 1022438075651555408) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800679) (lf 7010609512704666730528) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1135030260326170720) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091735) (lf 9371864826031473524794) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 8560226075896518934540) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162391) (lf 7969930293024530235454) (lf 3162391) (lf 3162391))) (node (node (lf 6509830173) (lf 1026932871938015260) (lf 6509830173) (lf 6509830173)) (node (lf 4228341807) (lf 9371981935014948159574) (lf 4228341807) (lf 4228341807)) (node (lf 6510321745) (lf 5903651739295679725588) (lf 6510321745) (lf 6510321745)) (lf 3440973))) (node (node (node (lf 1646761) (lf 95666437472284) (lf 1646761) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 1144039658134208542) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489704943750) (lf 1022438072430329888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 6493974574551758274586) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 1135006071070359604) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 9372080992216517935150) (lf 3691421747) (lf 3691421747)) (node (lf 14027448519) (lf 7231790286609372577804) (lf 14027448519) (lf 14027448519)) (node (lf 8389369917) (lf 7969885240535582031904) (lf 8389369917) (lf 8389369917))) (node (node (lf 17044376608779) (lf 138547525812336) (lf 17044376608779) (lf 17044376608779)) (node (lf 833265998702641304) (lf 1035930176393625658) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103971162662587912732344344) (lf 7010438366023221690382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178785)) (node (node (lf 88253503491431971867082756) (lf 1026943867054456860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 1135032458745348196) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890896033) (lf 7674566191972782178324) (lf 123709890896033) (lf 123709890896033)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1008901980485435422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 516145) (lf 1022399588314824718) (lf 516145) (lf 516145)) (node (lf 1062977070778040516) (lf 7969876226739257507860) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81000833945388945089052676) (lf 8926396444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 837764096207568940) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 1022424879364341808) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 7674692296060883664922) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 112159112429644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 1135006070466281524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901350691461164236816) (lf 6789122472035066576908) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 925793) (lf 7674692308155511570480) (lf 925793) (lf 925793))) (node (node (lf 51129505521677) (lf 1008900880973791260) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124085) (lf 1135019264605814860) (lf 4094124085) (lf 4094124085)) (node (lf 53332555767837) (lf 7305631307199385174030) (lf 53332555767837) (lf 53332555767837)) (lf 3309873))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 102260219002910) (lf 11879653543) (lf 11879653543)) (node (lf 14161584323) (lf 1022431474555158548) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7674539171474529533974) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590043142) (lf 8926396446) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 9298167914032467279916) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 1022438074309378108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 6789194540624220913696) (lf 679987) (lf 679987))) (node (node (lf 819738705199775878) (lf 139646903238740) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772796967) (lf 1008906379606097974) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 8560081960708442816524) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 8117423179721670639676) (lf 3260685) (lf 3260685))) (node (node (lf 34636696870935) (lf 837769590141796380) (lf 34636696870935) (lf 34636696870935)) (node (lf 33538661785629) (lf 1035951066443415636) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101255887) (lf 7969849201842958352398) (lf 15101255887) (lf 15101255887)) (lf 3473723))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 7516880926) (lf 12550774955) (lf 12550774955)) (node (lf 47834057990211) (lf 1022431474957811738) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941675) (lf 8117360108436166410262) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 1008901982968873006) (lf 5435957261) (lf 5435957261)) (node (lf 3288703017) (lf 9297996778346138517550) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 5682236762817187397644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798647) (lf 8117414157129253093408) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 1144037459110920199) (lf 10268893333) (lf 10268893333)) (node (lf 855785096552530070) (lf 1008908577555513402) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 119311441748119) (lf 5682263785514463297550) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 8117459212916736180292) (lf 3326231) (lf 3326231))) (node (node (lf 15033704600) (lf 1008919572671741980) (lf 15033704600) (lf 15033704600)) (node (lf 4228309023) (lf 1026943867859796064) (lf 4228309023) (lf 4228309023)) (node (lf 53332287299617) (lf 7010456383720266088468) (lf 53332287299617) (lf 53332287299617)) (lf 3408207))) (node (node (node (lf 1812045835) (lf 100064484048924) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 139646433361950) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286983) (lf 1022420480512458788) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 7231844337501482516506) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 1008906381015384118) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 9297996781644673400884) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 8117234002149041668108) (lf 13893198023) (lf 13893198023)) (node (lf 16980476092) (lf 8560226086891635212320) (lf 16980476092) (lf 16980476092))) (node (node (lf 12550627467) (lf 139647037456496) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9372080998813587701818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 8117243010447808053262) (lf 14564384969) (lf 14564384969)) (lf 3195173)) (node (node (lf 125906229436579) (lf 1144037459110920220) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866551) (lf 1144040757645934694) (lf 140200551866551) (lf 140200551866551)) (node (lf 827491) (lf 7010510426915794632724) (lf 827491) (lf 827491)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 837768490630152222) (lf 1384489) (lf 1384489)) (node (lf 499769) (lf 1022420479036063758) (lf 499769) (lf 499769)) (node (lf 1062975421309026468) (lf 8117504222524730900500) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552868493) (lf 139646903238684) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 918828889500385324) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980291) (lf 936845487771353136) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 7969849208440028119066) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 1144026464598868044) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 8264979114614571089974) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322191048) (lf 7305631306099873546252) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3449251) (lf 7969849220534656024624) (lf 3449251) (lf 3449251))) (node (node (lf 51131384569877) (lf 819750793317302300) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 113257214541902) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556749) (lf 6493992582353198022670) (lf 68725718556749) (lf 68725718556749)) (lf 3522869))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 1135009369000722462) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 1022401787874983958) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 6493974572352735019030) (lf 15638257865) (lf 15638257865))) (node (node (lf 783705509597364358) (lf 139646903238686) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 9371981911925203976236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 1044959920871243838) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7969786161343779700768) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 1135024762902249558) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 1035927977370370102) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 7674692288364302270476) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7969930291925018607676) (lf 3244303) (lf 3244303))) (node (node (lf 10551816850933027127318) (lf 1144014369366392860) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139100906021037) (lf 1144039658134208596) (lf 139100906021037) (lf 139100906021037)) (node (lf 2089175) (lf 8117459183229922230286) (lf 2089175) (lf 2089175)) (lf 3375425))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 117655261069342) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768226848774) (lf 1022413883174158368) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859787) (lf 7010609507207108591638) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 95666438012974) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526737) (lf 1008901980485746734) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898083468) (lf 8117206980551277395980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1900728) (lf 7674701306558673305632) (lf 1900728) (lf 1900728))) (node (node (lf 10805780629) (lf 1135032459349426276) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 963872582355566650) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 7010429358823966933006) (lf 14430134471) (lf 14430134471)) (node (lf 3490077) (lf 8117540284307098763344) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 123151745450012) (lf 2617548835) (lf 2617548835)) (node (lf 8523341855) (lf 9298194964217533874272) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 8559982885914686996500) (lf 15101305049) (lf 15101305049)) (lf 3539279))) (node (node (node (lf 11476770955) (lf 112159246352412) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 9297942734051098345516) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 1022438072698765348) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 8117288053041151606810) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1135007170716205110) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 918833287546896436) (lf 12550856883) (lf 12550856883)) (node (lf 13893165199) (lf 7010438364923710062604) (lf 13893165199) (lf 13893165199)) (node (lf 2089087) (lf 7674638258362913259556) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477275) (lf 95660598870044) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559979) (lf 1008918473160163404) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008925627905540248) (lf 6789095451536813932558) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211559)) (node (node (lf 8412526037914533249156) (lf 1135033558256893980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019321196298414) (lf 1022401787203895308) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1892579) (lf 7674638249566820237332) (lf 1892579) (lf 1892579)) (lf 3178841))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 810742494416699422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358201) (lf 1022420478901846028) (lf 4228358201) (lf 4228358201)) (node (lf 64328208785445) (lf 7231970434992514236436) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11476885643) (lf 117653515763717) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 9371756731943835041836) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399367) (lf 1022421580158320678) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 6936768489915630878746) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1026922978548154426) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 1144013269855010868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 6936669403027247153164) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040509) (lf 8560081975002093977638) (lf 1040509) (lf 1040509))) (node (node (lf 33537051025421) (lf 123151745007644) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911211163) (lf 9371909871923351961676) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 7674539167076483022862) (lf 1728715) (lf 1728715)) (lf 3440941))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1144013269854748702) (lf 3288670245) (lf 3288670245)) (node (lf 466993) (lf 1022401787740766228) (lf 466993) (lf 466993)) (node (lf 108203214782563297027211302) (lf 6125012669280108625942) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1171471) (lf 113258757996574) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 1144008871808499756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663115) (lf 1022421581366280248) (lf 1663115) (lf 1663115)) (node (lf 7584161873) (lf 8560226083593100328986) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 1144027563976278094) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 9371864823832450269238) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008921229187940496) (lf 7010510422517748121612) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211529) (lf 8560280138883256778800) (lf 3211529) (lf 3211529))) (node (node (lf 18144022454295) (lf 918833285130780700) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860061) (lf 1026933972255146062) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 8117360104038119899150) (lf 16980386013) (lf 16980386013)) (lf 3506487))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1135019264605519902) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 1022425977131155478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 7305631311597431685142) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 1008900883457245228) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 8264961095818015064110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1044959921273897028) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564565) (lf 7674674284960909033504) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 1035951068658057312) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091763) (lf 8265060181606887161914) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 8117450174931155845132) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 7674728344649111994430) (lf 3277077) (lf 3277077))) (node (node (lf 2214846493) (lf 927853678659469340) (lf 2214846493) (lf 2214846493)) (node (lf 138551150149804) (lf 1008923971792142422) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555800657) (lf 7010438369321756573716) (lf 53332555800657) (lf 53332555800657)) (lf 3342663))) (node (node (node (lf 1646737) (lf 8925724700) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 1135030259721961502) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 1022425977802244128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 8117423158830949711894) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 918833288956182580) (lf 11879456909) (lf 11879456909)) (node (lf 97318457376912) (lf 9371954891426951331886) (lf 97318457376912) (lf 97318457376912)) (node (lf 12322920481182758518798) (lf 6789068428839538032652) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1040507) (lf 7969876233336327274528) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 1135033558861054054) (lf 14564139161) (lf 14564139161)) (node (lf 12416639129) (lf 9298167921729048674362) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 6493929531958414721038) (lf 53332287348821) (lf 53332287348821)) (lf 3473695)) (node (node (lf 1351717) (lf 117655261069340) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1035953266137808996) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101206689) (lf 7010483405318030360596) (lf 15101206689) (lf 15101206689)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 1144008871808172062) (lf 100617059360931) (lf 100617059360931)) (node (lf 4228325409) (lf 1022431474018287628) (lf 4228325409) (lf 4228325409)) (node (lf 130307766132933) (lf 8560136008302017871892) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 24740957921293) (lf 125353251864604) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 9297978762848117375020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270277) (lf 1022418282294476848) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 8560081968405024210970) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 963882479503720524) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 9371954894725486215220) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 7969687071156861091852) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389533793) (lf 7674674293757002055728) (lf 8389533793) (lf 8389533793))) (node (node (lf 33537319477269) (lf 810742494416699420) (lf 33537319477269) (lf 33537319477269)) (node (lf 846779546229620890) (lf 1026932872743518284) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810525) (lf 6936696425724523053070) (lf 1810525) (lf 1810525)) (lf 3457327))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1135007169977434142) (lf 7046832169) (lf 7046832169)) (node (lf 4765294659) (lf 1022420479438716948) (lf 4765294659) (lf 4765294659)) (node (lf 1071984270166999206) (lf 7010456384819777716246) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81604190059559036492267526) (lf 123154362794014) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 8412724198492798189612) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 1022425979681292348) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225344864161882050265136) (lf 6936714450018637217824) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 84022336846697872777953286) (lf 123154362794068) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846776247694688404) (lf 100063075008566) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 7231916387398939181068) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 7674728341350577111096) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121431) (lf 98963563118620) (lf 34636831121431) (lf 34636831121431)) (node (lf 4094009373) (lf 1008923970718318676) (lf 4094009373) (lf 4094009373)) (node (lf 1843415) (lf 7231979438893234110478) (lf 1843415) (lf 1843415)) (lf 3359035))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 3959808043) (lf 113257214492702) (lf 3959808043) (lf 3959808043)) (node (lf 1630279) (lf 1022420479841370138) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 8117315072439892623382) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 1144008872278605868) (lf 5435957263) (lf 5435957263)) (node (lf 3288719401) (lf 7527109347266800336942) (lf 3288719401) (lf 3288719401)) (node (lf 130305886822541) (lf 1044959922079203408) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 7231970441589584003104) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 1135030260460388448) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 8265069188806141919290) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 8117540246923703418892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211543) (lf 8117504245614475083838) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 112157702848540) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228341791) (lf 1135024762163953750) (lf 4228341791) (lf 4228341791)) (node (lf 53332555735073) (lf 6493947549655459119124) (lf 53332555735073) (lf 53332555735073)) (lf 3457357))) (node (node (node (lf 7379454317793767374980) (lf 95666571690012) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 126451354222622) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 1044959918857977888) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 6789122479731647971354) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 1144013270325116980) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 819754095744565300) (lf 3959857203) (lf 3959857203)) (node (lf 114912858267791) (lf 7305577262904345001996) (lf 114912858267791) (lf 114912858267791)) (node (lf 114852565098911132447113276) (lf 8117459193125526880288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 32437673631771) (lf 139646433361925) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9371981919621785370682) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438467608) (lf 7231799294908138962958) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 1035951066443415580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 1144039658134306916) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709622460577) (lf 7969714097152671875092) (lf 123709622460577) (lf 123709622460577)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 95665028186142) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 516129) (lf 1022401787338113038) (lf 516129) (lf 516129)) (node (lf 1062977070778040484) (lf 8117450179329202356244) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81000834017446539126980612) (lf 9060614172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 9297996777246626889772) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638143177) (lf 1022425978875985968) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 7969840201240773361690) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980732527781374738436) (lf 112159246647372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 1144013269855240244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085573325) (lf 6936696424625011425292) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 8560136023695180660784) (lf 3162371) (lf 3162371))) (node (node (lf 51131384602653) (lf 94565516541980) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124077) (lf 1144026463994773580) (lf 4094124077) (lf 4094124077)) (node (lf 68725987057741) (lf 7674566188674247294990) (lf 68725987057741) (lf 68725987057741)) (lf 3375413))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1008908577555300382) (lf 12416524455) (lf 12416524455)) (node (lf 13624729795) (lf 1022435872601735188) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 7969687076654419230742) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 96216999387275) (lf 9060614174) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904783) (lf 9371954890327439704108) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 1044959920737026108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111830139851395718072385586) (lf 6936768493214165762080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 1008923973201428566) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930791) (lf 9298167919530025418806) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076869) (lf 7010591487311040937996) (lf 51133264076869) (lf 51133264076869)) (node (lf 3326221) (lf 8560145037491505184828) (lf 3326221) (lf 3326221))) (node (node (lf 34636696870927) (lf 1008906378532012060) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570745373) (lf 123152819290196) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114603735) (lf 8117423154432903200782) (lf 17114603735) (lf 17114603735)) (lf 3506491))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 138546787287070) (lf 11611234443) (lf 11611234443)) (node (lf 56630687948871) (lf 1022438072027676698) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 8560081966206000955414) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 1008901983103090734) (lf 3288604689) (lf 3288604689)) (node (lf 7583703085) (lf 9371783754641110941742) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 5903597691702104670220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986667575) (lf 8560136014899087638560) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 1144037459715145824) (lf 10805780631) (lf 10805780631)) (node (lf 828762948696850582) (lf 102262098264122) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14564384967) (lf 5903624714399380570126) (lf 14564384967) (lf 14564384967)) (node (lf 3244315) (lf 7969930296323065118788) (lf 3244315) (lf 3244315))) (node (node (lf 15033704592) (lf 113257214492700) (lf 15033704592) (lf 15033704592)) (node (lf 8523341879) (lf 9298185957018279116896) (lf 8523341879) (lf 8523341879)) (node (lf 6510288929) (lf 7674539170375017906196) (lf 6510288929) (lf 6510288929)) (lf 3440975))) (node (node (node (lf 1812062219) (lf 100064618266652) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 1144052852273938462) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028807) (lf 1022424878559035428) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 7305631313796454940698) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 1008906381149601846) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 113813078204559) (lf 5682272791614206427148) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980345020) (lf 8117540257918819696672) (lf 16980345020) (lf 16980345020))) (node (node (lf 102264984453258) (lf 1144052852743716988) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 927853680941187148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 5903651735997144842254) (lf 14564384921) (lf 14564384921)) (lf 3260709)) (node (node (lf 125906229502117) (lf 125351842578460) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866543) (lf 9372081023002843512934) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 6936768486617095995412) (lf 843875) (lf 843875)) (lf 3473751)))) (node (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 98961684070430) (lf 2751782949) (lf 2751782949)) (node (lf 4094042145) (lf 1022421578547707918) (lf 4094042145) (lf 4094042145)) (node (lf 1892455) (lf 8560226080294565445652) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 139647037456412) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 9371864818334892130348) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679563) (lf 1022435874480783408) (lf 1679563) (lf 1679563)) (node (lf 16040911023) (lf 8117423161029972967450) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572884127876) (lf 963883579015348302) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995733) (lf 8412553067204515938358) (lf 103915996995733) (lf 103915996995733)) (node (lf 8265082710607389065360) (lf 7674566187574735667212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3514795) (lf 8117423173124600873008) (lf 3514795) (lf 3514795))) (node (node (lf 51131384569869) (lf 1008901980485435420) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 963883577471844430) (lf 33539064504349) (lf 33539064504349)) (node (lf 51132995575837) (lf 7674584203072756809742) (lf 51132995575837) (lf 51132995575837)) (lf 3359031))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 1144016568389681182) (lf 15637749925) (lf 15637749925)) (node (lf 55531042086981) (lf 1022405086409916438) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 6789122477532624715798) (lf 15638241449) (lf 15638241449))) (node (node (lf 927820697673220230) (lf 139647037456414) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781505959783715651750) (lf 1135001672419770412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1022425980218163268) (lf 112713566560397) (lf 112713566560397)) (node (lf 15168323762) (lf 8117360113933724549152) (lf 15168323762) (lf 15168323762))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1135007169977909302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 8117414146134136815628) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260687) (lf 8117504244514963456060) (lf 3260687) (lf 3260687))) (node (node (lf 10551816850933027127310) (lf 1008908577555300380) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139100905971885) (lf 1144040757645852756) (lf 139100905971885) (lf 139100905971885)) (node (lf 2089167) (lf 8117504219226196017166) (lf 2089167) (lf 2089167)) (lf 3522881))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 1144031961552699422) (lf 12550758563) (lf 12550758563)) (node (lf 127007486189767) (lf 1022418281220735008) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859755) (lf 8117414151631694954518) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 95666572230702) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 95665028497454) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (node (lf 1769656) (lf 7969849211738563002400) (lf 1769656) (lf 1769656))) (node (node (lf 12416393365) (lf 1144039658604183652) (lf 12416393365) (lf 12416393365)) (node (lf 3825655861) (lf 9371909862027747311674) (lf 3825655861) (lf 3825655861)) (node (lf 14430134423) (lf 7674512145478718750734) (lf 14430134423) (lf 14430134423)) (node (lf 3522845) (lf 8560280156475442823248) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 7516880924) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 9371981940512506298464) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305041) (lf 6051252713483388846100) (lf 15101305041) (lf 15101305041)) (lf 3211601))) (node (node (node (lf 13624254603) (lf 113258623778844) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 9371729710346070769708) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 1044959919126413348) (lf 5973352521) (lf 5973352521)) (node (lf 16980484301) (lf 8560009910810986151962) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 918836587491065914) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 9371864822732938641460) (lf 12282388643) (lf 12282388643)) (node (lf 131405532684431) (lf 8117243009348296425484) (lf 131405532684431) (lf 131405532684431)) (node (lf 14093884496544902529086) (lf 7010609514903689986084) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51129505521691) (lf 98959536406556) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 112157702914124) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810643) (lf 6936669404126758780942) (lf 1810643) (lf 1810643)) (lf 3227943)) (node (node (lf 8412526040113757855876) (lf 1144040757645852700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044470) (lf 1022405085738827788) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859779) (lf 8117360107336654782484) (lf 1859779) (lf 1859779)) (lf 3211609))))) (node (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 94563637493790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 1022421578413490188) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 7674692292762348781588) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624369291) (lf 117656804573212) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 819749695819005996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270279) (lf 1022424878693253158) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 7010555466210603302938) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 102263507779642) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 963869283820683316) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 7010456379322219577356) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751521) (lf 7010591501604692099110) (lf 8523751521) (lf 8523751521))) (node (node (lf 51129237069837) (lf 7516438556) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844221098) (lf 1008918474234003532) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1728667) (lf 8117261024846317568014) (lf 1728667) (lf 1728667)) (lf 3457325))) (node (node (node (lf 106501) (lf 3309929) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 837769590141796382) (lf 3825541157) (lf 3825541157)) (node (lf 466977) (lf 1022405086275698708) (lf 466977) (lf 466977)) (node (lf 131407277777095) (lf 6493947550754970746902) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 25840603766799) (lf 8926167070) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155307) (lf 8265105209906579554348) (lf 105015240155307) (lf 105015240155307)) (node (lf 1679437) (lf 1022424879901212728) (lf 1679437) (lf 1679437)) (node (lf 7584161841) (lf 8117540254620284813338) (lf 7584161841) (lf 7584161841))) (node (node (lf 47830836387863) (lf 1144027564110495822) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163571364) (lf 927841586313281590) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728595) (lf 6789194529629104635916) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 7010609525898806263864) (lf 3227913) (lf 3227913))) (node (node (lf 18144022454287) (lf 1008905279020367900) (lf 18144022454287) (lf 18144022454287)) (node (lf 4094074925) (lf 1135020364117442638) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 7010591488410552565774) (lf 16980353229) (lf 16980353229)) (lf 3522871))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 1144026463994478622) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 1022431474689376278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 7674566193072293806102) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 94566926385196) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 819750797209681966) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 1022431477910601798) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852564533) (lf 7969822190140798730272) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 123154228707424) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 918836586081779770) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 8117459182130410602508) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293461) (lf 8117450202418946539582) (lf 3293461) (lf 3293461))) (node (node (lf 53328528793629) (lf 112155823800348) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 9298167937122211463254) (lf 1564735) (lf 1564735)) (node (lf 6510321753) (lf 7969669061156398088212) (lf 6510321753) (lf 6510321753)) (lf 3375437))) (node (node (node (lf 1384601) (lf 9059942428) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1144037459110920222) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 1022431475360464928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 8117504223624242528278) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 1008905281503756340) (lf 14026940557) (lf 14026940557)) (node (lf 97318323159184) (lf 1135002771931398190) (lf 97318323159184) (lf 97318323159184)) (node (lf 12322920480632667160590) (lf 6936642381429482881036) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1007675) (lf 8117450185926272122912) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 138546787516421) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 9371954898024021098554) (lf 12416622761) (lf 12416622761)) (node (lf 48934106603593) (lf 6789077437138304417806) (lf 48934106603593) (lf 48934106603593)) (lf 3490079)) (node (node (lf 55528357437477) (lf 1135024762163740700) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705567) (lf 9298194966416557129828) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961617) (lf 7231844334202947633172) (lf 123709890961617) (lf 123709890961617)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 819750793317302302) (lf 127005875364007) (lf 127005875364007)) (node (lf 516153) (lf 1022438071088152588) (lf 516153) (lf 516153)) (node (lf 130307766132901) (lf 8117423157731438084116) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 42334217805837) (lf 125353386082332) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 9371765739143089799212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 1022420481317765168) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 8117396139432208695322) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 1008918475643289676) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 1035926877858742324) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553310987325458780586000) (lf 8117261023746805940236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1024113) (lf 7010609521500759752752) (lf 1024113) (lf 1024113))) (node (node (lf 51129505521685) (lf 837764092583575580) (lf 51129505521685) (lf 51129505521685)) (node (lf 855786745484361882) (lf 9371972922318135263308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555767885) (lf 7010483402019495477262) (lf 53332555767885) (lf 53332555767885)) (lf 3506479))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 1144014369366392862) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 1022421578950361108) (lf 13356277955) (lf 13356277955)) (node (lf 1044962122311188646) (lf 7231817313704694988822) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81605370651179753903570950) (lf 125353251864606) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 8486511174787770613804) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 1022431477239513148) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 7010501426313609642016) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 8926396500) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 963870383332311094) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728659) (lf 7674638245168773726220) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 7231979464182001549372) (lf 3195149) (lf 3195149))) (node (node (lf 34636831121423) (lf 1135006070465789980) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389107757) (lf 117655261069396) (lf 8389107757) (lf 8389107757)) (node (lf 1843407) (lf 7305766415188206534670) (lf 1843407) (lf 1843407)) (lf 3391803))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 123151745450014) (lf 11745468587) (lf 11745468587)) (node (lf 47834058006599) (lf 1022421579353014298) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 7010555464011580047382) (lf 1941731) (lf 1941731))) (node (node (lf 2214731789) (lf 1144008872412823596) (lf 2214731789) (lf 2214731789)) (node (lf 3288719377) (lf 8264979110216524578862) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629901) (lf 1044959922884509788) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523800631) (lf 7674692299359418548256) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959257) (lf 1144037459110920197) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841239) (lf 8412643141396086767674) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104419007622332438) (lf 8560280119092047478796) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227927) (lf 8560226103384309628990) (lf 3227927) (lf 3227927))) (node (node (lf 10805772432) (lf 1135019264605519900) (lf 10805772432) (lf 10805772432)) (node (lf 8523341883) (lf 1144031961552912470) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 6789095454835348815892) (lf 6510321697) (lf 6510321697)) (lf 3490125))) (node (node (node (lf 1138699) (lf 98964972404764) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 1144040757645852702) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899528773) (lf 1022408385884373028) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 6936696432321592819738) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 100064484294710) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 8264979113515059462196) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 7674512144379207122956) (lf 16040730831) (lf 16040730831)) (node (lf 139104127525053) (lf 7969930276531855818784) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404098780955983101962) (lf 139646903238768) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638710399003) (lf 1135009369001164858) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210304249880) (lf 7305586271203111387150) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244321)) (node (node (lf 88255274414891845003001860) (lf 123152819290140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 9372081021903331885156) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013430876934635680) (lf 8117288049742616723476) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447494) (lf 1135002771930857502) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4094107697) (lf 1022405085873045518) (lf 4094107697) (lf 4094107697)) (node (lf 8707908163813707907236) (lf 8117459186528457113620) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017453136398098436) (lf 138547391594524) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 9371783753541599313964) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 936845486160740400) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 8117414153830718210074) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840614172431630340) (lf 1135019265209892940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447603) (lf 9372080995515052818484) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858316945) (lf 7010483400919983849484) (lf 114912858316945) (lf 114912858316945)) (node (lf 3195139) (lf 7231979457584931782704) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 1135001672419213340) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 9372081008709192351820) (lf 4094124061) (lf 4094124061)) (node (lf 53332555702301) (lf 7969714093854136991758) (lf 53332555702301) (lf 53332555702301)) (lf 3424565))) (node (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 1026922976333217822) (lf 15637749927) (lf 15637749927)) (node (lf 14161600707) (lf 1022438071625023508) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 8117261029244364079126) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113811198713999) (lf 138547391594526) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 1026915280557473836) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 1022424880303865918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 7010555469509138186272) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 117656804786262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 9371954895824997842998) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076821) (lf 8117396131735627300876) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162383) (lf 7969876248729490063420) (lf 3162383) (lf 3162383))) (node (node (lf 34636696838159) (lf 100063074762780) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399665325) (lf 1135030259721961556) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603727) (lf 7674728318260832927758) (lf 17114603727) (lf 17114603727)) (lf 3522875))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 139646433132574) (lf 11745452195) (lf 11745452195)) (node (lf 98531217785703672605851654) (lf 1022407286104293408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 7010591492808599076886) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 1026916381478387758) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 918829989012013102) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854109071898132620) (lf 7010402336126691033100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638143161) (lf 7231979448788838760480) (lf 15638143161) (lf 15638143161))) (node (node (lf 12416393367) (lf 125353251962980) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552431766) (lf 1135009369000935482) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384919) (lf 6124985643284297842702) (lf 14564384919) (lf 14564384919)) (node (lf 3277083) (lf 8117504248913009967172) (lf 3277083) (lf 3277083))) (node (node (lf 123156108083344) (lf 1135020364117164060) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228243487) (lf 9371972933313251541088) (lf 4228243487) (lf 4228243487)) (node (lf 6510223393) (lf 7969687075554907602964) (lf 6510223393) (lf 6510223393)) (lf 3457359))) (node (node (node (lf 9597722763) (lf 102263507337244) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 783720898799976492) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 1022425978070679588) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 7674566195271317061658) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 100064484524086) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 7600977391653600460852) (lf 12148170915) (lf 12148170915)) (node (lf 13893197967) (lf 5903633720499123699724) (lf 13893197967) (lf 13893197967)) (node (lf 139104060407996) (lf 8560280130087163756576) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 18143888236565) (lf 1144052852273938439) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 9298086866831360507980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272265) (lf 6125012664882062114830) (lf 15101272265) (lf 15101272265)) (lf 3309861)) (node (node (lf 6641602578041397330052) (lf 1144039658134208540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551833775) (lf 1144052852273938544) (lf 140200551833775) (lf 140200551833775)) (node (lf 811043) (lf 7010555462912068419604) (lf 811043) (lf 811043)) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 1008905279020367902) (lf 3288670247) (lf 3288670247)) (node (lf 499761) (lf 1022424877082640398) (lf 499761) (lf 499761)) (node (lf 57731273252903) (lf 8117540251321749930004) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918813498284261508) (lf 95666437472286) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 8265069181109560524844) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 1022438073504071728) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 8117450182627737239578) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 1008919575289135182) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 837769593765707830) (lf 103916265447589) (lf 103916265447589)) (node (lf 941365585509941392) (lf 7969714092754625363980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280084) (lf 95665028186140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 1008919573745631310) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556701) (lf 8117315068041846112270) (lf 68725718556701) (lf 68725718556701)) (lf 3408183))) (node (node (node (lf 1171591) (lf 3539315) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 927853678659469342) (lf 12416589993) (lf 12416589993)) (node (lf 97926090784102505085681668) (lf 1022420479572934678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 6936696430122569564182) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842263877932630150) (lf 783720902088310828) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 1144008871808729132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849485) (lf 1022431477776384068) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566565) (lf 8560081971703559094304) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 1026943869269082208) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 1144014369366868022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 7231979437793722482700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3326223) (lf 8560226102284798001212) (lf 3326223) (lf 3326223))) (node (node (lf 10551816850933027094542) (lf 102262098051100) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 103916332548268) (lf 138546787516500) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114521807) (lf 8117540248023215046670) (lf 17114521807) (lf 17114521807)) (lf 3547567))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 1026943867054456862) (lf 12550758539) (lf 12550758539)) (node (lf 127007486173379) (lf 1022420480244023328) (lf 127007486173379) (lf 127007486173379)) (node (lf 1663147) (lf 7231979443291280621590) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 1135002772535476270) (lf 11879456911) (lf 11879456911)) (node (lf 97318457409704) (lf 963865985285799982) (lf 97318457409704) (lf 97318457409704)) (node (lf 44535523106831) (lf 5903624713299868942348) (lf 44535523106831) (lf 44535523106831)) (node (lf 15571026104) (lf 8117423164328507850784) (lf 15571026104) (lf 15571026104))) (node (node (lf 14563877013) (lf 1144039658738401380) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 8412724206189379584058) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430036119) (lf 8117234003248553295886) (lf 14430036119) (lf 14430036119)) (lf 3359007)) (node (node (lf 11476967587) (lf 138546787287068) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148511) (lf 1135030259722092640) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101304993) (lf 6493974571253223391252) (lf 15101304993) (lf 15101304993)) (lf 3244369))) (node (node (node (lf 10403045515) (lf 113258757996572) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 6862999537914772619308) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 1022413883576811558) (lf 7047094345) (lf 7047094345)) (node (lf 16980484269) (lf 8117306067439661121562) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 102263507550266) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8265069185507607035956) (lf 12282388627) (lf 12282388627)) (node (lf 16040714383) (lf 5903651734897633214476) (lf 16040714383) (lf 16040714383)) (node (lf 17114718399) (lf 7674701308757696561188) (lf 17114718399) (lf 17114718399))) (node (node (lf 15944730714125) (lf 100059182252060) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 1144026463994544204) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 7010456380421731205134) (lf 1810635) (lf 1810635)) (lf 3260711)) (node (node (lf 1368103) (lf 138546787516444) (lf 1368103) (lf 1368103)) (node (lf 139650796044462) (lf 1022407284762116108) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 8560081965106489327636) (lf 1859747) (lf 1859747)) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p27471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x429601f8043057d428e2fc86150db608ec84550a18cde07a41334f079d62109c783509f8d221b2c37e509d8bfe19740fd828aa137109c75e5099892e1414271508986ca422284bd0450bdd42566a18e0f03163b7a849c16303b14246243848d087141162bb9044a11f05dc0c58d0ea11b05640ab86dca1171b6436d816506d542261b1806ca10f37ac6aa84df1bd1421668b8de503323b7a841c04100860d62840cd7519aa05fc6aa4d919b22390c0d88e72a0ff167421e8e9ea0fb39ec72581b11b313a7e70a8e9f02fe35123d6c7ad038a07244f847ad94ca072c4c446238bea1a4436982030c451c8639087aca0f717cc40787950c120c4c319835b0db51e663cc8787906e1e1a83cc17f189141de01880331ef141d63888888a0e739ac6ef817f1a213f461268fd09ed709347b54f3584da1982797cf2f1e691f5e41b87d69e5f180c7975071a0de34540bf8e6ea0df05dc0c58d04a0db00c401780351bce34640bf8e728adf14ec2b7506183d24182835c031005e30bc603818b18c141a618286bca0cf17a47e04815902a20dc3cc506584920e547e850638dca1a3437e50618d8e17cc33782c9048e0e9c30482670f0b204c4218784a0bf1e343d9505d87820a3a7bfcf7f0d69416e05588b6a0b300c4019905785e60d8419550558bda0762829c1e918e540fe81f804ea0a30aa4157838ea09f016402e82dca09b15c436c481f903e210c3ea504b906e2052824c68d0c411c9e4208727009d40ae027902b03d5411e4098843109d40d61558212a06740d481986dc8ff71fec3a5c8450e9541162bc806ca0670584819483b909a20ec35a456f8ade04543fe8741908e1d02821c70520831c444aa456f88f215ba81fd0370e4940f6079812e8edb0564099472f8eda1cba3d0c8430f412a0e1d483ad150520f6421883d0d691cde4228736a0770ff415e50398da2152c7eb86208fbb1f7481bc8470e5d40d60b1903381d201b2818c70b129940be24886d8a05b03ac036493f927e2504036502b8ee61c92814cf6d0f3d409e2b78729809e1ca4400502586420f023ffc7ff10821f7a4afc95d12be01b2811c16500d9408613d83c2874709241d18374a03f14ac21b8462a03b0d641a8810102ae04d2128d00d0b161984297852d04aa09440124ff58d423fd280dc6990e01402e36a900a8fe7210c3f95019901a1f623dbc7bf0f6d405e3d18821906e20827e9c64b1fa61eca80ac52110913f4637383c91fa1404e076852500d60b9a808cfe30cc11f4642c87d09fb317d47ec500f81be02f2806c65b0d6e162a805c12b0685402622a86209ef7165c33a808f1ef5401e0be818f1ba54016707818d1dbd3fb6247806c9ecf3d8c1c68f6706020c0c7f650038e52013a7b1c65f04ba097c7b1482b905621343e947ab900a1eaa390c7210f0120b6416864aa003071409580ab037d212e29680248e331c644254fff84b219827fbcff70fe53ff612f817307193fee032806903a1118623081d49ff3040409d42e38aca153216fc2e300c60b7a7fbc84310b918962fa86249feb0fd43804ff387ee1c027f8c237046218527f7c5fb0bfe084a414c7211052192a7f6c4a5094600927f5c49f093600927f4c3bb0cfe0a227f3c6350c453f967ee885c9fc717f42ff80248f9b20dc3e64fe18b523dd27e6c6811f691ebe2fc86770c291e4612c82c08e3f1c7c3c8471b8dca1bf442e871b0f42216c38c87af049a0bbc7e683711fbf105c19e4fdd9086207a7edc24d053d3f6622a86249faf208441b87f49fab03941724fcd8dfa3f3414f4fd3906e20b27e8c2ef06e13f3e294854a8f1b20dc3c64fcd8f1a20dc42f4fcb8186030400c806102693f26108869d04291ca641787289f8f10bc2324fc5806608c40ee81fa9f870d2c1b54fc181d2076204ec02f04f602723b6c8470ed903f607f80fd0d793efe17a83869f7b0bcc1a9411b80620bcc17f811a9f7700c40ae806c9f4f18a42448fa69f7307740fc4435808a10d424c84629f6f3b6423a8ee089e713cc21a84629f6b094c3304fb382ca12547d84fa780863e9a7d8c043046a01b27d7c0fb02353eb61fc86a107f93eae07d815d02353ea61278681093a19827d3c2150046119a2adc55b0d793e960b081ce9f4712147d0c4eb0a453e7e022848900d93bce35386ab1de53e7613d82e69f3717ec35e4f9985023e327cbc32d06d53e5618f836a9f273e3404f868105113e461be81749f1f038c0e74f8d805e02723b9c8470ee53e261188f889f1705840eb4f898086077410a4f878f5e21343b043b387c602ac0de426b83d20ecc1354f858cee1bca7c1c6e50d9e0fb437e4f81892601b2320c6410dda212439087ad10720dc432386b48c83190432186b506e23dfe41e88430f6112de07c812084d7167421e86c5011e17cc30588130e361e143e5826b0c9212da7bec0610af5148642c87ac8a37146c03285209ef7141424b84b484d719d41354f698be61b1c3378f689ef30bd419646138bf2184a7bbc49d0b153dd633e86f68f7b1c7c3de4f73891a1b627b8c12b03753dbe42d8f6d909a1eba135c08f04d53dae17683709ed307a4305437785de0dda42bc85910ad1c7638e88609ecf162c35d838c9ecb163c29f4f638b1614b4297802483ab17ec34e820f0c61074e0e9806103a93d8624b845509c13d7e030806705cd) (q (ReplayFast.packedGroup 6 0x19dc3784ac7890e122436c48459f2614022a5c54b0b5e21147e1454b9676211459f86cb0d1a152c2fa8a2b164e3f0c2bb90c7165e432459e85a5206a1bc4591864d0ca6198c33f8ac707b61b8437e863310be208442350c9908a42ca863c8450b5a3f0e7e18b3e908b16c42dd85bd1089431603f80baa1871b6c860c4950db9211659d8b2f0da22ccc2fa8b270d1e11543888b3d206a2c8c28288450faa1fcc7ee88470c661b6459685631f9d40e60ab81329f97090c31f4eeb84a60e322a5c54b16763bac81c85b1167e1c1459e8fcb0c9a194c331867d0cfe2c8c2d78ac795162cfc59786d10d1a28ac1ed86fd10be20843eb86e50bea2c9c22a84970b4a189427388050dea07fc05280ab04922b1c58f82bf07723d7c85fc23f06d542de16082c304ae085281cc5b520722cfa84fc15d023d41ee12c8386a07315c43828b3d0db2090c84e863e9dd7152c5158b33216e3bac0b2815d02c241ec1b48b2f15da07245968565213e37b2775c54b216e01845998a2b0a462c9c0b281611676072481c8b2f08d211547758ee8a16f42dc8578b32a17b388c85dce750a9239e285bd0b716762c9c597868f166617d48588b3d206a2c8c28288450faa3f7442386330af61b62775c5d70ba23baa85cc07f018542de59990398b7640e284fc111136d400633690008a97427c2a585790db942d633986ec9ecb10f42b285290d8a3d9284fcb330e222cf484f90af8b7a40e284fd09f165e2ccc2a58061167628ac59384690a46115481a8b230dba14140b181c91dd11d2e098874b0e2d427e2a585750db9427633b908f8b4a1bc2837c67d0de120be03f80bc8a9741bc59d908f0b5e2cbc3688a2b164e1a3c22a85b1167e0f6c37e90b50da2217c42e88210fe620bc2a586330ac61b82847c5ad20dd41ee2df9038a0df2ccc81c85bb0af61b72824c24d074a1bb480a8374a07b038406050398e162cfa81ac67d0b4e1bc280ec23903f94026120863ea00310f4303471581be0302094c42f08cd049e09381290e2a1c5a7e5c6f10b4a3f0e3858b329f3b1b1c83d4f9587a6400238dc3e50e35190637186409f2700fc8574f6b8bf242727b0c5f520712166841901c909b00bc7c948478da24022422c68f1ec1210e372909e9083063c847483f831a41ba41cc6e71ed520de01c903c905f17d4824482d808640d21d1c6e70745209e0ab8fc2903701047e5481384763e52408c0e51f390dd637383748c0f17cc30341138052044a310c5f50c4107b601581ec83df00ac0f741eb805607aa21fc02d087d025601380948123009c0484093804e024a04bc027012d04c601c8130825f00e4097412d807204b208bc029022d02b601b80ac816300dc05840af806e02ba059c0370165081e01d8206841300ec10442058076081208cc0290231082e01d820a822b00a408a43778dce0dda22bc03d08ad116601e845888b700f422d4783909a1e0a3e4c84d0f911f9642687e4901b2134408472b90b21caa3f7c85910351efe42c87ee8f3b21643ce475f90b21d7a3bfc82f0efd1dd641787748e6720bc399473d905e1cf23bec8410ef91d3e420874e8e8721043a147a78f7e1e9a3cdc7bf0f351e263df87888ed31efc3b4475d8f7e1d723fbc80d0fed1fae40687ea8f9f20343e74767901a1d9a3adc80d0eb5201641b882c8f2f210c3cb47e790861f9a3e0c84310251ee63dc87c090071ee440147e18f721f823e2c7b90f891e4e40288268ef320143c94777900a1dda004c84700111c5642287148e5b21143bc46b5907e1ad2395c8390d69013e396804e8e4b1cac02747238e4a013a38bc723009d002638b80089fcf1a1c2fa8fe686e31b9c1b843738dce0dca376c6e30dd91bf637286fc8c1317cc304460b8be6182a135c67504d5429e01f90a6a12317f4848476d80821db2807c03f201d407e022901e9f93010c7e4409d81ca02727f8c5f91fe13f1e0228fc69fd3094c7f44ff980823fe2279c04509e53ee61188fb89f5700c47d54fa7846e3e9a7d7c0311f5d3fbe03c8f988423010c10842138086084a10ac04304290866021821888cf0114233446b808a11aa232c04508c9118e022846288d3011423442178086085a0fcc03303f13dd62d38f74814300bc050409f805e027a21cc5fd087104860188120823b00c408e40bf807e02fa061c03f018518c62fd8630896f00c425b4135808204d209bc041026d04ee020813a8273010409c40c1807e030205dc03f017502f601f80bc814700bc051411f8062047a099c0410265048e01881228c2b17e430a46198bf21862317c5fb0c5d18b62fd862c8c5717ec31541f7806607da0fec03303f907ee01981fa888b00d42224443806a110a224c0350891111e01a8446889700d422546178bf2185a30dc5f90c3513a601f84e89057010c7f7464b9056192a84fc3ef213d42d62948b2ca1671c1459f50b18e222cca38ac71500112f262f1857a94db42c41018a6d02562f22858cadf02562852857c0bb0102020e041866094f742bc16882d514f542be57382c9157942b623385fd086e1af2855ccf71b8605fc71150a98d7a042c0444f3b9e763b3c2e88ed09e77175c2ea8f3a81131974044456f829600b42b740898cb602247f147d98fb23b042128eb48fb3109c2148f088e3b1b9434984e30dfa1c743ec44e981c213a4853c0830179) (ReplayFast.packedGroup 6 0x1af2061c57f0b020b8c2c680c30b4a169c3b481d3173a15044f78be1176a2e1c5848bc502220ea41ed81c50d9a406437783bb0e3a2ac42fc808f03461d6442b86fd0c861a147ff8ae08a83030c1718b9d0b1a16042d387690392421c338839107761c2c5e08b95162a2f3c55f86c902221594294808f0a82068c3ae87ec8ce31da47c291270e1619c2843c70b14012e7606185a50b1a0b8c2c085a703a61da42be85b9173a27bc5da8b87161204440e283a920320eec38e8ab10bf2023c88a81a3086e1d6442b9142a0331da458489ef176a04447c28de30e3a04841299118973b16942d387690e162e72709c15f0245365e129838a973b146c0e98a0117c22f045ca8b1517520714088850518ce37ac429c0fd02411fae0b190d70af51c764f78bb5170e2c245e9826b156119c650084b597822e5458a8bed04d62afa061c58105c616345ce85db0bba177c2d185af0b5a19c438289ff17262e9c5e683db038a44fc24b86930d9a1d9c3e790190fee12d48918ae701561c740df81bd09ce15246cb80c10186019403080db003a006468f8443023a05fc2558e12896b125c5e68bbf0a52071421b84b5226e19b42708beb089a11543178bf08ce316345fb8a0117822e545d48bcf038a214c36085290ce2125c3b387cf20321fac3fb84b522462ba41eb8697015606fc0de84e70a92365c2a080c102fe036c68f44b5892e071421b86d507a604ac89b81bf0376153c25a8e47014a11340bf813902a6421a89bc6d507a604ac0df84df0a9d44b604781a2973b0b8c5ce8705223d448e17d912ca2330c0c1c64b9d85c64462583c565022214a42a04b019c8233ec56fc0e301452b760aa813895af037406048098f3a1e523fcc0db0145190e1f786950df90b8e32185a50b4e16042de85bb05c51f260d88d8e85c7446c21b858d0ed23fd487c82e3178a2ed44f7913716121d8c1d4912285c71f2409586d505c627545cd8b0716011da61dc82f50de6194c1c642e38daa04ac1e982e313ba2df456e90991f2a1da43ed42e38aca0b8c3fc87f30ed220240df85d90156141456b47c9973a2e0c56f90990fa61f248939140a2471e5c87dc6c906ba0bac879c1110629190e2d8864294db0f5c0558d8e900f0f4c8914761900e1762321c5bb0b7a16042c690f317be2f1488d843707a643e45da8a6d0a521b0436a812b13de0ec45cf83d30dfe0fd4570913701561a5c3b287630ec21e343f987190a9e1bb4226864321f60a92879c581223610dc2dd85bd0e222e9c5e689ff227204ac36a87630fe60b8c5df4b078aca14a417186c9022243ca536d11b0e0219641c7830302760bd421b8a6d160e04ac0e98e40960f27945d78111160d45161149002a2872f848788b9ea28327945548b9d1ef62e0a89fc86110a62fdc1ed911f0b5e16b45d38bcd227b1a4c89dc6cd0df9214e429858d0e0a28041d891010b462f045ca90ef8d8243ba89cd11b086e3e547fa8ae6a26f27bc5cf8f9515c142d61da86c1216929b680d843706060c047fa8121027608646e28a6d1be5446e17d83f32236447289ac2fb07e60e22305c66d0c1544ce3998744a2630bb41c98372a25f0184172512d87e244ae12c838e8a8704442a1512994021c2c4f747e997821fa458a512382561b5489151278cfe0eec3795125820204d288fd11f17ed201e3df8806a2031c14880512386ba0bac19f512187ae091c873510d86c2443288fc7050e162f7a5a8cb510a0a2d1a88ec3f30e01446e32c838ea23344045fb51178cfe1bca88ac2fb0d79444e030811ca2230444500510f83d21b1c30446af8d5e1bf21cfc39f107144361798328a217436c3794ff38d423fca884c2fd0425441e1b086dca20b093c330510383d20c4a305c43d0c1544063888be0a1ff0d6c36e50fd95f6141458050fb9fea2b840ff82030c622f6287cc1c9038a27ba87bc3810d7943d638889eea1e715043f287f0a1e31a4c7c150ef8ce21bb2876c12b08aa153a80bc1530265188e36982030c46405c19e50eb87be2dc2874c25f0715439e0558697054143960d281a91cc5426605586972131438e09586d505c714a417150e185de0dca86fc159027143763cd86b4842f08d410b50db8c9a1c0286cc6a10e0140460b98171070a404286bc06503ad43560308524a1a705b41b9428385061982868c155026542ce0fa867b0c3542be33c84469fef09241ba4fc38d46198259cc253070d2cbe17a86bc965b0e3412c8400964f02040614b2384a63efa58fc07b1f192bb60b0806c83431d6c0d04a8b8866110a515cff70a9910de21b85af166642bc21b462f8c7218ba3f4c111033d18be315862f0c9a1a747f887e9042110de5938437167e1a4c3728a2b21662cf481a8b23092e3f0c2d685a5165e1bd437886cd0cc619dc33f8b39151617cc1ed86fd10be20141248b1f077226dc576826b16593f0e21b8fc2a19f07840fb50b3886e42ca858c0e105811fa60ee86148a9710bc23144378b622ccc2dd8b2f0a962c9c21b8b390fd242c459e47e9a06a2c8c2828497165a14fe33685650d8a14a42c7843d0a7e12cc3e687e8a16316c4858504982da412221bc639086e432c36c50cd8b5241ba865c699090e125431544378d3218e436d862b0c5a08d42318437085e3e6c30c8319211502d612d80b50581432611b8210a18f10fc3dc804e9677))) (q (q (ReplayFast.packedGroup 6 0x3a40718f6a8f2f0ef41c8867f0f2e2c3453382ed079a07141b987b50eb61bc42c6819f02222ee23cbc1d3077a195433f87010de20f1c2c08c49072217e40e284270852297c50f8c4b0d8e0bb4898827b0f622fec3cb818b0629463607685228e531ca42b5518b8cf6184a8c4c42f088d461e11a8214a30b07740fb518381ca3e328c0c30104ba0e1a864c631219218aa8bfc61b047a184a874c17321d145f607280ed09a945ee06e90c4a2f303a48495177847607f28bac3b90de5211e2fa8846934306dc6c6499f9342267a8b9c6bb0afa161c7b1838ea2e33ae476d840b1d8945be0ab813893431c4c4d041f183e2455a8b6c5871ecd45ae03c838a934326844ce516985f60e1a86ec8290f01205e89c82eb21b91f3e3e78816a2cf112c2478f729343267c2d889a0a2cb08f40fe5163891e11124d0c7091341458631c86dea2bf11547b0515d85e61af28adc24906e145660ee8210a2af0bd47bc832702ba04728aac16322a703ac0eb46078c6a181a7dec3611f791db68a68159026a1db42a99151869e1af28a7c29b0409453608281030d79452e03b80db1f1a027c8a380bb09321a8c314513381ba073a08bc53b01e6045a897c64d0cae135226dc6310c7d134e26d865109a512fe26784bf0cc140be17b82fd06d53ede0ad811c840f187c1034fa3852602ea7d0c02701a61c5a3bcc6530cbe135a04bc18b012d10fe29d842d087d0b5e392877905ad23ee1ec83cb07a22c82478c493205d1ee607685248eef1324292477581ce148a3b8c067225d0016096800504091d26172823f0e8f09043704743891211a2396c64d0cae135a314c681220918363dc87488c03058440944c385e60d42260c69d041e18b221ac67f0df1046625d84cb0cc101360a580f30a9204c2025c46d02323adc26080ed1db611c423b8ed91dae10bc221804d1dba012c2ed846d009a3b7408c8eb7098203b476d84771dae11fc77084711db210bc26180e509ae155421a44c38c1a111a025c1191d6e13040768edb08e23b640268edd009611b42aa857a8983130476b846f08ee3b6476d8fa309823b5c23b8edb009a178476e44c182323adc025803509823b6c238847f1db23b841208f9e898300d408c8eb7009611b42608601048201b40218eb108da013476e80170082390476f84430986178437886d706ae3b0c19c88f1008601041ad833906ae23d42c888fa8c03013476e804b08da3edc217860108da4532260c04d1dba11b42f384c10a49187626280e7003a027a08cc04d1dba012c23681191dc23edc23f847b1db63b5c21784430c0315542bd851508c5145e08386bc897307840fd43478bce15ea0f7c113000202420f6c0fb0239077e1a386bc823301348a58edc809b11f42398edb1db201340708d8f023213ac0f6411988fa3b6c02680e71a2e03846c780ed1d6e018c23c8ed708e63b6421784811dc211b463084a70972130c28b84650c3a189c31486611d6204643a381db1d5e04a63088446823309841318eaf0c22077c0fc404d8252390423c8ed708e63b64217804508fa3b6c2408ee1009611b46308fed046e08f412182411d623abc7618eb703b60ce40f784a7098a12e42618d1704c601346c784ed08ca189c08c8660809b011c026829700e21d0c10241ed89023b8423c8ed708e63b64217846d088a1844757860108fa3b6c02684650a3e187431480e701da3ac468b8eb703b60a5c0f6412988da11f476d84731db211e476b842f025107b613182070e5a07b23a3c047009a0a5c03882070e87025481b877a825313ac2af84628097012c0948edd08e63b6423e8edb00c211b47d0445f80f2027a0f7c4eb0a3d012e0948edd08f23b5c2398ed9085e11f476d84811dc201342368c610886111c28a86010c221194757861d0c523ac40ed804b1bca054c0ae80fd1c823b0c19c82090ef61dcc0f783070241012e0948edd08e63b642408ee108da11e476b842f08ca18a475881db08fa3b6c25c8c610986189c33084c11dbe131468b8061021a066429b804b061a3b0c0ab8e4101e644cc6c78119810202f2025c04b009a07bc3a3811882530134236815902ca057c7208ec31bca15d48a787431db611c423b847f1db23b5c770812908be18a430e8eb10672111c30086111d5e0c340ed81ef04121cb639687708e8f1ddc3a34743a29e018423687430bc2149426291508e87057c0ac8e41229e0594761806100ce11b43a185e10a491d0e2758ed908de3b5c2538d1722a63794079804b008e11b426090850eea111c01184f11b1e01c43a180928eeb012c023804d0ee9454e2758fb6a26737940258047094e131468b908500e204548998092a2a33b5c23784eb1db1453e2ba846d229e3b6c03085e10a451d0e398874302260c1c18681fb1d5d1dd630086111d5e0c3408987450e661dd4049800303dd453e236847108ee3b642a58ed6a29b10bc22140b180e202c28a5c6d7084a3b0a8a4cec3084a3ada3aac0f702de04bc3a78754a28f01dc06d80bca28701ec073809ea28308e40fd513f847607e289cc2eb06ba0c4a7f6c0351fd944de54883af16c9435e10f820aa03314dc08a4b9d869604e23acc24d054104a6241812883d7076c0f5471d84f207e2338c393074e0ea44c74541855e037c16e421786920aac10b42e387c609341d98f8706e9068e17a838d0cba) (ReplayFast.packedGroup 6 0x45160ac8557026900ae0158145007212048a241058aba041409a51f182be04728f7c4fb08c53df60328f7ca3db006c05d51eb89f620ba7c0c0ed1f0147a60168479200520fe41f8cdd02f6339a05cc67f01721bca8ebd1d7032205ec5fd480d901a20728f3d1e7191e108c6514097819e025a8f3c419083a32328f2c07f1fc51a3634689eaa32346fc8c851df8cba477a8f1c3612339478659b83c916cd477e14791410519477609f80f3025911de8e48cc508ee33320f5c30f03d5045680187450229476e06d91d980ee02ea8ebcc4d02f23012601cca30322300a8e8c65d0d7217e42ff828d051242248e851d5819e474e0398090a28317e42ff9140984703640658c22a3a30ca40fd51cf82a603e408e51cd8992027a8e5c02d005631d28e4c47f08f632fa815c1db2055471e30f8caca38b47140c6817b18494716616817718991cc639387230e6207be3a081eea38700a40168c30a383037c15782e4a37746ec602818b185946ee0c691baa37f004c028809ea37b0c8c8ce51bb83222fe25f2c48717c946e62ed86f0a36f318c0bb8c50a36b319c0bb8c52817302e48d9c67f211d46c60bb80f50add327e66586a9193d46be0aa81cea263016489851ad82b6048a0cfc373033e1d6c3da51ab81f604828d4c0c720051cbe39781cca34f11c4391519d8bf217fc8ce47958a421e528cdc019013d465e3018c62988b00f401c8c4498d31adc2fd85fd0ac22c3e275846490e307240e589868eef21c4587410f98c614ec63440b9a32a02e41de85f90bfe19fc087806500c60164898879303f61b645d2877720d6466c8cf91a1232e46962eb8cbea343175c66651978bf2465a8cfc5d718f1466e2fc8c6d18ae318c8cbc7130c0627d2835c5f90bfa111a3bbcba500b244c40328793039631b43898776974b016403180e701da3daa3bbce1300b244c461385f90bfe018c0fd8c5700ca2f948cb8c6518ce019432a865b0bf217f406d809b182e140422284df18c6180c5d2410f8cfe0ef405c919520d6043c3c988f1092a1ddc0e58b0f98ce174463447778f260ef43bb47938bf217ec7e5900923311dde32a89630e021c4c8c786b700d6430c56388f1092a0dac41385611fe627944ee87490aca1e4c634410fa0d61b64709810f0eee0724389898692c71c4c84347938852175c64c47778db21b6c32a85fb18da1c4c38589f91402466c380896300d608d45f2919f18b1043e36c86db0cba17ec0e58c6d184e1c4c38580292336316c209822d18c2258c035805500ba08d48d08c590eee00ec633847f01b22f94632861f161e18dc08787930e492f962fd85fd0aaa119a4b1cc6d0db61b640b2865d0bf217ec2ff81fb2116315c1458349005e31645f2806d008a258c8cfc61f18c92f962fc85fb158e12346328c630c3e180c5f2519b98da1b6c36c81650bf209dc11f8c5705ca422c7f9896f17da25cc301806d091a318a8cbcbfd02fe1604624506ba0d6467a438c5d50bae3322437c86f10e201b2436c86b10da01b28cac67f0de1464e19c8c3ca11300c48c9506b80b2016c0ec4c3782ba048a4d5c5f90bf626b44d5863513512ef62fc85fb17762f0431a8bbc8f2f17e42fd805700aa18fa05cc0b90f2d301e6038c0f031630da603c18f03262fe247ad18f0dbd1a364f6863513dd02e61de867f232a02e4835868d04f60f3c6488425085232948cb8c608e3733343558ca08d1b465405c867f077a1a3460390c28d1b02e48ca83bd0d7217ec33f919b234a42244a2908311aa23d4365868d04061c6a8d2d06b0bf217ec0318f6b20121b6c603d06b180e468e38489eea113466c8ca80b920d60ef432e867f233e42248d083cf18c2109c65251a182ca01b411f91a4a11341ac2fd85ff0db21b74121908904260f3c6038c8513da267410189b4980f0f3c603519fa32e424c36e506b80b2016c0ec906aa33702e48ca83bd0d7217e42fd867f233e0b6416d90090db2422c841919b212641aa8cfc6550cba17e41458fc50579466e2fc85fb05b64224852d0090db541ae44483cf20d502e61de865d0bf217ec2ff867f017242948d0919b03f60a2c80491a2a14b1bec1dd83ff04f6195432e90a5017219fc37d83bb077a074c1fe919f2331466e32e867f23360b648d2c23b0515468e36d908b233e1c244a451a18df60eec1ff40b98cfe1bc437d83bb077a015c02f806900d6430c56388f1104e468436c85730246170432a865b0d6e1ae4280858107fe042c05c8fe2a3430ef403590c3104e17e42ff81fb11e22b1c032867f0de21bec1dd86550cb61adc32e86d70ac2468428083ff055e02e42d3809f0515468637d85c0a33f17e42ff834906c607ec8cf82db21121c244a3519f8caa197414582bf005e036c844519d847607ea8cdc6dd0db6018c12090932333466462e842518b5466621384291919301e8cb8c610852324413d8c0702f2062c6278fab185d46561dd9194a32f44c47c551958e122d8a3cbc3bb0bf21e5c4de8b5f146a074c0e29035168a459c5a9843d18c51e5e3cb89f30bf227ac2fd89ed0bfa40d42dd85bd1392459c4f1846b13a6276c21e845519791e5e3cb816d232a299c2fc85fb0bfa297c81a85bb0b7a29048b3846b149e10f465e519594ce17ec53085bb0b7a296422a8a48a32703ec8c8c0791fc5463e2fc85fb00d2019c31f513180c6)) (q (ReplayFast.packedGroup 6 0x4bbe12983c48d631e5435e45f58d821b8c29485f48c8f191c3588370a5b714a496d52eda39e3ef2975c38f07160bd41e252e9838a3dc2973c47f0e4d4b869708edea5cb05fc69052e382e2161c7f19114a5c30df476952df822223b296ecab90c6a2aea96dc6d50c814b6602180450c611dfe102877f0ea120f61eb90e68fbb1f74287472f80e6033c0bc872e8c2f19e430b45f58bea20f28cdc061233541a6010802320d1095e12d825700494b5e28384b29eff1b9c17790650daa3dfa96ac3cb049a0dd2969c53b1de945fe29586bc8883008c220917ea5a30bfc01252cf8d46128433052cd841e0d5241ec6d110794b2e34c862ca59300cc0178286a58f0e5c1ca899695a700740108174942f2b4c51d83cb142d2b4e1e683d715a54b1675e8da50356394a134c08f0cea09a2961ce0b1a7a062c76952c18cea201295fc23f05b94af60809240a577065c0cc8ed2a5734a1c22f52b782ba07b295ac25305ea0edc1c64b23876e2c8a959c3f504b20e2a266cdfd1d1605fc69844bd897a1334330512b87ea44aa958c0ab1b454abe7478ec902f234da954d205013d3c9e7938f0b083a3b0a94dc0e501452a161d683a915093c7694d92a9031e3c72956c6390c594aae6d58ed30356397283dc3f120f510c62188442965b2cb41c446199cd6061468844838c7218bc217c6150c32120c2178679088542560328069039d3c7695481831cd53c6e78e8df70a6e3c6a842d095210a063c0c98ce8a55337340be8ddea5373af46fe81771d1529f694d8a7d157d4a9e7008e8f02fe34da77cc3a71df14a960739244a5473ee415e82c504724a52950c63517e9211632c865d0cbe211294fcf5f253b03a40e7529b85aa0b245745111a2222c5253ec2d114f94a6635d83810b15212e1c786bd021205cc425500f857a403c1624ff1803a02f2564cff1042528b651683d107a6285a516ca2d07ae2b22334c66904d14a5e0338235023a0caa94ac0df05cd45fe30d917f03ed18964108624a5270bec891852b02e614b442c820d00494a4603c80a0a51f0cf414f928d8f1a1e8a945c0f902694a2617a8ffd02e214ac7f18b2ea50f12747e6528580660174018805b1f2e0cba941c67f15454a061d382c9048e428293fc25322d113060ea84c12497122423146958d2a02ac92586fca4fb0bec1c6516b814201ec8b5439d85da0e74869515b85da0e6c8ad41278072049a863c46f218d474632791d0a15b0114856527b80c207b2930c48124c10a6e111829aa40301d4900516d8afa45b27b5c64f1ed5499e0a29266a05b01048165235819a48d28f9c0d123e5480e0669202a3eb05148fa4095819a0252923c4a3248d07ae10e81eaa32300bc8c8443f88e610fa08bc145022d081e1118206a2031c3c880526d81ca49b293cc4f1207944c63279130974b193c5d251df8c9e477a8eac17923a9130e1b084c2908f1a3c42340b1818e02c285ac59f21691c7611c871c973b055c5ce4837827e20da416c2331059204611f8810a3fb01dc8fe51598462456293bc15b03d946262419188a4eb1234835454b8906152a7e3c4831f8d3ee60198fb8a4e70fcc8b4479585f21e52938c709177149be055869707de1bf442f878d0fae0a9432484e6a04708fc811526d847209e4173526b82ba482238bc47d01b21c5a934c0e701450c561c98314a4cf152407b81308c27184c0fc42b984b60ae4041526581c213c441752638d46140280cc0f50296060c80c5261845e0544393525f81ca491292ec4271c7d496e07384c908bd45562f69154a4b30ad4330523982be48e408e525781da0b9a7c0c2411f01485604380850cc147e607392148f2b0bdc012431585da47e43ca8314a05b05548164f9381be3e4a259c49709650b0e0ad81ce85770b0c32c82ba85431a2c15052558c721302929c58b0a561702921d24309a1494685784d6a0f70bec83d524ba49606f2303c6650c0d493e06e882ea49b055408291250b15492e3b38860a493056c08e81ed01fe162a923c01d004214b40ba858aa48b01e47c64b7b96f6276c2cd89c896f716842cf8b7aa4871a047c684d29ec3115431a8f609df307a477c524182ae0d2c0995231817a04e42d981d6812701c4049429b853648c2049c0c7012548fe033923d80c6073a91dc119013d48e600a800d02be1244036472f8e5e024a91bc48700d948d603a92029003400c400856ca39b039c8e6523389e2038405e52318c3e082a5e4c5e303a5145e24381630aaa2f22148c4ed017904260848516850f0a1c3298290a45f12ac789522d80323e32915c48f088d48a62448466a44f07dc8c581faa44b038c04f522381c63e32910c42f0906110a90fc24300d9487603880c7015d486e8a68134a433121c231521780ee036c04f5215898a027a1a2c3450d79484e11e8f9ea42322f445d806ca41f03ec8f8520d801a005403641e183c20c12905c00b002601b2904c0fd02390c6618c86bc83df40dc0f75207a29a4512863c03d085a431a84fc321213d3eae1908faaa40b01ec03e8660a3ff155c8ff4129891e04a28c2c2312309480e26f80aea40306c414b80ac822b00a408a409580e212ac04a51ff82b244928fec0db1f1947ee01780e300d947e61c983cb107147de1de843489fb10cc22444f589ea13f433042a985520acc33051f58a9204ba8f9c2630129) (ReplayFast.packedGroup 6 0x3e921b2c3070bf22fb455f83a703d231cc1e28a730c9e1bc450081c518ae0c4e2f481d2854748f41898b7114e617e42fd836306ca1b6431f80650926073c3bb82a317c148f62fc85fb0db6463c91e86dc86270c4c36d85f90bf6463c9d7923d892a18fc91e8792a75f1b74189c31320a70d8458a4313a766414c163835b275e17e45f6830706262afc8ef80e5140229cc7d293b5838a317a9d9d053058e0d6c9d7836d0bf22fb41b08b1527660c4e17686c7049207a4850879906254ec663d860319854d766318c0918a2033c0a3935ca0a7414c1b68361077e0db49d853b3957e4ec605c83c0a0a70d8482953af872a0e649d750538bf22fb432e864f233a2c54144839320a62afa9d7cabf01722fda9d6c6dd092a40229d5c4dd0181479608091e4a753125431f53a7a18218fa9d2cca51922108c6304c218bf617f426e80ab08aa11ac61053a38e1e28029d0c4910a454e7e2fc85fd18da1b5c915810ea5bf4b7c44d5111a2222f029cec71315693bd677a85d70baa3d6a77acef50ba23bc29cdc70f17814e6658b8a0302222f0a95fc0e9257d4e5e3c1878aa72b2fb43898bd6a7272f8c3898bf6a5df4bbc1c453918e1e25ba9c7cdf5031e3ad296cc2c905aa236a405c32106d50bf617e86bc8bb3202c2ec528d8d324b6291bc1ab1dda137c778521382ca15ea80bc03324253f7e2d1851509a53f6e5b8870516dd10be31c842e83e33f8c35e852d03e200927e8c1d31b1d1a561f78694904703e480b481d808a48da3d3c69705de0f2436a82031fb220744118f6d0e3e1e9c7e88fdf1fb53fde83e8f39820a162a0d0c3a1011e068479c4f41a0164a341524f3987423fda322cf391c1614ec7a042a3818617ba14ec2a30c8a0a729c6c691053d4e2e1d48de29c2b044470a5389831634e2831c48508cd3f663688fd88d63196c25286b0867b1b4c19e46cb8d96418a9c3c3cd07390a7e1ee8fd10406417c14f5385847a07e212ec30104ba0e3a9c1c12b1c7d4e060888de4a6ff071475b4da99b523b2c0d58e5a9fb31a3c7ec537d811e07a4691537b846e0d5a88cc121235644629bcc7671f294dde03c8024a6eb4d544e183b116e54c06019803106553cde193926b065910be34c9301085e18b2704ce090a7a3cda3bec03b0ef919b62448464896719b4800858f096520a637388288a33168c24e937309b214649225373893a168c268504987c641229b8c68109a11f3e34e8ae689671f3c25950478bbe162a797c0e508bd1eae3d5835e900b3cbc77e46af8dca1a4c24b88050f66217c35783708c4b18942a7502b8c6a211a5b6c59b2002411c37643a3a16a05b41d14b6b8bbe3d9a5b0cb6b20562d8438485b116d914fe28284970a7d4dbe2438466a6db01fc0ba521f8926487a815c71316d5139e3eb84e68efb087481540058e9e1df4002536b80e202b29b4c27723094d9e8a68132a6cb09ec92f4faf82b63eba9b1c0a101464a4494d8adf0032018408f8f1ca6c30394173535f9a2606646f050f3875243ca7e1c2591f854d7681f91d4a6b30e5c1ca8998822b03cc08a47af8f5e461431652f5875a4bd295dc18b2575110633c8440a58f0e64963520181964802305c6c50c1540063629000a21f19bc887433d85de0cf47e8515980d24d62217d159085d4d6e33b92fa896710f428284b2a6b3018428f50d385de0f7c869464b8be6093434b866d2132125c3254db39dba06ac6d95357849a0dc29aac3970732280a9a9c397072626ba960c69325814d469a8819d032a345a9a8cedf0322350a57bc50b15ed4d3e2d28b02a69b0364391472b849e0afa0d0c1a10f6917de6f281951c050bc62fb82f10e5541262cf90488cd309341d0808f05960dc43908668a6971a8c88253498b3e27ba9a3c103027540561b890150dd94d1611f8fbaa2af0bd419680fb22ad0cf610187b10f420cf29a1c01f02e91fd68a6813a8c4b18943fa53418b3e0e9496d50b7857608dc85b4829849a20a2960c49725814cfe1dc8fbf0ca645d299ecfb906a9489603c922495932b241aa533b8a56445290ad21502e94ce605282c4a66f1a4c37e48298d2e125c41441fb8cf607ea99ac3e3015636ca968cb891742141c5ef4aff95fe2be217ec2fd25a147861e791e0a66719fc1de86f2a66310f477352d582da4b5257fcb090a0e2bfa997c0a1252201f42c5532d939210f44f543a3a02a0e8a995c31b0d794ca60bb8e08a64f00cc018832ca51714848ad415382a64a2a992ceb71c9e06ac6d05323a6460ebc1d689f0a2430b24890532395660ec44c95321a60a2ac41648ae0a63b4c7457783ab16c94c661d8839716c944de98c9136a6171b9c7b6930a84af403412b858aa63f05b4738531d87320e4c585531b84660b7298cc399072a2aca7ffc6a11ffd4c5e0b981711fc53ea63508fa8a62b05b41ba531387260e5c4d35311838a4c3e0b682e2a61b0ec41d589a6a5df4bbc1c7530b8c8e20ea841c2fb07e6420c8b94375879a0dd212bc52d0a5e095c33053099b6a39940d58edea60f122c225530585aa0b4453c530382da39ba3ddc19719fd1e763ce87ba96730bec1f983bb167149ce1299272a6031a6431551058cfe02e488252ff891a112a97ec6770c354bee01a80330c354be61e58a18a5ef127426b52f5848e0b2413452f3a40a028296dc2ef0d824b6a978c4811001)))) (q (q (q (ReplayFast.packedGroup 6 0x17e432785fb0be21c3c389939527262f7405c86f30c6a0b9c9ce881122fa30444f9808f171517c635c853903ce1b642bb85fb0ae242b40b282a30bfe08fc10a85f90e1e14cc35285f1191631e46638cbf0c3e180c5f445f18bf2193c2fd80ed0bce257c37892a08a67079c36c82a30a7208fc845820118fa32d44088321187217846088cc50db215c4151865b0be217e432784d5199a12ac5928b97171e2dfc5c29175226218142998f7f169514e60f386d90c82079c35a84290bf214e45f686650e622fdc2f191008e63193c18986f08a73193c35587130a720b549d986f10bce2ad235ac5f90c9e32848cb8bed272a1c3c35286d917de32642f386f08c83079c2fc80b90db219046509197160a2fb2320c16501721974327828b03ce0d6c2fc84290a7225cc5f68bf7220215dc2b88547179e14a43208b1506ce47ec332cbbd18d9190605c8bf70dc617e45f686bf05462cfc2fd8bf30da617c417586b50f3643cc500453988521c3c35586a7272633342f68c6c8403079c15186b90722080419686d921160594031823f039e14c620f842118b5080632783910de6080402a823f046a14c432e8655057a00c41c886550cb6197435c864f26ea40441c645318c9e0e4437982a30cba1ae49ba838788020e1a100c2a307221ae40ae836b0c9e1bcc32e937522ae0e320f3c65d0d72193c0f386f3040214c495b93b88a63090c36b8797275a463c7f685f90bf63f2c56382a303ce08043328cb1195614d429c8531195a193c37986b70cba1ae495b91cf071a158461f854917962d745988bd10da60bbc1e486408ccb193c37985468a1b4ebc5ca42018c9e079c37982430546463c1b583070bf217ec7e5849308da1e5c9d68fed0dae17fc31986b91f2e07e42a382010a1a182638783b1140114366588cab0a7630b2100c1e50c9e1bcc15185f90bf62fdc5f78bf51682199436286d30c12203c3e087ef106a3f9c100850d24da32543558f9e8a1b17ec5fa86870bf22fbc332897704c2470c32d865d0c9e0a3426a82c7172e1ab421e93990a1a33046188c090296065c39841e784860a8c8c7836b060e17e42fd8fcb092611b43cb93ad1fda1b5c2ff82150c66196c327839106420c7c0f382e71022098405c84d50a8e2db43be870f17fe2e5a5b6cbed17ee2e544a9c6c516d91df62fc870f17de2e5c21e8cc1197e470c2fc8bef172e143421e8c871862052c3be4547a7362f0a0f3c797275a090c8c78fed0a8e0a8c1b58321063e17e42fd8fcb158e124c36b89531f3e1aac64e8c9527362eec5e181e723cf02e486680a29f3f332465f8c33193214ec9cd91e701722f0a4a9c797275a090c8c78fed0dae2f044a98c95a76e32724a9cbc10c6610a44a98bd7a75a3e924a9d39f184d253e2148c628a8f17e42fd8fcb092611b49e38951275a090c8c78f9f12aa3fb45f082a3166e2f5c5ee8953129e1b5c2ff82150be2193c1b593cb270a2ad417382d51926325463f8c9918e232747c5860504021c3c62d9393029e035c8ba880116ce151c7bf53cba78e02e48808be2a483055c906924094332b2c1e98a18a78f1b5c2fd85f9278e4efc3bb53c78bf217ec9e38fcaa7931c444bc53c780ca3e2a9e2d10127254f0e2fc85fb1f954f062fc85fb277f124c7e55079a0f230960c58179184917a62fc85ff0bd12ffe63c8bff095631d29decc09095a32fa9ddccaf195a137c60d53b9871a4dd29cccc05195612ac6574b6d8cd62db291ec161253930ee14b8c58982b30ec60a81ab189141e683c8c26a397055494e51b982c61b728cbcc710c06324a863c5fb0bfa15642334c3598de180c6434c0ba39e0caa5ded19718ad2c369508bee9583125426d43638bf217ec4fe863513ed0a8e151870f054648f42fd85f906c6463c36b8243275a0d847e58493091e2b0432d864f02462ef45868bc3162e4e645018c3318620ea4355843d185a30a45cb881109a92c3691e85fb0bf20d8c1b082a3161a463c12193ad1f96124c244848f02462b048f180b9219a0b9c05181cf03ce319c2148c9883cf1aac8e58c9518e2324c6148c012262052c29d80d30956079c8634bbd999230d43559399193a02e41734ba5998e32f42558c0a95830d8c91e85f90bf63f2c2478361275a090c36b918f054617e45608b058e1e2fba560c5f9177602e455c82e705aa327464981230a7630a21b1cb0d247a0a8c2fc864f06c60d848f1870f0db22b048dc8bee95831b6493a865b0c9e2ef463e8cc51582098416a81e919422c14173917d087a2bf2560c6d924ea331432d864f226225e44ba8bc31582411421e8ba527722e5a898c0b9219a2a9421e8a9c977b17ec31a8bbd16222fd405c90cd22622e4413589fca77345f438d53b7985214ec64953b3999a326416a9130961b0a8c389923d0bf24ecc8f18361275a090c1518bd7161a1c3c9c980b9273a0b9c16a81e918e14ece91e82a30bf217ec9d98bd717ba18d4387939301720d848f1939d161a07a463e53b38e260a8a9d7c70f172d4eb62fc85fb00ca018c31f466d8bf617f433652dd8bf617e49d686daa3cf0b5455251318bf217ec96e5053a3ce317c62e841718b5327e2fc85ff04ee17a611c81f886cb327c66742a3a47a414c53985f917da0c1c91e919d05461b5c1b280b917ee28040e285e918da315c301910118c615dc83545e9a262) (ReplayFast.packedGroup 6 0x1240a3814b18c6330428b9145197a0064105829b8dae3312105c29b0c3e307c10580dd1f4508261a58cb706621dec01485f90bfe2b0c3fe8a85198a258c586820903b631d4019919d047607e418f8b2319560dbc60f80cb018e2e921b7c0410bf617f48f28c5106de2d8430f8cbd09f6157c2354209a29e08241028c1f0c3e0a4c06084fb19792a16561834b196e055c198803b0ef6090c8f18c7503b6453c1028c1f05260a5405d8c93001601dc9058c0908da2a143914ba598121c7464947fd8bf217fc10e821f044631d46498cc5193e1c749e087fd18112b0e2fc85fb00ca2e941118ac2974b03141a58cb7066200ec3bd872312c633148f186d718ea33040ed847d229e32fc0708c1e94330cc4643803b0ef61d3401486b90bf6310c1ac813f01e64774098854516da324c10f8bbb12ee01940628a19215a1c8c60f8cbd052e114486b497792ee2e9460f81ab18c52eee09f80f30262151435c85fb00d205948568cc1009a32f250cc6b90bf6019406280e1215a28643914977974a318c06a81a50e4631449328cbf23d625da5d2c1d70bc617946608cbf08fa4d325b6cb31183e037c15790c518a2069459fcfa518c52cc60d58b11a47a318a10bc23f0bf617fc10a821710560d341568331196e310c60f81b723b92c3601d82230e452c1601d8039190e0d3462147fd821a32ac3fe823f0116108463180e906c2477c17347fd997e08fc3fe8cab0d721084631816101d20dac7cb9285202e11ec36b8cbd198217442b685450a9204e4621447b8bf208ec2fd846d08f62b0e7e58cc488f711ec8e4847501da207465e46df81d22b0c36f81ce95971c2c0f246df86b6058c36f4ac38bf217ec804835b21812aee8ec8c1e950b034c0638cbf183e00fc7c04a6f81a632fa50cccbf12ef11c465e496388da11ec23a90c719791fbe03b91828bd301dc04e4403828e044a151cc9f0bd232ac13081910121099e8568cbc84331fbc0d281a71825079e01f8043058907960f381e507a208640f282a3143108660f283c70546195432e821904ce0af21c3c3d3079228f20f3c21903ca0f1c0f382a30caa19741c38acb08060af21c3c2a303ca0f5c51741e583ce08648cc81e512c60e1c36e93ad2125079615181e516820a8c0f2870f167d258e327908e8e630cac1e241e583ca08660f392dc83cb0a8c0f289630e620ff410c82a303ca258c398837d12ee079c32d86b7208e46624bbc1e703a646624b1c633070d0b0e06e82c28fdf30f40d88c1684cf099c1c3477d806217fc2fe807f01f60092398c6550cba0af41338cba8d7f14847ce46098ae204e20f2c1e5054618242128401192118260f38a7d1919079630481e5054608640f383b715860d742008ca48c130a8c0f383fb194a1094648440384ce1b6a1c3c1e70db50cce0b1906684cf17ec2ff8237042908661338ca903ce328c1c3835d0546079c10c86b90cba0e3465183330caa196c32788ed2021086635c8ca30bf60c9c1948f8904310e1e15183fc8667010402186be84cf099c19980b9150a26c41d3899886670ccc58b83a914050cce1d883ab1361099e15185fb03ce1ae41938f8903ca195432e85f904ce015c01f88e3214a0afa133c6b903ca1974133838d06660e643878b7086671ae432e81e504ce0e3415185fb03ce0c9c7c4865506662b545b980b90bd240ea133c60904ce0cce9ac80b926a9099e35c82a30cba099c1c38ad484cf079c35c9301065203ec7f1807f054617ec1938f890caa197415f85e905b602e45018a7510460b0c0e2877d2326316210cc8230d7d079615185fb0bfe0a4c10c87ef07f63214101873103ca32a41cc839517ea02e455d41e58bf617fc151829304321fbc1fd8c850406079c652835d16221cc412685f917d20ce462083330d720e449ab87b30f0e100c5fa80b915760b24337826703ca302a201c5fb054617fc14982190fde0fec642820308061cc23f7c5fb0bfe0a8c14982190fde100464247ef8fde0a4c0f382a30bf6080c2008a6f13fa32940e2833918c2472c62047ef8526079c15187ef12c610049d28c9122f60a5c60e496385460a4c32e86b9101710041c747ef8bf617fc1518293043231fc2fd85ff05460a4c10c81e7084a32023becca318ba0634601908918551afe61f83391905100e2fd85f917d2079c36e824d05de0db414982a30d7e19ac80a858d201a47fc2018c4106723292398cb6104062b52100c06900d60daa0f3c20120d608040f38f728d6b1ad466344818902319235acccd0c3e322a240cc590c3e31b223dc47b09023302320c15d101518162fd85ff230d119e2fd85fd08ce16e423245f18a9220021b1c46519790c8e65e860318ed08060f382a30d7217e42fd85ff04023e248ce831f064608ec0fc80b9278a1b642bb85710a8e42b41b18cc5187214f42ed8cce86c717ec2f88363238e320a2f8cbf30e1e2fd21b1c3630be20ec45fb45f18e1e17c21b1c363140117c62fc85fb161914e611f9256821f043c6134533864230da100c1e70cb617e432782010a7208fc2f8896f12e6181432086d90a664114374939b22fa2db2320c5f917da25cc4b785fb17e60a8c2ff82150cb61ae43278c350c3e1b6482285770ae203b4072917d215a2e945ca46058be22f842fc8bed0a72079c36c81651f82258c0e586648be314e411f81e70cb6)) (q (ReplayFast.packedGroup 6 0x40dc6288097181205fc057804d192502be06880b123a501360268c630c6601240b086d90bda3f02026cc51012e30240bf80f50092001c3a09037028e4754057811304c202c46558307192608fc07693c10099025e62880970092039c00387411f1617b42f58cc12032330a057c0f5000e1d040c08113060e0c3c8ce8c74812f01240738c5101ea001c3a08c63236e051c0898307233a31d41878cab129e324c11f93c104f6013616e908b22460efa024c0971926253c0248fa501c630240e98199015d01260b080971926001c3b98049190e013481b820b016202440388c1f01ba3e92058c5f90bfe0984131913f18e9025e04b8b10815f177c6614097812e307c0588c0900e2001c3b98049190e013401d8205197e40dc01481470546062c63a8093043a1c9c3b7873b015e06bc0598cb6815f02bc28281cc81672db40d38c43257a3142058c097183e08fc00387730092321c026803b040a00a42fc85ff0e3a039463a821d016209ec9b282dd18a20a4c03a8fa518c6051c0d387270e7602b2058c5ff0bf21c7463a8097047e012464380070ee61d0408686550cba1ae4655832d061e07ac130918300f2314407a81810226051c09f8c6318864afc41382c4814f03d42014097800e1dcc0248c87009a1d0401f80a718ea48f46318147012e00bc03b8fe301e217a4655830f031a044a04bc0290092321c0038773009a029c63a821d040a00ec91e8c63206e3024058826126ba025c9de8581198502c606f823f05cd029e01f823f000e40dc2fc85ff006646740fc871d063e0c1c1308c091956065c0f791d3027e31448f28c42809b32fc2fc85ff01b203340698c93183e30242f4871d0fde32ac63a826103d501261028cbf046a20ac02480d9019a324c1568c1e80930124302834d188604fc1a48cb7160a00a48018751042e0dba024c23510560a4c3028349196e0d3462185f90bfe01243a8873d009a324c1568c1f036e4dac0598c0909ba137c38e8cbd18ea19b41148cc4809b18141a48cb70bf2089463a8fc5063e101c65540498c0a0d2465b834d188608d441583310caa197410b91dd19260b040d681b3044a08b46318c5118ea331406e91eb006632f47d9804d1981001e01486550cba1d340038605046a0d341a4821706622c144158c4306c632dc64991dd058204fc0d681b318c6314406e926523d632fc65e80d9009a1c8c660822d0535001e0868029190e00ec02480b1188604fc3fe83630e46001c65f80d301ae3022003c007190e02c4621813f0ffa00a401d83630e46031407980d5052603143a687c3092212142498cc1197a33148fa85490c3e029c22d93ab183d001e64380b1188604fc3fe802900760d8c39180c5009204340ed8c0901ae001c65f40d78d7217e42ff80d9019a035c6498c1f18c608fc38e85e902c23e5a003c0b106c6310c643877b0f86035424884850926330465e8cc50a92081c30f800708b1035664380b1188604fc3fe802900761d341b1872301e61ae42fd8451198231a48568cbd009a47d419d8cb716da324c06a8b3e88a3321c0588c43027e1ff4014803b0e9a0d8c391816508a215142f0857a88a30594079813f106e04c419d8cb716da324c06a905518c50d8e2fd85fd08da081413386d7198a11d45878cbc84cf11b435c85fb04ce33020edcc870162310c09f87fd007600a435c85fb06c6076c034816502c2330463180cf0e460814133c47318d2099a1b1c739018a1c8c10280e101d6307c63181ab26d5081623b8cbe83b7321c0588c43027e1ff4079803b0052076c6498205183e0344391846d0e9a1ae42fd8977025e15148568cbd08e211442278cbf09e2292a102c0d10e7225dc9b541db8162310c39c81db183e031c598936a83b701240ed8223196d076e64380b1188604fc3fe803b0ef61d34014833b040a47740ed81b318ea3144019847b24ca29bc3914223847e0abc1b5854107f2431495a40b180921ce40ab846b196e088c2328c930162145c6048363183e0abc05d80190265145e2328c93047e055c024810d0d7217e42ff871d10223e5a1b1c73908d632dc111846519260d8c23681570092321c01d8029018e04e42b98cc10296145a1b1c0b1047e4902058c5fb0bfa019406f80ed01ca307c65f8c090162137426f836288cb055c0248c87007600a432a865d0bf617f4163821f0abe0afc09980190c1218dc03280b701ba03842328c63197e32f40a391a68c6f01240ab846b196e197432a82c70abe0afc09980190c12321c10f803b0052209463181470c6e1c8a412c1570092197432a82c70abe0afc09980192461182606280d9017a13c465f455f8abe031406880cb157630222afcc87043e11ac65b8157009200ec014855f0c6e1c8c0a3814b18c6330430481d68c6f11b44b18cc5048649022afcc8702ae012401493ad198a258c586814b1982155c09c422382ae0124643803b00520a4c1118c93043e0a5c60f8133003202ec06280dd01c2318c65f81470e4611de23e84770dae3302235c22306df104c649422382ae0124643803b104a00a42358cbf06de088c660814b08fa145e3fe8722844732fc5f286d7197a331423b861f04461a9431b446b82ae08fc9e088f101da1b649068557026d0dbe06b80d318c6082e7c78c088093321c0248a188413034c3914049869632dc198877b0412) (ReplayFast.packedGroup 6 0x25a424981370e12144425991b3118d12ce25981370e12244c28888930a2f4d6c4ab843d005e00d42ce808f0b4a3512259c4b3125d1446385894689671c2409b40c980720322249c67d005e00d424e85a709b111ee21e81e91e0111de1608fc9057511d601c874a88c3448c17d8461041e2162235c3d325d1119e6f68d1f02fe39e2232c3cd258e3b2a22dceab061e3b0222cc39926a5114673887c91c81100e0e481c5111104de09b821686df10f47714137801a002c09b8ff502e904de09b805b00b2220445381c5039e229c02d8031005e00347f985bb125204d4477812b21550d8e6f792e51cf504de02d805f0b6204dc2dd857a826f16c409b888906c64d6c81a85bd111a1b6443c887d0c6612ca1b1c8890e22225a191cee725a637ba09bc32300b6016435085b103a200340058ff31fea16ec3808175078e04dc49a890311e6252c98c859f25b504de02d800d026e00c401781cb21561c4447c8939025622da191c05b00b21a842d881d1001a002c02e805f26b640d47f98ff50b761c042de851d02ea15ec1e386d90dba0dac99983230b1a15f41b181cb00b200bc02e805f0c7e0b9c7cd83171e76107c30c4363920622ac462890f038a05b40d0432380b200c402e82e71e3a0c8c4a382d511890c8e2c98ef4842f24cc1b1821706de233433f86f111364d6c4ae805b00b216942d3895103b2072c191436f92664b7c44d935b12ba23b402d8059006200cc0f4826b123243344a881d9039637721b1c93300b200bc01a805d042e4d6c999895d119a226c4b782e70e260b544a890cd12320d3621e808f1a590c8e4b7895100b200d402f89190a4a10f42858ee285470ee483b429b99ce378c0bc8dd084cf39e429d8dca846b24149ad8908845b0bcc98042298cf24bea10ec02f006a3f7a10dc43d1ed1085e9c889748417010c01f865f0cae0b12049c09309be1f72103c027006e46a20fcc3db079a2b520f7c26f163d07ae6118c19019a32620edc6d723310736003843b0646187c61a40978926025a096c77f025903d607a8089188905be32a865d0bf617fc11a8213042a3ec41a480ed216104be097817d02f632ca097cc55032a313208ac47d0a1e1ffc2b540f5807a00ec64440d784863eea06ac6a50e35032609f8114812f17e42fd900881130d34302407582b63e3a039c155224901be6138c6b03322ff2024c0532539001e0039275000e41ac24786d8800f001c618808900ea307c0248073198601bc2e185e30bc22f946318cbf197a05f406481a708e248d426f873f0e6e1f843b58511039a1a940a68cc50dae329a03ac04900e6330c03785c3000e30c401f877d18a2025c03a8c430bc6318c0a081ef01aa30249de872e81ab025c32780730cb6134490b40978092178403740499982001c61891cf1886025c06b804901e2099c03780d50bca318a06bc5450a92035a06ac1ef028a01bc2e180b3825e1d4c401856c809301cc35b865b0b16330403980071862473c6218097023a01a463480d5197a15240ae8ca700923edc6318267028a00e4661806f0b8603d40fc8c1f110a0324400409780e6025c2f7806e812f01cc32d8007249230c2039c06f00e6177c631408998a2483c0038c3121fe4adc6534075800e473c618407380de176c87f8ca7000e30c42108533195501be03a8007186201bc631815b03b6160462880970caa196c0e88ffb02a603ac06e8467188632fc2808c1f00e632f203ac007186201bc631815b03b6160462880970b7207447fd80e301d603742338089197e307c65e8c4300e7137c0d8898280df001c61880b302de33040a781db0b02314404b81ef00ea07ac2338cbd0a92278c3aa85d300de01cc65f91cd181101d62a282070eaa01d460f41eb91e207bc0b78cc1012e32fc2e9898482df076c2c08c51012e001c618815f239e310c0a081ef02de307c103857b092207aa103c5450b721d548a38073181107ae04b85f90bf6125466291a50d1905be0038c3103b647c407891cf18862f9465e815f0b02314404b807502de1d543ab85450e7a15ec91a8491197d076e66181d318c6173c0e98c63000e30c435b865b0b1603d460f8097130a06ac0594097800e30c432d86b7012e076c661858b03d607e60038c31032a064c6558c0926ca3eac6498423194d076e04b80071862160462881f923e2076c631817b1956427c36e41f98b02314404b8007186200648e68c0902f207aa04bc1f9000e30c432d86b70c9e025c661858b09a2064c07d91911811025e0038c310b0231440bd80971955081626485aa83f3074c63141ef800e30c40d281ab18a203d460f41eb98c6076e0ad91528227132493440978a66025a07cc64f0de103d601f877c81af32f406ac5fb0bfa418a044c15b0062010407c808901ba0742067c15b01c60762059d1cf188502c62ff85fd005e4dda057c233055a20aa003c007015e318a003c007194e1b7c6498007084a329a048c07301a20242057c007012f109c65340498bf217ec10d822f198a124c31f4007800e324c4a78049009b03ac2f28f8a800f001c588804d0092062c0c78c0924b6330a003c04927823314026810d0d7217e42ff800718121c749b28c7519560cb418789aa800f01240768007019e2cfa003c049009a001c81b8097012201c49328c1e812f01241308538809b01249e08cc5000e))) (q (q (ReplayFast.packedGroup 6 0x36007870f120e002e007822d006200cc7bc83b70a220034466889b026e2384005891925ea1e1c42890b51265002e005800d001e0874880400b8a220034492800b00b204dc05f822d11c200c40198f79076e2334164889b209e016c45d81cf038a02ac6c4400d845a4164116803100663de41db800d026e00bc96c88be805f0034116803100663de41db82d10592231a006c0350b6e08b402c805b006200cc7bc81cf026e0edc827802f001a075c1168137006200cc7bc83b7209e00bc0e2889f11420f4402e8ce31a560df42f4405d831605e46fb837d1b99003602d800d026608b402c803100663de40e7800b026e02ec1db904f00ba017c436887310ca21f41e880ab1b4236246b2837d034a35e201ac00f20ea08b402c805b006200cc7bc81cf026e0edc827802f006a075e6888ddf18b608d40cc8b2f0b063af201ac1cb038a22aa007c1d70452245c116800f006200cc7bc83b71196225c047813711be0b2401a805b00b200bc45b81cf038a3442008ccf50356334a007c1d7121200d40178033001e0e441ca82871195003e18781d712120a8c47c805d026e003c10888df0a2225d42018965259618e4008430f83ae04dc31b88de85474164116403583ae08b401a82a3026e413a151d0b3002108a60eb8229002325a40eb813711be0b4409b805900ba0b940eb822d20b214444ba895b026e003c02e805f054618fc34c90c903ae14444ba80110b6e0cf2008c1d70a2225d4008805f08c616d419e42a383ae23e402e8137001e084446f851112ea4b2c4b2863504063c12116c1d7026e0164005803300ba08b415180bf061e0b9424986330abe237c4b48923122e182425882d112b6232c0f4905b1b35157e187855f0e1e244a2afc4b10abe1c3c463455f8e1e12c424986330c1204dc02c805d05ca08b40eb803312ae4b641e28ef889270c3c11684930ad6244c25888c720c2157a2b5c493061e08b40eb870f122e12c446590610452256a258c13700b2017417281d70c0a0f04964430f85460c3c49081d70e1e248a187c30f092704dc1fdc8db03ae04dc38788de862302ac0958d70861f1a5c24b805900be0a8c253851f001604dc05f822d03ae00c40178033006a01742b584931b6e33646ce8d5d07f612c4187831109c61f4c38c86ed05ca368c31bc2d112d1124e05586370925156e326855a8c6f075c38788b68ad7141c28289470b62085a249c0ab11650fee01780351b6e12bc66c42178a22085a151c5110546085a1a6c1af036e38ea151c2a30b6e075c4b4833d8e26252a151c70f0b6e1c444a3422d91d2075c38788ea83b3456c0f486be83af04dc02c805d05ca075c1a6813700b200bc019803500be076496c833d1df20fec11682a30de6241c33e83950a4a244c694922f1e210fee01981d703b204dc96c833d1df20fec1a6871311a61bcc326867d0e02243c1e388e7264e0a8c17489030cd2222219ec34d26b6016c02c805d00be24fc3898956845b239c38988e883b3075c0178033050e231c1a681d7005e00cc14387131189075e116834d00b601640eb81d9026e0ef482783b9005e234448188c310ee072c1648d11011e124c47e422d845a41640eb422d83ae0ee41fd8137045a0a7e1fc901a845b08b49ad805d00be18fa116c1d7026e0e441fd822d20b21b6c1ad829f11ee236c4b083c906790a7e0eb83fb026e0ef4827822d069a016c02c81d926b6017402f8637053e235c46988d910da18d40e58ebe853f075c1fd822d069a0a7c3898942853f075c1de856b072241643458637069a0a7c38988f28c6f04dc96c82d1117d17a60c581771a0108b609b800f00ba406c9658211069208b22adc13700b200bc019805d0cb217a2259c6f10cfe0efa201c24d2719075e1fd834d026e016c007805d00be075c20185fb0d32406c88e837906d6432436e855b0af5100e0eb83fb26b6017402f840307e618fc8454403801e017409b821307f64d6c02f87010c7e195436c908b240e0bec1ac4235806200bc83941d780b601641a681d7001600340ba823510ca22ac0e5906d26b622bc81a88a3087a229a11ac00b001a05d402d8059069a075c1fd805f206a16f428e82350c6e100c25946378dce0d349ad813710d62234444887d0c9621e2259c031005e05b48368dcb19fe12cc73b4235869a1ba411a890310ee23f447f81c7087a41b230fc6c7220515ae09b824d049222fa259c4ab0ad50fee28889330a224d6c4ae84930c3e0fec1a6895100b6016401880351136076496f84b287f7144409b88e1006a4ccc1519059119a413c1fd88fb05923c5a1a6c511069a16c4499434d8b4a144409b85b111c225bc31b90cd1232016402e86f10cfe233417082cb069a226a346c3450d7a197e18b908a8c6f4d6c288805b00b2017402f85b112bd0d3601780350699187e2888919087a24ca28bc5b70b6a118a288c5110c6e187c9ad8709026e0164018803500ba236c4ab889305ca145c36388c7125e449c21e8111120e37e421283148c6f18dc30f8709118e4ccc47446378a2e144630f87091226433428845178c3e1c2444985110a2e24ba30fc7090e0a25a230cc43d1c2915ae2b5890a8c2f12b478f4609806600d430b4605826e0164017803300ba1a0412985e985ca0a2a2b5c879022223922afc9570452244a259c1cb1bcd04de09b87050e12) (ReplayFast.packedGroup 6 0xf7436785af266e2752390c9ef0e42261a39ad00113c11c861ee82f905e60bd40e981c90e16280481a85bd0b76273428d887910fa04ec72343198d721aec18c831b26663e1439046c785ea1b1c4de8713137d1b1e17a86c70b62270a363c2f50e1226fa237c20308aa11ba324c68f22bd0f76179864907ba1b1c1f383df13751b1e4c583e112fd0f76179864907ba0f1c86c43dd87ba0f8c1ef899a87bb25ec1ee897e8c930f1c17982f5130226cc1f483ed133e43644e145438d92150a280c6c71f9913d61dd8fe089cf058407582a28913093c2fc867b0cc111be055869720163d043d1864909cd115e38a85c105660abc380442d8cb61954280435984da09f427a435180fe021416042c581ba47bc27d8ff081af011424480d6812b11bc21684df012a115c3e287348067058c2bd4005a0f6448c17d825907ee1a841a88359057a0b14019815701be001441747859af239ac0d58e268c1707a485087850c150e761ce8f6f2275227e29486d521d9226e36286c91351225e6e98e710316341a449cedf1c1e05dc74e430580360c12446c1e304292226544812b154d2216092907d034a06ac6c348819dc612bc68e487d886e04ac5548b5b0f5e2792428c17f02f237923d7c59702da071c0d0430580320c121cdc6990f5d08de021823700d907661cd81d8903f207c68b8ecb032e379240fc851031a207a43cc50b0a0a275243bc9ef1392141c4e9472185ee4e1436d43778e420dda439c5490165205630f88151ed109961328603108500d601a8b5116c500d601a8b450a122d0a436c86d0d561a9c752486d9d121a9474641e78ca619340f343e587ca2d9c59b83dd15c90f961f28acf07d62c6a1f2c3e507c22b12435d1ed04211ebe31c87ae90cb3b0c757830d1bc9216642c85d50bae3d2a42ccedd0ba23b6a035c06b00ce15ea428d3891c05212e2618fb920ad210e4218ab90e122ada421c843156d21161b086da90871c4c2d88aac86e30bb41c98370905701841b548258c6a443a40fcde5032233a240ec08f0222167467944618d3a09641f8820f22461184807807f05891ffe80d93a70db51ff603490d48fdf08f4121832a8fbb0c7c0fb47c984c64752219c433088d144e2628442826b481491d412d828a11cc2a4856c81b31aac06c85128167051405940058b7e04d2001c5f90d79000610f80050e7602b4000800302591f0e31c86da8f2b028405180192225110633c86611f9a097c22080248f0f01e40ba416f825628ac7c1405982ae0162048c0d1043e40fc048400b801605ba0f8c00b03e11ac600586b08eff002c40e42fd80160bf23bec00b16d5095e00582568ef7002c841477380164b8a3b7c00b25251dae005884a8eaf002c9444755801640b23a6c00b0f291d2e00591728e83002c8b6473f80163daa39ec00b21511ce600590968e5f002c8224719801640ca376c00b1ec5094600582508dbf002c7b346c780163faa35fc00b1fc50096005802480db002c03646178d7e185c79184ab1e41185e25786168d7f34c469784a91a5919a62d881d28c970a3412a825302e918de7ec8fe52279188635b87f4822b05142a484df022918262a28c208447037c11146078d82412227bc59309ed035628180d4870f0f541c34605872e4b52148c0e10521029e0bb80a688c30fc4230459b818e4daa2b5c653108908c611892968abf1b94960455b8cce4b5a288c32526d109e613c925e853f0ec414f44ffa20e1da41dc920f221913de3648b068807002c98b900c8597100c165834b8e162522165c2cb0806011401f84b10942140434d9263069613fc27b88d5128a1444381894c8a23210c42f904b0a222cec4a045118c6a181c21d84d11222400449644ff8596011401f834b09ee1bc44a686c1125913de3838402896312c445644e1834e35ca258c7071169100e4b98955080600fc02282cb06961bc2201c70d12f10d2e32686510a010b2e02880550696255445e89270806246c28284b112f225cc378867f05ce010c01f864d0ca619fc15f88cf11c60b2c95844b186964102201c34b12aa127492993c900a20054009867d1eea100c97b434b8e160d2a249c1af036e391a241cd211de2118e2558ee688074d947f781751fd23e321fdc045008214ac2b0434b923e24b4456834b07f640d4201894c87f700fc020891107f625342cd89490a0e36f40d58e6687f7005c02b84431222014c028805507f50d2e0298051002e015402b834b206a244422183fb967624fc21e83fb0b3a222a1a5c8ad00a60144022803f008225341a581d11b3248dc72544038e0625221fdc045007e3d5c6dc84df1ea50d2e2cf888a867b13fc27b866083bf055c08281df26cd0c3e38a84ff1f250a8e005921e853f0eac1d7898c846b03cc8fa422da4d2027c13f920484531bbc79d421d8c42207c270421780161b6436e824315d9075e1ab910906a504de7a48db509be3d3205fc15f2411017e1b082fb221a0cac1db8fb880bb032c0688cda80b71a0412a8099051501661a59366806b142c2838b4c80670df408083588063002c036902304821b6a017c00b01da3e0481186da801f1a7492a92ad230a120a006cf4d1a8612ac7a3400b826e0fec1169059001e1c3c10b813700160fe400688c70ab61c02006c2170016003c1168137075e0b24387800d20b223dc201829f12c1)) (q (ReplayFast.packedGroup 6 0x10a455d425788d209b412b9147018202f44a280838d420ae4041426da28a1eec00c80b90142251212bc90f0a361e140e28a84814f3df403580a70e423df4035895f05ce0b9413d827704fa09b47fa86a104ae417492385850d611b1e38084510cae056479c430d92b628ea053c7eb15721bc4328858b0d7614b490c86f10c9a286459d91670cfe146c7be806b0146029c24a86d709b63ee4195830d08523bc46f58d1d0f463b8a186ceb9061a1eda053c6f10cfe3df4051864d0e022cec8b3806b11b221b436d8aad02ca1b1c183831f014e238c45e87a31e3d2ae63f5900d15721b5c3dd8ac2958b1aac3c24ac38a36286456184291e3a23a44ab4ac39d722aee2128ec4943328642344ab98fd61aa253dca9514f51aa628d88d90f5a1aa44e38aad12ae07245bd46a98a361aa42344ab78d4a3c92556cf230d4e3d7254ac1a7034a1aac6b84a858d5628fa3c2c78514f729ec0d381a51ac929ee6c481b11c7529be06f803094971e4c38d4a3f9c8e36540d88e76907f06947344363907e0d8a51dcea31c3605dc7784a2ba36a30ca4adc18f02fa3752442c713130913864ad888509c241f250cc6ab1e39271e43688d9135605dc3538e1c8e371c6c06a86a71931271697583c293573a246fd81771d7126a620a84271e15266e70d8d4902fe3a8a46ccef311b107d60fa9056931b06b40d78d689307063c0ca817d1ba125f618d90ce92f7392c0db8d9892873b6c72381b31ced00060a18000923749d4268449f89a6007424f925091bf45c448d88de927f24fc4a18d3d02f23a5a4bcc189033a33fa49fc17b032a24fa4bac3b1075a2a524a8c195032634ea48bc91712ea064c0c78ce28bd325442f4817919c525de0bb818b1a15246648c8d5e92eb34c40c58dfc89a3193c32d84d092df102c75a49698c9e196c26c4877853e265c1d389ae8d533c74354887683233bc479e81911a9125961be83c282171ae435b810a92c7060473d4961830639da4afc05700a615ea487c8e1121e141c5244001867200024aec2ab05c900f601c803c92b7221471b4957930a1c344c448a184fa3cd241fc8411bb205e467947bb82b2486a14dc83f053622843dd8dca92a317a46e6494f872e0ec451d494d8396071451a494b8c9a196432a932b0515251683c894517f9016e35e827100b61d324a3c3c10e7e3f324a2cc2517f205dc5fd4943832605f468249418e1e27c249fc1911a1d24e669081851cf524d668e81991de124ce6358c5f03123122497cbe5085923b667781931c351f1647687c486170c2c7628edb080a3b3a496c18b031e351a48bcebd122e377a456c1c5039622b2147c64f0cba0a3a494c26f04fe1982493d243013d249670381771d25248e4918925031a065471049259e86063c70649239daa37c40cd8ef691e72494479892319be06746f74925924a06440c6819519e52496961818f0326339a491c19b25763482479cd152576378a43bc87711e63aa40bb8e2091e7063c0be8dda90ef23cc73e81831ded121e084921488d321dc43c850913890a0e243846884e309c4141492182fe347204ac0070902305c6338c65012a2ff248dc42308223caa48cc18b031e336a48bc1991a21244e1c38a27079e28ba488cb350a122ca2185c9111e5610247944309861637746f083091bc523de1eb81c91d6d0c366fd8f0d061a3bea25cd227097223da488c40d08323cc2461c1ad035636c201ec03d1185243e4708a4092172bfc2848af692130e0c35e4907800e0a1c6008c8f19420994638487d8aaa18c235fcdc31bca06dc6aa445190fa1142085c10b0d7d24162fe9068920706cc73748ff85aa282247ecd81035638ba476c8ed1e52107478647c59d723b1420b8ece892735c42498e6088a311443e28d75036e388a479c8f31bd523ee15482de91f30de435e48f78bfe1af2479cddf0d5237c2476c41908463c4a343c6871ec1116e01c88ec8617116c185830d1d5923be6d381ad1acd23a675c8e89034a394212dc8e904b523b601b8d6291d738d40d68e9a91d323a40d381a51aa123a66e181b11aa921f63e2887d035e06b46b048e79f5a49641fc48e58d4a3952471cd330d4a34ba470c50b0a1228fa46dc8db1b29237e786840d1e3111fe389870f14c9032623f80c891b7124c76d48d99d721a9475f48bd9bfe1a946fd48b7917a22dc6a848d7847208fc19548d58e1e1c244bc48d38e262d92468c7130e1e253205bc0b701dd233e20f87d8919b1c249e248cb94f61c3498248c1828e230212dcd531b9606ac6e0408384b6020c15f47c99b0a1d160d58e328e6722347c4832c814f1a9c45788ab014e1d1439987c90d563c0a463cff321bd23161318842918700dc6b748c1829604fc72448bf8282053c6e348bd835606bc6e248bb85aa0b4446048b7835a356a459c2950532355a457c6ab1a9522ae3558e1c8c43193c32d84d48abb1574310422f845e4b9a0b7c6cd02dd20fe14d8191107d229e6c68e6f036238fa451c67113460e544c648a18302061466f429ba0e20a6a43ece2d1ce206ac6bf47c58f8a06d40d481b31ac51f1622881a7034a35aa000c29700010ad615a8b268f6f1edc50f81cb12f91ede0e481c5134d1e8e29e84af0332271a390c6f10cfe0b9a363c36b07e60efa1eed33305e626dc39086c7132a41943db886307ba1b3e2d88a0087bb) (ReplayFast.packedGroup 6 0x1c245c547458de2193c35e46c799ee06646e1448d99aa06646aa426d84da3e321d7cb3b091a0ebc97f46b18e122742308c92d0c21120e1ec83cf159911fe8a391db242e47f424c934a865f075c24143198c9a194c15e41d783ae220216dd27d08010b6616d82d900d9062618c832f031237bc0bd8dd88313260c0c48dca865f0c6423f818d12c50c6618c8de31306382a18cc47f1da605dc74b419d865e0c641944191832225440ce4629a4be23ca231c4631a41184667681931c2d0d8e1b187450c2233fc0cc8dca8c23061c0c18cde8bd317a449a8dea8bd323b40c5818f1a9112ce6af8cdb02fe361a256c1830d8d121e1e183c105020caa05ec8cf01790cee25983c084ab1aac12a401183160042130cf7d274102f605e87d88427078435580c083c307846ea89771ced07860f0897702f233ba0f0c9211bd5020e82f87588007000c907808283af12b42548d1882171d341964095842a3fcc10940038b62000a019c6a50d563c52001c0031efa042a001c08300663df492280330106025424a857b231e04247be806b00061bfc95c87868007160403c86d70e021ffc2c385890c9a196435080031faa1a341448611124d00ce04a8083092a15ec8c781090dae47fc0198f7d00d6161c2c086bd03ae0e0c0f0849f02e907860418581012a125401982610106025424a857b231e161c35e91ff0dae01ac7be803303ae16f42c081e11ebe1ac4188c4690d56245a0f0d19507061bfc243827d0e1e1c4c2c287ad176e2e242ce88bc83af16f42c085870212406c38085e903ae1ffc44686a116760b94188862903c2232c46f895b1e0e1c3c488833b1c9d078632c864d0516252c0f046b18f9210a42138f0c83af406c9bd81d68cbf0c04012431185d242e42c48581253223cc4ab8469133e0c4438689d713ce27ec4dc846f87d211ba04ac0830b02197c24e8083012a01e448d858700d6257c36d81090f76059401290910af51a3603c838102e9197e041865f012b074c04180950b02098637a8628812b1ac4041837d03a6161c2de85811efa20bc7be806b0db605942bd877f21961a342ff864f0e3620b437883c304c2025460385848d1b1a3436d46b183a6020c38085810c9a1a84378806b1efa0b9446c88af0d62064c2c247bb8db61af40b2902e8cbf3df422f462991e616122f4c7010b021cb224dc70f117111fe0cd8983030639ba1d7c4d30cfa2cec26b849b088d020e2d88082855f4b1c4c783af1381020e7be8083021716f49d040998132042c136c68104ea1982060c5e920e5020e0419035010603047be806b0d421c0432f82af093a3fcc86f909304da0b9c3f5862884db11fc36b80c11fe6437c7be909304d9197e23f81650af6123403580c11fe61b5c86f8f7d2126020c31090351f520b9c136447f81821a843808ff321be3df4849806b01061eec32f82af0f4640d423f465f80d6020c7be80c10f7640d432f47bba5ba3ea4173465f81823fd47be909300d6020c15c80bf1f5221b2060c083206a03048ed806b1efa0b9415c90930f76238a060c083206a01ac7be82e5057202fc84980830b7a127446386ff128215f4060915d1082197a060cf7d018201ac17282b92126437c1fc87a3165e255c420829a92833ddc26992f70a5a123485748c79efa030403582e521261c04897848d0af60564471486d8786197a39ec6b90d6e1cf2420c94707890abe8a591db055e0ae23f5c47f0433086460a47c59876305a3a2c84106c605f40c98cdc80ef00fc8a5807702151b1e0cc819b1a091aa60bf8183030234f2338c671075a29fa32fc29b0b0b1c4c4a0433b86720cec7854457947e115c0d3874488af36140d28d7084db161423f425588521f2205ec42108363aca041c5b10fd6020c0358f7d014e09542d585bd0afe3e1437991170cbe09b4326864f01461c0405f829b110a1e8c2c280bd01820adc00e9219158109562de825508d2020c37a8f7d014e255c80680bf00d61fac354845705ca231c43646a98dea3df405386a90dae1f1212ad00d017e16f47be80a70fd6020c479830d242e027c0518a19121e1b1c12a807d04fe1bfc33047eb8bc61faa188c9d3133a26d418889e2945b369472981b11d1524e61578714833b34740ce8ece91fb3c74355830d861a28ea472c93f12723b4a436ca3f0e1e1eb2018c0e50061161646c886d034a161435588e48b0b236447486a70b09238e3d1847e915f238c35388ae83af3fcc0eb48bd91fa3bc2455c8bd0d4e22aa4d5c09f050a48124adc70f1459020e0418a7b12b626ac0af80bf25ba0c8411f836b22360f0253dc15f0bb614cc4e3d0c30af5256e4ad85e112c126ae378864f017d25862de851a84e309c4867495b8b62020c03582b9017d1ac63588aac91fb1aac75e40838b62020a41fcd9111fa069c0d28d6c8f471e1456287a28f93236475c86d715751e8e5428a950f910c3618689611bd51c8613d929a810716f404146b18d562ada053c4910a49020e7be806b014e15fc04185ab0cbf0b9c17286a12209161641f886c85431af432f86da84af0b44150408380d6146c15c80a71efa16ac377826d04ae030404180bc857317ec2fc93a90e3509b68a281590f76483424a871a84af3df405387eb0b561bbc12b851b04da221451f8a7b0f9109b67be80a70fd616ac37782570a36271c4d586d70a36))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec851498382ee357a4bfc709170525de9578977032605f4681497792ee39b24bdc97b1c023b240c58d3692f74d7c0c7819319c925de0c38d1292bb245c20989748ceb19d4123895c92eb0d8c1be908487a3080c1e882eb06ba4a3a4b7c7091725258e976905692bb437497a469b8d9a0f3c89e839310b518ee3848bbe8c572bac3848ae688bb1a6c22e863b0c55095e12683cb04ad256e03686dc86ef09241bb826886870bbc87090290685255e1248fd320c9250e88380bf221920a631c89430c5d191e29083cb0c8e20a2261c20f09850e4e294839292a31c245da421d88aa08724a5c33b0de9251e092854e9287152c8c549418c223bb249ac0fb21091b2688b80a287271b241c9492da38a317a490c3bb1b2d225e1dd843490a3225c4288d1702ee33a2150c4252135032e42286db06ce0a82000c0cb000102d67e480b4900b20147874919978a2e7c5b18b3315c21e9c5ec4911922226ac0514911899e09b247dc147118237b23fad15d0fe91886003843b0c411fae3f58a110792283a475c74b0b1507de11d81f691c301a40308522918b495c29c87468fff23ac4a141b3836636d473281b11d3906ce3ff8d87036635ca159c8e1056521b64368e791dba06cc7244805900a3bf44628d3891f307e448948ed9e9e3bfc7988d4104ca3d121a7c103069e04ea202c4051d9625bc76048eb91d606a40d28e6091d73a640d68e3291d3069c0d28d6890db4394475464590da19123d7c7af12f64c22471cd15030e39ba46fd1e116ce28d41f68b1a90db382429a85371c0905360a2814c8c1f039c3079268829b054471e4141829a050472c460f963e04622e4c46910d90fae4cf860f07de0fac4bf43e187c21722307c9bb07d2262a0f9c60f03e62b22467c5990b262efa2e6c0e708bd172621b90eb14e50f8621b83e111bd17162e688cf0b8a172476d48df87da28e246cc1431c9117364678f4b0b9a3b72467cf511e9a174c76f48cb9e66064c76548c7a34627ca45fc70913b90e4e1768393261522f61e68b2091730f3c51c48b38dea0cca450d0f914c5105e20b8ef486d34c344f883a9161501b61b4806c855f0abc9638974911b0d141fe45c78b9e171c76e44178b96173c2e38eee880f03ec90a4405882e101c2028eb2882f3c9c20b8eb68b2b1dc485f4333919a0cca2c8c88d0b2216545be488d9726163c5df48819232366243cce0f1d3a05fc6a1486d90f2273214ccb8b011e2ad214ac86d052a0a646bb486d9afe0a5c7404841916637cc14b8d5a895f001c25784a9181920b607085228fff06d40db8e368fd338a46bd81ab1cd91ebe3d781ad035636d23d7ce65035e35ca1b9c7af06e603e41b987af00b6169c2dd81e5000e17e43858bb50fbb2f4c21e8b868f93332c2eb8c6a8f5f0dcc02d87af17be1c142dd81e48f5f0dcc2dd8aca8eb71c2c90844998e0a29521b9c5bb06e50f661e783d914210ef61e5935680db0d9c036437380b6126405f837322fe0ef41dc933b06f2074c21b83d50e1627bc5da8a63161207149c043bd893245fc174903506e6016c1c8870b13de2d8c5da8a63170e0f3c0e2816d0b3a06840cf8ab102220ef45844373893202fc02d8be11402072c0e98a730a5640d48bf8b9505d20dcc5b883b9222a0de4888843707a637921b9cbc11402164c0e58391079a1ebc0b68373157e1ed41de875b0fd1126602d8333a202447a188c01b26850c062c893488567290c2828a4c80b716ec18885b90b761f2405f82b309320c0402d4239847225f2180d17920de0c02159c7c90dde016c19985570b0215fc3ff83bb11420acc3ee82b107fd1ffe16f88fb054e1f72180c7210d1a0c042f442a9a14e0aa23eec451046d1f6601f8a6e8ee723e41e042b385661c522bac2b1055618c224cc05b092246343dc849909de228492b80550ae90a9e15382b10cc11dbe7af934b0ee115d62ba802e80b7016c2dd83118e120792180c7090e260c4217bc30105ee0efa02dc1d300b5095621489a880b7016c2c082548d1b1c4c38489f284ab155c34680bf0ffe16e42dd82370f46485c12a88e9018211a23a2c7451b2639140d88e748e8b1d146c181ab1c611d160d381a51add1a3602d85a70f9100460bb80108ae714ac7bb409388e2024a119c23312b915561d490fa8a27041c3464147828e22fa245c48b0a250ebe11d87dc805f1244017434d87e21dba10ec68f0439024e069809282e705cc3b943119746141c5c542cba64a0d346b281ad1b11016e3e4805b01f21bc4328917f25320c5c19d42378e261c24533405b83a6466405f805a83c705f40bc8c0e80b7016c2a885bb046e233407c81e2846f162c32886f11199078e35e81090d19016e3e485b90a561f6402d85750ae620b42dd80f90de21b6c1d78b3b0e8a0b2c08490f70c9a19442aa843903c6074c11b41e3905e01fc031802503c6136a11bc6f10ca619340778237057e0ffc18888de905b14ac2c586510de11f6602d92f70b761f623f5c3d10796289a3ecc67d11991f262dd88cc80b720b42b9805b0fd61dd202dc82d0fd6146c2ba9153105a1f642b9852300a2016c3e4855121ed016e1e1833b0a561274923894b00b520b683787ff8b72146a0fcc3d703f109b6902826c8fd716fc46647d9a4ea25a23e4c3630b091d6670b87591d411eee53e870726091d660bf8d468e9b) (q (ReplayFast.packedGroup 6 0x26495b86dd0132035c2998a10840b1b64121864106420a2481291230571035e806809902ba1b6410281e301ad081626480e7237e0a8a0f1c64f0172283c19086f281af1ddc36c8243013246f40ae80f50cba1ae48e7860d0a6604741c6801901e22a5407280d71f7611b44398219228e16f419940998dba02640bbc17700ca4f0c36c417781ea3e2a04cc09911e217e436c85fb1f961b7204cc09900de4034003843b00f2196c49393ad0db1026607a8099028a055e10280b9022502662c086d90eee1b74121809902ee03d40ab86d90eee1b7412180990b7205da0abc945017247f444086550d6e197433685a70ac21c84044815682ef251405c91fd110203d432a865d0bf617fc2fe9229085a170404a90350e42055e53f82bf264102664a287770dba1b6407a85ab02ae16ec2dc9147110225143bb86dd102205dc04c8a7e82af22044a2824301ea195432e85fb0bfe055c38080950b7a2e748a38811043229fc15f8a1305a2298a0abc5fb0bfa48a407a85ff03c619542e0842d007e055c03b42898e7e0f120f1c281075d055e0ab8b9d0272258c28041178d7217e42ff93850e6103d648780f5022e176c4fd81e2822f0a244c786dd022e0a2215cd3ad05c90a2607a890f03d701bc0a2c581128903d61448007087603d40a285db0bc2384c90784d10571051607a898f0dba03d408bc2890cba1ae4299838c81eb0a24003843b01ea176c2f084d1237e100a07ac6d9125a243c2d9900d0bba197414486b9071a1b741c786d90486001c2e1802d0bf217ec4088a7f1f964eb42368ac701ea02640519217256a0a040f58827040205141a48a850e4e1cec2148c49187a31649008c1681331b742fc86d90bf6197435c838d071e20447e58ac701ea11b43cb93ad048617fc2538099060e4ad418f910723fa3e348c381eb00322a1481c8007005a051408b87270fbe036204cc6550cb60f1441380988b67243c2c08a44822f001c6238cc71992045c61942b9a56a1e52144c2b90bb61b7436c82430512230448785c30caa193c2d9860d239e057408e91bd0a66006407886f3152a03949a280d708da21cc10c91c10e0206a40f283db18c205ec6274873929e32c461f887319592a5632e93ad109916ce14488c1121e22042d980e504f6479c1e145b38512243c44082b90bb61b6446085b3125b4eb48f34881925a47146248181184d16ce2d98880950b089410f8c6e8b670ae42ed86d90caa1e5c8c782891182243c32d83c10786441c04c81390b6a16cc8a3817691030ae42ed82891182243c90b85b102ef1b6432a85fb0782441c1fe90b711f231846278177185d0ae680682899182160444080b90f0e0054003843b150616c403c890f0cb629142bc85770bc200c44938063275a0ae436d828907820d841fe83e118c230bc0c78cb885131974327828923c60ff41f08531195129162fc85fb0db217bc9df86dc9183243c52281e30bb62302508d1d714222ff40c28c489183251436e91bd0c9e14cc37988c11421078e0f18bfd18d6061c6244a45921e16044fdc06f131f483c95b86dc921f178c36c8bd70db9230614782ae8df3230437c460d802a014c08e448389aa16aa0f1c1e318aa064c5fd443f89062b641e58b4a822f045c306843e85670acc487494189e2146a481c3e907c62c6a203c6590ca6101a46ccd4d131e3a9a440c00708764a4495284d08ae715cc2e0433591020cdc19a8cf91c4a05e471c488191020ce46928eb102f23a02440ce4119f605e471647e98fd222046c581b11c7922060d381a51acd1b1e8dd8bfd18be065c613406f980e01ba2d0ce1b032e35222ccc5a10b2e166452245a194821684532448d828e42140d781b70d8e1eba0a3c881028e12320d4c8d90352240c71f48f585361604479484193f6363214ac29502ee21020d6ce2b035635f20d4c1ad035238aa46ccecb1cb6069474846118992146a256c4ad19ce061c6e84199928218446f481991a3505360a688f502f606346e6414d9d6a37d40bb8e84828305340a088d91d8d243e4878a62950703ec3c3405b80b6000a53fcc2918b605dc625403380663cfc3538f1294f71a747e54a6f86fa0efa233c253163d062e0c584668f8b1f1462d43a1830635d21bbc3a106ed299e07281ef255129566f381831ce528fe8028f32941f048c09080612459051e0c9818f19a104d60738134800300047474145828e05124d5c3a9097d25e613a82850cc124fe69e89ab1d2d242e7ad8e1b0a763d5a000ce371b0e3a2c0008e8291cb4a9c472818703063392472cd030332373a3a3c27b10221d1c9b048e391ca24fc4bc88e291f739c40c18de4918319fc33e929081c303844854145918223ec0a28dc28317062c67881791bad062e0c581771a1923d647a8e6a924b283c4924a1994323b420a6c14f029928ee034811e921713b44854a279d963a440bb8e02853f0a7c5414925924a3b3a50cd3291d2928468eb8c5e91eb06046ef4853986e048c70988f510a5283e507817b031a3752507ce77030237aa4d4c3a913511ca623e872893f735640bb8d7c8ce30e5c33844bf897e2bfa485c4850a4512fe2e1890b21f907be07281ef097d26ae0bf8e0a9057018c415450187820f14977825d0d720c0c28040c190a2104c06049a9872e0ec457943d18da60f424c7c17f1c3d0f4634883d08cf7) (ReplayFast.packedGroup 6 0x2248a0828f005a193c04b80e501121bcc11f8165217e3f547f983330c9e025c11f803b01121bcc39c88d5021d00ee04d8097005a059485f80890c9e1bcc11f80070876196c8be803b09aa477c2f3802f05ba3fcc0f29043206100ee04b864f005a059485f80890de608fc7ea8ff300760cca04dc0890c9e00b437985db0b55025e016864f012e001c21d809b09a212444b480890dee01bc06a8775066616fc001814e81ab00b404b80070876026c2f084d08137022482980890cba193c04b809b09920a3401685f90dae0a8c06b8429120d026e044802d0d72057c04d83270bf217ec11e86da8137057c04b8621005a01bc2fd85ff02ca1b5c1b083670e36461c0ab82a3013627e43bf85db01aa27ba0afc08920a6467401686d70e36055e037803b012317e44fa809113dd053e87a89fe8163001c2fc8ccf18f609946074097805a025c248814f0db602c428d85b9242502c601685e1012f025c38d806f01b5025e01684950f2502260588089005a001c21d8157123625a404b88110db5055e044815700590576087800311a9055e32786f1015e01bc07c412f800e17e410c40f981b6000c09740f18bf217ec0218891039a223a058c02d0162124407c80af029e484c36d40b18162193c0a78089000e10ec26880f90de21c6c07840b1829e03e404483650112333c003843b0bf21b6c3e480b127622f4a078c59101e22ed20a7c1db0059045e382896e821f001c2fc8931122a10f44ac40f9805a1784044802d0aee01bc003843b09a2292c06dc0070bf202e64ee89f5087a2732044c02d015e02240af85330076271a057c57106e5022604480b901b602ba05cc08901721b6a078c0070bf21f7205cc02d01e2160405c40f18bf217ec11e40b9805a00ec1b980af0482022435c832b092a197407880b9077e0e3c2a080f90af6257c0ac873c81f3169c39040f1800e10ec32d864f022e09ec24140afa33202262c080888123001c21d8665233e180c8d04089805a02242f383730922484a044c03b0bf617f4016837326de1b5c058806f0122204404480af01aa1c4c4fc40af93de016c3464091805a1b5c0378007087617e438d89ef13ea21c4332403b8bb600b636e80af02ba07b4057815d01e223c400591bd0db2025c03782230a6600b432786f3051e197435c81ea805b001c0168cb1189a053c6028c73191e320c23c826300760242078c0af256e03c206bc28f000e17e406b40f180de03e40788777021e197435c838d0c9e1bcc05791bd051e001c21d865b0c9e13544e491372731043e3bb80070876196c32780f109aa02bc8de80f900de17e419089a7139227ac5ff81e9132602e410240f1815e03e43bb806f03c627bc03785848163001c21d86b70bf208ec18f84b8815f090c3bb80af01f20a24087806f0d72222c15e862104f202c492f832d01e202e41b48156821f03e403780070876276c44582bd021e3254310841d016203c40ab4289815e03e403780070876276c15e810f0c424d942148c94815f1ddc14480f900de001c21d865b0cba1ae42fc864f0bfe0ae41c686f3015e4c74196871d09aa0af215cc28901f201bc15c82bd800e17e499689da85731d1c31042a3800e10ec32785ff0476184a144c77701f201bc003843b13b627bc0878c950d56332461991b118a503e636e80f9048717e42fd93bf0db1088e36c80e702ba18341514219911e220c21e887a8127001c21d9399195e301460d8093195907ae1c682ae82ef0a3c003843b0cb6193c26a85f9273231cc4e589a503d226420a7cc5f029e32c20abc06f000e32c42b78c2c815f001c62f8cb1185a46c46264089808602bc044873c821f001c21d810e825f03d40f240f980de17bc2d280f50b62079207ac7090e0a27fa04cc70514e101de061898680df01bc07a81d280df026403780f903d603e40378077013203d40ab920f025d0516003843b0bf217ec6358c5f090219943758be6825f04bc49940f9813203d41b9806f0132057c03b8491075d01be04c80f900de1b1c03b849101ea16e43ba40f980de1b1c03b8881254a026424880f512be01ac90991d101b7025c36d406f81b603e404c80f500ee12441b980db24261ae4037895f0806121a06dc14501ea055c03bc09901ea036c1b98077241e28440bb86db03c616ec19940db813205dc36d807701b6384c19081eba41e284206dc07702a605dc36d91bd0caa17ec2fe809926de057c07a865d0d72078c1218321108a263c08e8f7d071a006442683330e02000c2de82230432253c9dd8a4c81ab1ad42eb848080ef026407a80070876196c327807706e61b1c44086f300f2160449384d101b6039449782e50a624ed203bc1eb02ee1b6c04c80f5000e10ec32d807700f216047be892680ef2204515881101aa01dc497806b051101de32a865d23b601dc0448b9d05790a2640886550cba17ec2ff85c1228e1c0404a8b9d057e086415c8a1510e21f120bbc28902ed0ebe07a857a85cb16641598cca857317ec5e28ae1173e298c3048bd8851302640af84950dae03d435c85f90bf6090c2bd8373064e08f611e93a88487384c04c417783d6026407a817706e6220412185811235090e04c80f5242e24bc9d6845f013e28ac00c82b3228a08620bbc09901ea17e42fd806b2751026636e81770131035e62b8c5f17fa099463640998dba))) (q (q (ReplayFast.packedGroup 6 0x2a742d8871315310e2e16d838a80df01bc11e4489891225fc5c244898b62121a194c02d0bdd040e09d81030651121e5c187131701095612a8487081e104c759448784aa4522241c42712ed07ce31587050e1e2ba202fc36105f6211402f905706d21f0c0f943c993860f244dd44818bb600b202fc2fb06c2017c1b4835488db2b6457e8b8f25022a72194c82322de0ca2220c709135900b62d2802c885b15544048806883f071420f4421838a0e5c981419f85da04440cf441f879a068220ec709130d101e088938a88070cb4200402d8bba00b209ac6dd062e0c9a003c00702690f9e003840683df001c0f743af800e299a1cec00712f1032e00380ca872b001c4a14373800e183a153c007054d09b6003826c86df001c87b4369800e486a138c00704e10d9600392f286b3001c4734059800e01621a7c00706b10d360038440861f001c1874345800e12f2116c00704590cf6003833c865b001c7e140bf800e02fa17ec00705f90c9e003917e863f001c79b42e5800e4d9a15fc00726750af60038ffe8573001c7d442a9800e1daa151c007259d0a3e0039286851b001c5974109800e0422144c00706890a06003920884f3001c8a64265800e452a131c00722b9090e003876c847b001c88a4119800e046207ec00701f908ee00386608473001c35e402d8b4600b2111c89f1fae211a10cc58703d508561ef9340805b16c40164145892e156c28387c70fa2138a016c0990b6200b2097d217028900b601680d781ae1c2409742058242048c0108204805b00b410a8223038a160491085ad0afa08645b78bf7179a0f3c0b690bb1ce2026c71142198b5e15f42d69221038a10ec2c682188447085401681c50876163406192210b5a15f42d782198e12001c5cb8bc317a22eac294855b0a0e1f2c7778ee90fce15242a18e470fea2c5a10ac02d042a16042c692210b5a1c3c0e283b10e0a151c10c8b9516e243bc09283cd02da21243af81ba84330714387870516e22f3c0b690bc842b1c3c061420580d2110a0f8c6b3012107b60d78e5683d7001c48441e58536485c42041e385e60d520a2c14508a1077e0e28e7083b7096c29d883e83b339cc73b84ab19fd073615b835482ef001c06f82a882bf0b7c95a859482bb0f4c7b8415788ae24e43ff402d805a1b6203bc0a32536018c03b414f879e26ca097ca710e0a29ca016c02d022f1b7407ac00724d503c6003857d165d0356003827d054d02d6003857d222901de90b80a101460aec00d80b4805b00b403b409b800e45441fe40778b0216c403b829b013101de03b86dc813303d49d18a0280ef001c2be85810d7a0c5c1e08773078a445404c827d018201da04cc007062e08041e283c10afe16047da80770182026c2ca861b14f501de07a80770e1e280a016c02d021e19342d886530ca216042be85ad01aa03c404c410f84fe4a6a04cd217013204bc05e40f18b0218cc1c5838d069e0bd417d86dd000e160490b882b0802028c2448929021e035c08b80f501e2107c0a640d5800e19342d886530ca2485c3908979122202843418063003618e41e180070afa160488a8215057e10044e2402d8afe485c2c0857d0b62033406a802d0c3649b404c81150f46030c0a7411581b61b7204cc0d701ea053449286ab0131035e53a870f14e500b62be8581242e18cc06b8115005a053e09786dc828b04e48cd813a825f001c06d888d08a1045632c838b03460e3417d84010dba1a741008fca81af001c2c092170c66299c97986611f6a093c1ff802d08a2036c05e402d805a03c206ac0070b6216bc066857d01aa035c31e861b050225f435e410f8f46030a06bc3910afa18cc06b869d01e2043c2a381151756280c5fb8bef0a0e07141b7411592a61c3c5f6410f81ea1c1438480c315ce2dbc9888ba681f31c1431d40f181e203e4535895314e903e607c870914e103e64a9870314d1035e06b86dc81e3126452b40db800e077a06bc0071f961af418b83c1222a080206ac00712f24bca066c1170a1902c633888a2813709dc11c40978cde0762049c2f503e1024636886248113033408a406f8a5e0d3201dc629031100c61f3839c805f264c1ca89bc805b253c4c483991301001e016800703a6178c003402d8db21b745eb8007812e4b7404b8089005a01bc32781650de6001c017803b005a1784003c007005a1b5c32780b1237a0224379806f0b0a0242005c96b0e222522003c02d0dae193c04d80070876134405891bd01121bcc0b2809700de17ec2ff85fd0b8615c42bb936f0fb2002c1b09187028a024c0ae803081271084049409b816200b404b823f013603b491c409b811200b405891bd0c9e1bcc04b823f0dae01bc003843b0cb6026c8be860d02ae1cbc2c240b18112193c379809700de001c21d865b0d7217e42ff800b065a1c7405884d901b61614044864f0de600b4037857101f102c604b85f90bfe022435c800b065a1c74327802d02ca01bc003843b0cb6026c26a802f000e10ec32d864f09aa179c32786f30077222c388889880170224327802d0de6025c11f86d702ca01bc003843b0cb6450401d80b122fa13443bf8491001600bc0a285e1111603c42e78cce816300ec04b91410112193c01686f30dae059403780d5253604bc017817701621bac25789ce81ab025c01680d5092217843dc40d5812e) (ReplayFast.packedGroup 6 0x42044c3af0972014c0288015002605d425780890bde0fec28a809f023a124a044c4b9075e010c00a801302ea12bc0288017007e010402b85a9013e110c306883f0112062c12d853b120112be02185db0c1a0d8c86691be8927010c00a801306c6126c0ba43af8b6212ba008c25b031600442a490aa832316c40c883af09ea0646249803f097201040c885a509c1064624984b900a20054009803f0082015c0ba85810b5a16bc3d7837d09a224ec0c88fe10a3d13462d689370b621c0c49e44938926134427ac5b111a913462d68936895f23541d7c3af12e5126e021803f00820d8c479837d0919124e2c684810322433425c804300a6014400a8013013e04741b141918972010c0288015002600fc02081750b5a16bc48e8937219a027c486850704ae0df40c844818b5e0fea21ac4f50a310fee0288057219a147a133c4df123d076645680428113170c021803f0082116412d883f02da17742ed801103c2076473c82671aea022471141db808618340098051013e014c0e7895f0316005c02b8443007e01042e885d503c242ac28e85bd07f611640ed854912550fee029805100aa015c0f143d19176232416488dc875f1c24382896a857b1c2c24b41e787ea079a127c49b1169002e468800a84171c4c384895483cf082c0f382bc83c71d6c24b40bd8cf24bda021c4b9075e22640219117017a10d444e40bda51a010c1d7889900a2015402b889505ce02f47c28fcb0e261b641ef888a80870f4400a80131f22219c22c80430902078c1df824f251a22442dd85bd110e115443f424f875e226433f83d1008a0ffc12781d511220a8c43f8455110e02bc1fd41e387a20ebc44c83bb07e2078a240c05100ae014c02a886f007e010443a836b06ba1fa20f1c86900a200fc0208055133e0b74164878480870f441d78899008601041dc848107fa0d840f144818b62222c389889487a30f4400a8013097205d401f804108a2219a1e8c3d110cd10d6384889487a300fc02084b908a222541d7889907a20eec2c0843487a3014402981cf007e010402a886905ce0b5416543af87a20eba22cc045007e01043a243d18b621c4444542418cd21b7438083df0006016c12080bc877b041c32f817487570b244ca439985a2267a1c9c459072626a44e0439387320eac4d489a286e30a2436e433f8bbe120219ed09508850bbe1ed83cd1695095e46d88c30925091e2428774848b0bd41dc8b2c84331c4c51c408181020cf20d3ceb71b42069c74341dd879a00d20aed0db0de1025e0b6819f073502561cb81c502da434c7c3815c805f14c44c289e3043226f41e6802f134e02544da86d5100e1e7c1c9839a812b08644de802f134e4c4c2988985079a278c04a83bf0cfe095c04b82ed06e20ef4122899d05463fcc4e9869b13e5025e4c28219137a1ecc3c689ef0e1227cc7f9899f0b7a0934168883d13a502567c289eb043226f401789a705da26141e69117012e264a017c531266600bc1b082f3220e21141d680bf06aa415c3f78fb903ba1f0c4f780950d1900be10c9333005e264c2988985137a0f340e989e3136a04ac17786d520ca1ec43d087f3067e0d6c12388c70dba158c02d854d07ba12ba123c10324b9086610c8ff5118d08664ce82470ed2086499f4247a24e264c164824709fe26d44d382eb06ba0f4426889ed13d618e433b90a289ff40d44e4912713262614445806f09fe08f44ce89a7048e0b2412b83a70c1627ac2be8b3a8a6316ec463450d838a125e53182370a62087453189850b7616f40018a490d12125c52082b30cce3fcc88386d91426287c31982d107521ab441988310f06191c97a8a351672282224bd0350a610876531823714c61434532821d146a449c7fa8a0911fe284c16f8a630d1626142de90351492146c1598a41092e326c64b8674843b14345328a2914c60db437385bb0b7a40d452c800314920acc52086d50db21a2424b86670c6608745308699203618e41fc8a5f0be6150c4ab8a088a8719fc882857f0de114c6532850d8e1e298a261c3f70985040608090d082a311f40a887248a0302bc7be44f9803228ea271c62709f21d0a26cc4f11059135610182c9048e4a3a264c4e106fa4aaa25ec1610db912e60298051039d01260248718875f1c1444e4241815e445c7c286db05be09049d482ab075d0f7e2b88002875f1a6443e41ef875e07bc08740df8e2a037c05d84fb003643221d6d08d06d109e613c813a81070f2c04183bc8737293c12bc25716a612e41ef8adb09922a8416489db03a60eb40e284d507360ee4581439b897a2cac264839a897b25445dc825716a60f7c56d84c915420b241f982df09790e6e1838951177212e41ef8adb15420b2412382eb06ba0f442688bb307362ec226ac2df1d6913461d392810f32187a264c25716a6449c25cc4b9176d12f64ed83df15b6293c0e983d726fd0f7e5da927104ae3fd45a9425789a213245958a4f07be0bbc5da8257160616ec5d680030daa04ac36e835b067e1e7c7b6906515424ccc25e44c9899213464a88bb889932ed412b8b0304c6441c2a88002826b02bc09a425792a2095c5dc44bd8e1e2eda12bc2570b7a2e6212bca4f176a12f43d9878d09922b6c0558256899312f43d887a11fe62cac40385bb175912f69c389da89731c3c5da44af8a4e08e224cc2d50e12)) (q (ReplayFast.packedGroup 6 0x8ac11288e50c0239fa06cc10d01160d8c07582350eb213ac24285e50a45013e045810d018e0d8c09f842511ca0a5c10f80290072074c7d285c301d6178c4cd88d90d5611f402782d70fc2023c06c411986e608b41378118835313c42f28ffb1059069e0a5802908fa08220c3c61d091505ee248834682f317dc0c7819b1d9505de46b82e6828702340e9814302ee345c54191ab164649ec9224143811a208c0e981790072009c24b802f0b0205ec7d581c500963b0c0a1920f1dba061c0d28801200604ac3d491ab060e0d7a0d2c227063a3aba0c3c0c701a6363c9328eda82f7022c9a888ca82f339040bbc50d005d02360e9808c81a304fc014803908e617c2046c08d005e077c24b408d892e00bc0d381d310a2208c0bd81a902f202342998ec2811b125c0e9802f034e2144411845102f2345c0c38edf01a2012c0bd81a9034a009c7208039052a05b41ad8143011a3abc11387270fbe095424b845102ee1ffc1368715061e137427d856b04fa143c1c7808f152109b682882ad04d9034606880d31d6e3b6c0bbc94124f213c42638176811b39040a18d17004e11440178851064a384c436831d065603440468eb70a2209dc19a8a888657012c01c88010a8a152409181211db201a401091ee863b08ac1108eb70a223ac20d2c02f10a20c744294179834a05e467d417b830a05ec68b429583a600bc0d3885100c20a02136c3351635069e24b802f02da074c24b8265086a00bc22882db0302107c9a3916f027204ec513812f00ce018400f8019013a3e6424e84cf04da069c19586591f920e3c15d82fd15de0a5443244359046033c228441f892e074c2288557022906060c0817b031a374a20ac3db07ae0f341e98ae516ce448c59b420d82da00d202ac1111bbd00be01789ee800b001410683f104b20bec02a402f805e16120e5c4970396076a1e8c02d07a202621efc28d04c60ff20f8c46f025611540f843d18b6200b42c2434d83a6105a016c34d0de20cfc34686e900590d36374834d005a0d342d2868c869b0d341e885e1069a16c433b867f083e1a2421a8667082a1c2416a89f70db218cc35688350f821cd21e8c34d07a219a41ef85ee87a319fc1e882d5082b1c244cc43d18c9a19fc21a841f0cee0d3437a83d1094e2b7c94f86170cee459a1e8c4a70bde158c057857925fe076c22c870913ee27844f48529087a1a1c4fe832f084e10a420a861705be3cb47a286d707a111663fc9291265e041422b441f894e1c3c4eb870913b219a420f86f50b62146c4e9805b082d107e387870913b200b63348713083e0f7c01644358a0e129c2348503086a1c244ec44358cd20f7c194441f805e27c220ec41d13d216c44f1871313c9107638489e487f7076c0e988f687a30aac31643bd8bd600b21acc70f16e5086e12482ed087a086c3058815101e102c945434d8e2600ba1a5c0c31d79088e1588400843b0b5475d42198b62086410e85bb16b1087638982190b762d6a10ccff30d420d2c10e83af04321c0459d85810cee19a42a28279094e16f42bf80350a360d6422b421d869615145b180030db218e45b086331fe6087458d85bd169a088c1cd434b8a8a3fcc253834b069a2c6c5af812b073610f47f9866904f2459c721894d13790d362de834b1fe60d342c78565077a2d3c58e81c90a0a1d8487143bd9eca14fc3f18b190f7e438a1d7c7130e222dba1a6c71316a90d2e24b8a370b7a28c429f8a3285fb0bf456a870915a10bf656885b10e262b3a13ac27502310b861b681f925f10b6e449900711f5060673881811bc90b66084878685530f6c45c426796fa099c3848b7e84cf2df438985b1073509461fa8044849f05b420f42178e220e6a105c7130735079e12983bb05b624820edc1db083a262a0f1d2ed2219076e4c385b11109002e00583bc80df002c03741d98016256a0e8c00b09cd064600588ea80db002c036418b80160b62085c00b021505ce005834c823f002c10b40938016024a08ec00b05f90226005877c80af002c0b9405580160aa2029c00b0ead014600591fa808b002c3a5404380161d02020c00b0dd900fe0058250804b002c36f40178016009200ac4670ef1004e38984968023127411d400b80a60144008800b116a125c02a8057002a014c028801103a2002c00b88a9116a125c0098045251a000c45885bd114a142422a8ee90baa3d62008c00b00a6014402a8057002216c490840178b5a002c029805100aa015c2dd81e28027005c2408012802f002c029805500a2015c00b84b12421005e02880570b6216f429140158e0e4842009c00b049d004600587091169002e00b808903ce014c028801103a200fc020805500160b8400983d10595004e02180510026002c7c6801700a600440e88015023a161c1be828d023e23d208ec0170112079c02a805100160b84029801103a200fc02083d10f09002e00b8011224e002a044c0110111005e00880170113082c1a58972802f004400580430c1a00540098175007e014c028801103a2010422c805703b240d404f85252102115c2de85bb03b6099a008c3af09720144009801700ae022400885890b0216bc59d811d0bc2183422389270935047659d8051002e015c2f784470a3e19f421a401181120ebc0c884b90086014c0288015002600fc0208459095e1da4893811f1f1a) (ReplayFast.packedGroup 6 0xee483791f70cd216ec24b83ad026a000c36e8317064208e42c3836304ca0dcc39087a2826b125c5588b8716c607140b681a10b3a0e6a03fc02b0dea0ee48fb8b3b00fe0ff409a82f306c2441c05f9057075a4cf203fc1d320de01fc065c961082d01fe0e986f5077241bc8fb8b3b00b602bc05f8871027a4a441888ad3021216f42c380172432146c065807f033217a48b181470b96118c26f8b74827b074c094c3630a02028a015d1f7167604340154119933e0e641d5402b8de21934380802b025a1bd401583b902321c4c1f04119825247dc837929103a60464907908480571bd41dc906f23ee00aa08cc6f5077241bc8fb81190057231c0e9812911be4a44015412d8d1a421a08cc6f10ca6193437a83b920de47dc0e98129082e499480982c1023223e443885c71dbd04a6378864d0e0204b437a83b9027a04a40e9906f23ee404c20b86f10ca247dc37a858b0d7602fc2808176827b47dc59d810c825b47dc59d810d025904c605f9106825b074c37a83b920de04a408c83e110e23b7c2e385cb015e3b6c3fe84910af5046637a83b902321c4c094c8df0119046638986f10cfe41bc948868d0dea0ee4326811906a2074c0ba88df12690466948868d07ca1eec69587090531043688380bf109503e67a785d71dc103de344814481e703e42a340d98302289a069c179147d02ce4ba88f281270edc04940ad81ca0462038c3db07b1013e18d8270808f179c1de4039850e2012015c1432109008e35d858307110066256893e80030994000801911c614cc36e80bf0001006e05786dc80330b0c000c00106c6008c00d801901ba3e940e988e5066e21e42d784251272133200dcdc902fe33f200cc00106c603748d781cf03a6058c2e188d9005605fc67e80191a8e499c3fd812c80330d8c06e801910f2000401586a91f4a239491f801a80570d8c06e81cf02c6236409e9095235e00046e480f7005604c49338545007100ae0008cf3030a24fc1b180dd003221e48d78dc91f4a23940e7816311b2074c2e1923f0ea6200c0968759003701c42a0834f127100661b1801902c2103c4724019a2660d8a000c36301ba073c1b181d3027a0d8c0aa8e371bb2343c00080f3008e04c43a9880302c623640b088e5032e24fc00d802b0031011e1b1816311b2055471b80690a8a152401cc2c50eb100ae033822b044e3a2c0158e7e8037170c023856c803304f41b181551c6e3764687800101e604c43a8804f0072058c46c8197127e009c23a91e908fa11cc74f8ea30eb213a427682911f8e4624910833b207a006c00c869d02e5013e1b1816111ca37646878197127e019c0278e7f005601c621284cc809f0c1c1b181551c6e00e40b188d902c2239409e8dd91a1e000401382270352266c06987ab02a100ae13b929480030434045817f034e0002011c0dd235d0006086808b06c600045e488d8800305fc00081b300b238dc0158545004500ae0bf810d01160d8c00081b300b238dc0798161032e24fc19888131cfe12cc063804f106e1d440158ea903a2266c23e85d10165008e086808b06c600040b084b3009e008c2a4921d0eb213740e9854b253a179474f84d3099a266c355853b09562df2011c13f02fe04340458363000205840cb893f0662204c73f84b3018e00dc027873b0e6e1d3c01188d901b2266c23e929d1f4208942664023821a022c1b18197127e05fc014915513363e9407484cd0dae077c9738ea8800305fc045810d11ca0d8c0d98001235e38dc19c8e830966013c1989095247e073c0e9816311b201c439d85e5004501c60bf83391d06031c01b804f0662022c08680290e9e498441b823504110006045810d11ca05241b18197127e06cc2598071018e00dc027833102fe00a4032806301d203ac10384cd1336170c0ef80ad1d06000414b8add0b36151439d81290e4e236423885590eb102b6086808b02fe065c49f81b30662077c4cd81490966031c01b804f0052008c39d87370e4e08bc110871708e23aa471b88d90eb215647d340238116266c2598071018e02b490182930eb2084420080230a2d08860a480c7006e013c198817f01160434014874f0e4e08bc41b8471041308b475442078116043410441b38366022c086887906c605840e7808b06c603a420984cc8367022c086887906c623940d980e9081613320d9c10d01160d8c0bf88e5066e46bc71b404f811604340d984b3018e013a0d9c10d011605fc0d3c36301ba0cc491f81cf1f4a05544728e3706720cdc7418879056e21aa027c10d01160d8c104804f0bc62362027c10d011605fc19882090b8612cc038803706c6081c11081291c6e17944cd81b3009e1332094c10d01160d8c91f9095029605fc014815500b204cc3aa929d11ca00844cd84cd04564bc40d387291d5240dc29d8e9f088604a425391f31cfd08861e988788413074c1b142078a8a0cc40958add1c6d06ce086808b096600dc0698197127e0d8c0bf802901d24a747d281d3027a05540b188e50b8638dc0d988d908fa0824400812b040d082611082271d0639fc15582772635081e01b8029040e409c3d4811106bd013e045810d02fe12cc09281b308fa034c0278e83041209b41a4842511c909b63558436845b1d642a28fa68413022c086817f06c6065c49f81d30b8604fc0148039066204ac40081df86c6)))) (q (q (q (ReplayFast.packedGroup 6 0x4f61e089a9003104360868ba70e122eaa086c70f0e0a2ea2019c033026a074c02b83c1020b16944a54033826a4a7491f909500a2073c06e80eb0066161c1444039957e1c1455e40339f5e074c84a810d020a460493f916903ee194c32c86150e0204f422580330de60a7c01c80d707b612d209ec5a30ef104160e985b1212a3ebc086923f021204f40ba867103a6425436c904d062601cc37a849f01e6035c066859d0209043636b833f021a1624269877909ae45a433c8ad32455043637a805715a616c4221810d01e504f6143927f0c960c440fd4033915622bc0cb8032826b48fc1b5412d8b5e493a086c39306761912082cf331cba06dc6d540d1945a03447268d9f03623a0a068c21f052e36fc6dd8d5f01a235ca080c1050a6a0402082ce5f1b5a06ac76b41019b66398a07fccd719f606ac68b40cb808a0a32047c08f088226c2050c70b005d023e06589ad011e0f444d2906f0141032e4d6808f07a2269404585a901431c3c4d7408f935a16dc045c713005d01f6388802e80c73b7472085491db10176318924b0c59013615382de805b00a4837826680534654006c4a700560034014842926c500a600681c3005a129c014802b1676109c4bd9177009a0174031930725fe105c2f7849680c7018c42186191409018e047881d1a8a10f4510405d940e28749be8a50809b16740c78193140e287452881e919c100b6016800d038600ac61b8482805b00ac8d54029838a003200ec02b1c2617ba006c00d0b3a165c253801d00520e6c2d8802b005a17bc2d692690b5e456409188f506c629bc9329125091a294c3848a56805b00342ce8597094e0074014839b16764bfc01685e103ad00b60158e131676129c97f859d04ca4a4493480a326c64cbc18680610d560414254883f14a500a601591ad167642540e984a715be023c22580290bca00b40c18ceb095233ba016cd090952342a014c6f5005629bc84a8b3b094e112c56f929f005234fc69584a9084a35040268d348053104c2078617009a349a00ec00d0b3a00a400e802b2356129c00e929100562cec47983bf01662574207897b0a720cbc225823f00ca0b9a00ec00d094e00ac59d802d00ba49a40518a0f01420c34032801d0952111452a405d8056238c1df836302420c0c07f8238805b1674014c1d30b622a9438492830de10036253802b167600a4045808f108600b40069095235a112c83f8aa30e1219a4552400d805a00a401b84a701162cec0e9909508961bd41be85e5001a4a7c2098616805b00a40478037005a0174045802b167646ac059806307ae0f4c1ed8a77150e3fcc55240639086129c21e91671dcd01760158a05140e04448d58dee805b00a404584a700560d8c102802b0052023c045800106c612dc2708b3b005a210a01bc02b129500b69988a06805300a4015836d129500a6253802b005200b4690926926c61aac778402d95be4a7c0e98d310d4e1aac6a78d490bda074436e4029805a129c0158b3b00523484132929101460284997806300c201f427e81fd1fee29a45058a5308f6288a014c02b16762b7c94f8d31020200048d68cdb00ba33cc01b81d3247e425401485c30bc607f42258d4d1a46032c23c814b044a14ec813410195be4a7c69886f506fa104c6a1402d80562cec5498af116d209ac5aa402b805a1bd41dc802b020228e40e291f7152641bc5a3808f16762da4923844916aa10f42ce80cb9dce2b7c6a2402b820200ac8fb80cb021a16c455f410d81960404016802b20de16c45ca8bc114e6167412740cb820200b401586f5077241bc8fb8b3b021a16b424480cb1485043601585ad079e1bec080802d0dea0ee483791f716760434421924708922a8c2ce843d026a3d1a086c6f5077200b408091f7167604b453485f3049200b437a83b900560f3c08086f10cc60e448fb8b3b025a1abc086412d879e07140b680cb034216745d7410d8b5e2932065c6fb012a032c21b41018e1200b401586f5077247dc59d81010b6216b409a8a0d152e2aac0868095151d040616a8101005a023c01586f10ca21bd41c883b920de47dc59d85b10b5a04d4086813d049204b4134816d0f0228bc2909064827b28f45ae8b21038a0e1c0958b0110463fe492682da825b09241bb8269145e1e042908374820341bc01581010b5a1222080c101025a41bc8fb802d0de2194c32686f507220ee459d8135021a1c245a58a9d148e2c9417781c502da419409586d50f6a0d0c3b381ff267206e2080c12d20de47dc24c802d00561bd41dc8b3b05be10fc3848b4b148e0ffc0e2816d021a3adc7438b25020216b4727812b091104b6015906f23ee126401686f10c9a1bd42da80030cd209042f7832124d2231448b402d80561bd41dc906f23ee2cec01689cd137e27d44ca812d136e41943d9813d0b5e275209ec2490be6157c367412d8dea0ee4378802d137e47dc4ca8249167627d42f9906f139a00ac331812d13aa1b3c1c883cf0d5d04b637a802b077247dc59d85b7019704d4086402d805641bc38480cb13a216bc01640cb8b6200ae015802f0e261bd4015807f0cd200bc8378b3b139a27d406580af083a16f44ea853f13b9032e065802e80ff04b4017402b80561bd41dc8b3b00fe04d61fe83ff05e60d844229107017e430c12187ef259a18fa03fc6f100fe00ac1e3864d0dea) (ReplayFast.packedGroup 6 0x674008802f000e074c2de85a7221a1b5c99986f31f0a193432992ff009a3efc0688119004601dc9519013063e23b407c86a507b901362de80290afa0f7a011c00700520034047819d02ca44341b393330de6008c00881d30b4e01dc18c80b70e6611740264023805216e40bd4007802200a40e985bd0b4e008c00381db0b72445c008802f2026019438589e1133228040e48565043901964f2870913d1001e01180110052074c2d388f509de044c8a1867f000d00de8a18006804716e400881d3004611fc47a8023002200a40e985bd001a023c017910d0206076c2c0857d09f6068c1fe80d1083a21b43ff85d300c5008e008802903a616f42d3800d0942008c9a59263244216042be803700ca0ff40d1808f0dba23d441580a280cb01dc47a808f03b6040c22840378052160435184a1269600440e985a7001a01bc88687b7011e19c447a8a191d9a378c1b2853b04524d3a011c5bd0052003401b910d011e008c05a83fe804700440e9802300a2036416c881e8047008c11e4037802200a40e985bd0b4e100404b803700ca01a4172806d00a20fac874809f00e101b603680ee812f16f400884010052074c2d384a105be1dbc1728097016603be0ed858108a102ce06c8f2f103d025e2de80290276014201bc5bd0022100401481d30b4e003401b805107d643a4038916b013e2c8c3db882b080901c600881d311e900de008802903a6169c01b804d00db036422f881e809b0034047806d033900de008802903a6169c077858101b204bc0ed4029802216f4006802b20de023c0148af90e162bf2006c5bd00e200440cb8097001a00dc2dc8bcf00222f841d48307178244442c984f70fda1d748939035157e44b45ca403780e200345398011012e065c5b88037079a0ea42c6813f17810036038800d0552025c1d48011032e074c18384a1009a02cc2d3857d021e0ffc04d934b077e214c7378e3f080e07940d88a52821f0044738870b092e05b45b140b3801a00da026c00d0b0200da006c09700e200440268581112e1c2c81a800d170d013603880110942043c02680b30049043e00881910167030c15e404d87760dec385801103a6065c0388097060e128424b839b018604444298def0b3a2e1c33e82a3009a4c846ef409780e2004489440718b7a0c1c250801103a6065c0d083a90166043c9a583ff00a23b2c19d83a9002216343898709046e025c5b3405180e20142087c307016600441df81a1032e074c1838011021d02ce0d083a90022065c0e985bd060e128489381a700de0964196867d016606a424c80290dde043e4298407041502ce33e86770022074c1838f5f021e42fc80e81ab10a602ca0d5c011032e074c18386ef22320c22059c0b3081e25ea0d4c67d00223ad4377800d0e261d320d3d127034216f400882df032e074c1838853034e04443dd8dde834f004410541a1802216f43464119802200bc4cf811905be10041fd4199833228941e68af481bb097406e838e82a3004428d82df0286046475c414f8022074c2c3836f0df223ca09dc2530cfe00442c085c10546079a091c52b0022074c2dc889701664cbc2b983811ee902c61c89117016104160f0847f08ad02e60a88e3d1b1606dc761401d93ba0f4413340118b620074008402d86e20ff200ed09d219a46cc08285a50056053c05c802d024600742d79158805b1694015802d022200a43848a4315362e340e281e90276377205cd09d219a46cc08285a5005622fc44d8709117e076c4fa89cd132a02e47b483db074e07a410d880f103226fc42b87890f361b2c940913913f2267c23089b6829f427486691b3020a1b942d2802b15be425422581a1117e226c0d385af0b5a1bd42f28391077e06040a789f5132a279489185f303d21b342948817086d069e8d985a5005646b40d088bf0bc6076c94f802b0de21bd401b864d14de12f48998791133e04641f78f1a834300ac0cfc03323720162082d0cd0b4a00ac04780290e122bea008c5a5232a16940158105213a16940cf8029219a2e3c01685ad0b4a067c01490cd0b5e0044244413ba2ee459436d40118b4a00a45bc85a500522a74523802b15fa42740d08011172204ec5ca41a1953a2b6423693972241004612c84610d3a00445238b25085a2bf2008c67d0021067e2d2819f20de27420cfca010b5e0f420ccc3cf07b6286a0c1c18306463b9429b8de6832f04f40e581c9005d06163848358827740ac406882482730e949874067a172363c1be8d8c803f04e409d80670042007c108805c83070c8c29a853d1bd906061e886b082ff121c0d08aa882f3086417e417386b60e4420c840482c71a843c84161880a3c9c20484111e11054647781ab03d9053e16f81190c2e27320a5c0470c2105262a98262828f16c41fe4145862e08e20a1c5c9005d04fe0b6819e827b07140e5413585ea03ae2c3823881bb097c00b40d187920f540a740c587520ec458540898b3e0e6a019c1610065016601981d30bc61b72028c1f905c228f2019c033253a074c91f81cf01d604d406e80c5212a014419f85e30b5e46b402c81050de22cec36c823d0c9a011480f834909b501660e9833f027a022489182fb25de0f1402c834901a21cb414740d183a60cfc2f185af0b5a16c42e19095027e411c27980d0827f407c068c0d7019a03cc0f9859d01a1)) (q (ReplayFast.packedGroup 6 0x48e00389fe823b001c589411b800e2cd208cc0071615045e0038bda822b001c5f1410f800e29d2083c007140504160038b408207001c5b240fd800e2f1a07cc007174103be0038ae281c3001c53840db800e2f3206cc007167903460038bea8183001c5d340b7800e2b9a05ac00717ed02ce0038b6e8163001c5f840af800e0f12053c007162d027e00385aa813b001c5bb409b800e2e4a04bc0071691023e0038ab2811b001c55e4081800e2efa03fc00716ad01ee3878b9e80ef001c1e04017808209740c8838f09461294181801680e3062416c88f280db001c0c28fda80d3001c04e827b00f62712032c00707220bec775829e80a736642708d87239e260a026c04d031e0e82027c00109c101366aa817d1aa5011607e8fb6806b001c01a8a8f0e0a2a3201ac0350b622a2201ac0070e222a32015c007066500a605f86dc803b02bc883401b880a05840b9840d08463c3a008c3170db9001e00d804d000e40d40088181210d004681a801d224e006c008819703a6001c7fa8150803b00ac4a585a70022001c28d857d0b4e00ac00d8011032e074c0148007003a16ec05881431db63b3c057802c803b004400385c10afa15fc2c085a70036065c0e9802b008a00a4058814300ca007411c83ad08ae3b3c0ab86ff00d611fc15a86ef077e013c145401b809a00440cb81d3005601140148007003640d428d83ad00a602c44a588530b1a160408284bf006a04fc13385050a162e6a029c011000e00ac81a851b009a074c893885300a6053c0128129082d014e022804d0e26030a00dc0110056065c0e9804500520c9c00d806d015e014c08a838100d101b600380111eea01b2029c01b00560c9c2958045005202bc08a8053120a0c1400580698022074c228885308fe2142029c011015e006c193852b009a065c0e980450052001c2b0806500221714470824701c2046c246401b864e16ec295805301360ff414482ff003600ac4298011000e3dd428d81d3008a23d43c38105084200d2029c01100560c9c026819703a60114003837907060c0c7ba80250242146c0618925097e142c2038266809b01340348011000e40d428d802f032e074c015804500520eb41cd8853020a12fc0888de504b6372c23f893902da0d8c10980c300690136026802b0b0e1604029404d809a01a40088007206a146c017819703a600ac022839b075a214c03b810480d3004400390350a3600bc0cb81d3005600a4034806d00e2214c1cd892500ef101c25f407180220c9c01781d30056041c1c1878710a623d2036c51b1d9626ac76d406980d216040088327005201b41bc82bf011901b60348011015e16ec295819703a60114014802d00c901a600883270b7614ac01781d3005600a4003806924a6214c25284a305b6048c08e83fc80d314ac015805386de252a015c011000e014c2e0852b07be0c9c17a80450052074c0cb802b00cb001c00885a70b02146c7388edb041a050a029c0450052001c00885bb0cd240d4999802b075a146c2c685810afa065c3b4826304720be4029806500063df421b83dd014604148558035025605b40bf406584720be402987690022146c33486dd028a0074210803512490076008851b005e10740a1801d0aca3bba029d1f1022d01160038011008a40d42dd8053266600ac2c681db032e125c1598713149a282c52d8a4314a63dec2b287cd0bb1014e0228011206a001c159851b0cd2125c0ed819710a637ac3898a230222294a022c01100a500a600880450052014e24b870b002208dc5394029805201141e6801107b62d9c3898b70808b0f1c022857d02b901162dd802900a60f1c0038669206a0eb40ae90d90b0201943f5804504c6214a032c0110a360f1c03487fe808b00440cb851b0cd2076c15981e10e42104c75c402980a60ee4014801103a60f1c02283bb000e08f40328ff5206a0b7c0a8885306de095441580a3018101961e38045047a004402983bb0772001c2e080af064e0dbc1bf82f700ca01b42d3857f022a08ec00d86d90ac2189c10081f724424bf47e5406d80a60f1c022836f0de2019600380110ca21bbc9294053878e001c008806503c6442c2e0802300a60912034c01103b90196003804d1eea0194008851b078e074c0ed81430ffe036c18540658022146c0e9802910a6249414d82b3097e11fc1d48841036a39ba026c5810de900a6008819680470e1c48983db117900361e98b36800f00a42c085b90052001c37785bd0b4e0034250857d009a008c036807100ca01dc03480110a02074c05384510ffe020405d934b065a0efc1c382ef04c6142c21b407782b20da2038c5bd002201fa032c0290b7a001c2dc804d09421bbc2be802300da004403282370e1629ca032c01100c901b60088497118e105403640238046100419683fc8047098c11e8023077d01b6008849700cb074c05f83ad10a211fc228404d805215f400386ef0022074c2de800d094201940268497118e10540468263047a1edc98f8aee809b045425085bd0052001c377857d00ca16e400881d3001a01340e5806d00d301a40cc8263122501a61dc806880db2164275870b00c62972034c70b1449019601683710805013643684510ba213c43ff4023a6960ffa003c00701ea1b7405f8007800e00a42d38011004616e47be86c8804701c40068029011e) (ReplayFast.packedGroup 6 0x48a032c69301b61b341ed86fd10c61ef4430876710ba1f9c42f878d001e03640ab82fb224602dc0559121011a094c95a8123071a04740e28065037a06fc0b581250102044427b814f012607fc1aa835b186e00cc215825b058e476c19f895c812702ac34986cd07b61bf442f878d24de0a9414e844f08a6092c16782cd024d02460078ff301b1003e07080db0662003c05a85b1029e04ac0498ff5016e0fa40e48091018207440558699037e1d943c687d722424264046828f0135024600780838b7a02d2007c0830df600ac1f680db001e44f4048400f81b60204294812b0daa21743f9854f0b5e1bec06d80c1001e115405840838106036a050c03102450256385814e812316bc060400f818202d4878885d0fe6020406d812b01821b541988529001e153c226862f0c6203442f986c50129003e07080db01820204294843702561b540ff809101620284068800f016a0fb4878869310ba05bc3d0856306820d6c8b0400f8142034406d80e1086e04ac0408529018207fc04880b1105210bc00783f501950286070843707a6036c04080c10d8a17cc0708437025614a40ff809101621b54050900b0f3e1e9441d87f70dca438c05a80c98b62053a048c4550d1e0242050c43705d6047417480a1016a3e6c07085b10086161c00040a1886e07fc07080db01820204294812b0daa43c4349885d02de1e842b190ff068102560708529086e04ac36a86590d3a1a640b280b50c860fbc05586e510b6218441d876705d207040b3880a8127038406d8437010702cc04a812280f7024c38880930b7616c403d80830e1e2f1203dc0930e021a7c2d8807a8107024c2d8901b21b216ec082870f00d60db408a8bd908aa1c0434f891915c21a1424b80ef01562c2417686c3073e020c3d987b10f6a0b342148425059e1f5c41085f50ece04e40df831509ca03244234093820a0db42dd87010d3e1a1486c901b0b621bec06e80a101fa053c07c811700061e9c168811b220e04640c782ed010602ac04940a18b761c0434f812f020e1c4c050412f8e260302083d01b028616c486c80dd020a0db42dd87010d3e1bec22a81070bae17440b0809303ba02ac1418ed915ae36ba083d01b0286115408285b121b20374126836d0e021a1437d809307c6075c055813b09ca03bc3ea87d30fb606d47ee8f6d0e3e211c41c90e70d4e0472082c6fb025e024c2dd87010d3e436480d85b101ba041419881d10e2603f407c81d7022d04162d890d9025e037437d80930e021a7c083810301f2046c08280ab05f6073c0ae8fd0820f04bc2dd87010d3e19642d881b9027645a488d8581072205740e9806d25c2171c130810682871c4c058413b8e260362097c7110b6204bc0bf8b62825f1c3c06585b1092e030c5848017005e074c8d5839b00da22849c04129822e188c08d406d80da0416082870b0e120f6c53141058056436408287110e1e125c1eb8ae0820b024c1eb80dc80db16c406b83d307b601b421b870f020901b62d880d7079a01b41eb806f036503be7de910702920eb206ec0dd0e2603ba08ac7110e1e2b841e58b62821f0a6c0ed41078b9e172c76d40dd81ba02da078c00302f903763888ae081431c4406d4093821e019e2d8801301c100e645388e90359007e00f870f007100d60a8828d015d006e95983f502c6493c417882b0035007e388809300d6037400f815107f2028200fc0dd012601ac2d885bd092e29e41eb85bb154e22240cb81d3005e00d454f8f9503ae02ac3b18aaf00ce1e8434c801f100e38fc0008a8081bb024c06e82fb07e616c42de8a79092e074c0cb8a9f039e29b206ec5b100d6024c0ed8a79092e065c54892d502da1ed43b385bd07662a7a050c5b114f2125c0e9819707ae3b2a049c06b0b62125c0e98197012600d41fb80a1152205440b940a1a0f6032c05740938b760f4c04983f5019602bc7654093954e04ac198802f152205442108ff91c7d01f695a8171012501ae1d881da800300041cd806b0142167c17a832703a601f414640a180020bd40358327256a023c07e80a1225616f406580ef01f20fcc890811b26f21e3a050c1150e12053a03ec57d075a013a000c2f500d60c9c1c881d301e2005c38981a700020eb4264406b814200bc0e982f5256a01f4083815d028604a42dd912b047204bc4cf852f0a5a159416480dd07e604ec13c812b1c9238ec280806b05b9077626e8293266a206c85c8ad710d9076e0ed85b10131076e017808b0e22048a0ecc1d3032e3b4a0e8c0db086e038405b80c103ae02c20e7c1cf21720e3a04bc1d116961c1404b41d784061a440f841d1812e1c442d88b4481d303a43a4417f8e1e05fa0e7c259164d061647881d881270bd47fe8092800f001c0c241cb800e21da086c007021900e60038038819b001c06640c5800e03120dcc007075d06d600383928367001c0f941b1800e4082079c00701e5035e00380d68133001c04c41ab800e0a7a0d4c0071351069e00388ce8347001c99141a1800e44da0cec00725a1066600389c48323001c157418f800e4c720c0c00712c905fe00388d282fb001c466417b800e4bba0b9c00708c9059600387ce82c3001c50b415d800e1eb20acc00717a9055e003896682a3001c1e1414f800e2f7a0a2c00715e5050e00389968277001c4dc412f800e279a094c00713bd))) (q (q (ReplayFast.packedGroup 6 0x4212009c0f3030619140ca81af0099002e2f0833f0016010c47980ad0562004a021c5e10085002e2f0800b00870df4016c5b10b0e00b2005c01b24ca178419f80050016248c37086a7257a010a005c33f11e64a9402085cd0976132c11d85ad00f2161c8fc84e30872002c11c405d80ba0cfc031d20f0bdd017619f858704720e0c0384049a47e42540244055808a015491285ad00e649dc2d7924f000a177c2f185e5003616c402e80cd021a03cc04c843b0a96141c2ce85a101ee399c79e81b706fa04da02ac04524ee16bc00285df0bc617942d8805d15a60cf2022d09500aa00142ef85e30bca16c42d7804500bb033408680f30a0e242c02e8e190a7a3d5202ec5370a6a384202aca8b0862411a029c0bd0866134a025c00f007100f645b86be804f11442468fab017205043d780ff007a009c0c984eb0a96363c025845b1dba069408080c7204d00f605c8141007a1ebc07f8027091a064c0d28d8f00963b7403180c71001010e02192c4809b06346af4043a71e06540cd8dde808301e41298273150600bc569810a8077006c8a38a8308a100de3878709014d00d66d4898d006900be017819f03b500ce01986dc806b268471f402f805e0b640ed807711ea46ac0174031809a014a017c077006e06d40ed801b007600c4737816d067e00bc01a829b096e384c01c8f3b09b213e49194035806e00d2018c03b067e00c201dc037036a076c00d88e3031212dc1328038806f01dc0e985b103a606d40ed801b00b2056c19f85e3000a001c079816d1d2e3a5429b8dd0806b09940ed801b035200e425b8189067e00c4737816d005e1c440a2840700fd00be01781028063076c00d81c702ba00be017817f000900be03b81d30036076c0c784210b0202240ec402583120d8c13a8285006d007e0bc82fd0572025a00dc01b00ce035a004cff50b620024002870f01b9004e074874901da0ca2004c5b1000a1c4c00282d1002601ec149801b0012007c16f849703a6065c0d18eb5000202ba00fc30307e6046c24b83c704a64ad41c681190b76065c1c8835d01fa10ac3ce880680371c3c002400980f6125c00986ff07e60f1c14980050236006c08c835d0012007c3b88fc102be037c09987e88013046c08c835d05d61a2c08b81290c6a002431981590cf6023a00fc1190736074c0cb802f0242015200dc49700260a340008042802704d403d837d07e6001404581d300261c3c0cb8713023616ec0628ff9270603f200bd36500d1003e0d581ca80131b4c26a4005800a003c10b80050b6203ca002c00f0e2200140188008800b16c40024009800a0cfc01d801b00120edc03e4009800a006c5008017038a003c035859f003e42d442a87bd001200945748a7d05be0f5c21582a10bc6441a012c06f0075002600780050076280400b801f216a21243af884f0fe607142cf8035179e14a44b689710d821b8c21b83d30daa04ac178846b037e15342a7816702d605a42b38569089a010401285af03322ea4200889f0152114c5f980090e4609e42ba82d31ca5006e5008b150222003c2cf8035002e00ec5e78005085a10dc17d833f038a006c8d6803300b238040308155084a0d4c1aa82331bf900ee00b8035179e003c5b88a01042a10dc1d2859f079a07141d1813f003e2c5417980ef108a098c1b0910707fe090c1aa852f092a02fc966823103ea18fa01ac5ad0009005e00285b101ad001624b8017000a00bc02e800f03a61c1409e83cd17c216ec5e28215166600d457082b907ee027c76f4035802e003c017870517c216ec5e28215166604f41d2805d079a04fc58480050c0e19ac5e9813103e9005e002802f00ba2d8c0e9813d002e0edc58481110186006e6f791ab096e013a00bc00f00d6030c0ec4005805e003c55890b5109214840408ae1092e00ac007802f15620ed40e9808316c6094400280170b7a0a3401a80c3235600ec00d408384924c52040c497001e2ac4339802f0c0e2d8c149805d005e074c16f9321027a0d2a00bc3f5002d0176180800e80631c14007c031016a003c2d68094806316ec007c00f0106003c38585af029d003e06d80c1010202d4366803100ba059c00780d9024603840e283db0d2a44f405b886110c611841f8907b0ece1ef40588391037a06ec31b80a5024a07fc1ab82bb06b60b1c21540818062003c06c806587e601ea018c0b30182017400780d901b603841e6812315a6020405b809b0982024405880b50da21a3c89e8637006221740ff811d0fe6032a02ec065016a01740644081838a0e5c987405d80ba02c4046811d0126030404080db08aa1b442b28fcf0fe21f9427b8122811b017403280b50b7a036c00780d904c602042b285270162030432486331089017603280b50b7a017404640178186005a046c0c100ca02d400780d901c207247f9911b016e02cc0da930f0245017603280b5001e036434c80e104c6130c3bd852d016e0584059824d0126030402e80ab0d2e07fc152808d0f15024e04180658e16053c2d780c101c2003c06c80db07b6019404980b7014207fc10786370161028603280b30d26036c06880a10239034606d86930d9a0f6c37e806510ba1fcc04980b70136003c06c80cb85e6098c1b08527128e0d5204dc00f01b2036c226845503aa02c2049c0b30d26036c36683db0dfa216c046cf6d0c0a) (ReplayFast.packedGroup 5 0x3436a812b068639040ff83f91f5a0354395400d800200340048903079a007a001c00301ea00a4001c17d001e16042de800303a6052c087400f82fa00240e980708007000c2c081d31249000600c8001003a004c00781d305360624089802712490006007801302a202bc00a800100350076009801d026202ba00ec02b239e0072015c2fb05e600ba00ec02b001e074c009801b0502018400e913522463ff401a80bb009500ae07d803b0241003e007801980ae00fa00ac18101dd003e009801b0b5a0cfc00a85e50bc200ac8839123015e003c93c8019031100ae009801b02a20644471818923fa00660a98038802b005419f85ad00260ca42bc8019005e05441ca40198026448c140818900be02ba00ac33f0026178c88380af005e016400782fb00c2056c00c838d002a028a009c013006200aa009c033005600fc009927f00160172015c02b0066004c939803f807600ba019c033002644d400e40338066004c01f8253071500fe0098033005e0ffc0f140338026448c00ec395005d004e00e8013006600bc88380f1000900ce00980650055004e00980318bc6441c019401380260bec1db803100ae05ea018c013067e16c41db837d07e2214c1b1827b000a0d8c1328031003606cc47e80ab004a13bc0864013803a006c01782f306c2441c2ed803b002615dc2bc85e1007e062c00288fd064a054c4b181cd0f4500fe1ff80511f7a054c16d403b8b0e098a018c031003500762d6801d005e0014004817c806b098c2be88b2805b006c0ed87a304ca084a013c00502fa000e2dd8503004e16f400280090006006c01685870afa14b402186d9009a00d48a3806700761bfc1d6803f034200e2033c503004e00b42be852d000a000c02186d9006a01341cd849d0012033c033937103421912033c503004e00b42be852d000a000c36c803501c6123c08f404d8afa161c004807b0dfe054401fc49d0d0200fa01dc1db00e2238c0a9803a80870014016857d0006140c1a64011802208e2016c0050006009c0048503005e1b6411c82f9005a16045698787006b134c05e922a805b0014004802f0472000c0138f770022074c0ed800300f61b7437f80f50d56043c0f7814c804f16f400280270e1e0672013c0050a161424386809c802716d400180048017004c021802d026a1794009800b004e4462016c0130bc200b2013c38507cd004e00d92650bc2179419f8027006a16c406988f30b9a131400940358bca4994013801b239e00d495b841b0171009e00d85ad24ca17842f2833f0b8601348e78fab0172019c207802680cf4a945418b2310a50136026851301d501362f2833f00da)) (q (ReplayFast.packedGroup 4 0x6001833f001200040038363212a01540298f76800f0004001833f0012003c0c488fd0362005c1bc80e504f605dc0574001800616c40018167067e0024000800b0622051c01185af0b120044006812d00aa001c32c80850ef2488c1ce8040801b000c2d680011ff2006c19f8009210a0994006401180060cfc00890850362034a008c5e3247a1b72005c0f3000616b40008ff900360024008800b04ca039492f827f04f649b4137845f1ef24dcc01b83450222088c024803c8027111c05e84428023161c0f580030b5a00047fc801b0012002c132800d001f178c0718fa50db9003616586ab04ad002e0018587067e002c2f18239070223ca005c00900060ca425e8587051a0162003c1c30036000491f83fd000e04341cb847705c606ca004c0030bca006c00180470002002c007802f001200341b18265030e004432b858b0aba013c12d883f0a7a03ca008c363004a0dca006c00d001e30dc36e400f8006011c006800b0dba061407388e306420d8a006c5e1000705f4008800d00060004004805b00f600bc00781d30dfe157436e815106420d8c012827b00590046001817d00b615f4007c009002200ba006c00d0df605f2006c17d0b7605f4387816700060e44000800902a2042400d81d31ff24db40ba815d010e1c4c07e811b0206) (ReplayFast.packedGroup 1 0x76c00280030012000400380bf0651001e0018009067e00040038fb7004201d484a801309a60112003d27700c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27471 : (runProg 6 (evenMask 217) (s27471,get4 s27471 0) p27471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h109 h111 h120 h122 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27471 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4900 u78 78) u120 120),Z926,Z926⟩,⟨(R (R Z1604 u79 79) u96 96),Z5982,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2560,Z7124,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4010 u78 78) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,Z5081,Z1119,Z1119⟩,⟨(R u4 Z1838 4),Z6406,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2789 117),Z7323,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4384 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5369 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2026,Z6767,Z2026,Z2026⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7542,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z658,(R (R Z4737 u78 78) u79 79),Z658,Z658⟩,⟨Z1479,Z5673,Z1479,Z1479⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6924,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z4946 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6074,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2634,Z7168,Z2634,Z2634⟩⟩,⟨⟨(R Z279 u78 78),(R Z4062 u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1153,(R Z5150 u106 106),Z1153,Z1153⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6486,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2847 117),Z7379,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4538 u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,Z5430,Z1326,Z1326⟩,⟨(R Z2080 u120 120),Z6789,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3341,Z7663,Z3341,Z3341⟩⟩,⟨⟨Z676,(R Z4783 u78 78),Z676,Z676⟩,⟨Z1508,Z5736,Z1508,Z1508⟩,⟨Z2368,Z6973,Z2368,Z2368⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4995 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1744,Z6198,Z1744,Z1744⟩,⟨(R u53 Z2722 53),Z7193,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4124,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1179,Z5192,Z1179,Z1179⟩,⟨Z1961,Z6610,Z1961,Z1961⟩,⟨(R u57 Z2952 57),Z7434,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4652,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1366,Z5508,Z1366,Z1366⟩,⟨Z2159,Z6850,Z2159,Z2159⟩,⟨Z3413,Z7759,Z3413,Z3413⟩⟩,⟨⟨(R Z731 u47 47),(R Z4824 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5785 u106 106) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7037,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R Z5037 u79 79),Z1076,Z1076⟩,⟨Z1808,Z6314,Z1808,Z1808⟩,⟨(R (R u117 Z2752 117) u125 125),Z7259,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),Z4250,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1231 u120 120),(R Z5294 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z1998 u47 47),Z6734,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7459,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4694 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1424 124),Z5567,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2239 u123 123),Z6901,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3462⟩,⟨⟨(R u65 Z845 65),(R (R Z4867 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,(R Z5849 u120 120),Z1566,Z1566⟩,⟨(R u111 Z2485 111),Z7071,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z4914 u79 79),Z941,Z941⟩,⟨(R u32 Z1609 32),Z5998,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,Z7132,Z2582,Z2582⟩⟩,⟨⟨Z225,(R Z4022 u78 78),Z225,Z225⟩,⟨Z1124,Z5095,Z1124,Z1124⟩,⟨(R u68 Z1854 68),Z6422,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z7337,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,(R Z5399 u120 120),Z1299,Z1299⟩,⟨Z2038,Z6771,Z2038,Z2038⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7633,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨Z662,(R (R Z4749 u78 78) u79 79),Z662,Z662⟩,⟨(R Z1496 u125 125),Z5691,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6934,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4959 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6122,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2649,Z7177,Z2649,Z2649⟩⟩,⟨⟨Z290,(R Z4088 u79 79),Z290,Z290⟩,⟨Z1158,(R Z5161 u120 120),Z1158,Z1158⟩,⟨Z1935,Z6534,Z1935,Z1935⟩,⟨Z2878,Z7393,Z2878,Z2878⟩⟩,⟨⟨Z506,(R Z4554 u106 106),Z506,Z506⟩,⟨(R Z1337 u122 122),Z5462,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2086 57),Z6819,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3355,Z7691,Z3355,Z3355⟩⟩,⟨⟨Z708,(R Z4793 u78 78),Z708,Z708⟩,⟨(R u32 Z1512 32),(R Z5749 u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2388,Z6992,Z2388,Z2388⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R Z5005 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1763 u106 106),Z6234,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2735 53),Z7197,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4176 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),Z5220,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1965,Z6654,Z1965,Z1965⟩,⟨(R u57 Z2956 57),Z7440,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4660 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1372,Z5530,Z1372,Z1372⟩,⟨Z2198,Z6870,Z2198,Z2198⟩,⟨Z3420,Z7778,Z3420,Z3420⟩⟩,⟨⟨(R u32 Z768 32),(R Z4842 u78 78),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1554 32),(R Z5807 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2467,Z7049,Z2467,Z2467⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3980 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,(R (R Z5043 u79 79) u120 120),Z1100,Z1100⟩,⟨Z1816,Z6330,Z1816,Z1816⟩,⟨(R u53 Z2757 53),Z7281,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4298 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,(R Z5309 u120 120),Z1235,Z1235⟩,⟨Z2007,Z6739,Z2007,Z2007⟩,⟨Z3158,Z7468,Z3158,Z3158⟩⟩,⟨⟨Z600,(R Z4714 u120 120),Z600,Z600⟩,⟨(R u124 Z1436 124),(R Z5573 u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2246,Z6907,Z2246,Z2246⟩,Z3467⟩,⟨⟨Z882,(R Z4875 u78 78),Z882,Z882⟩,⟨Z1570,Z5856,Z1570,Z1570⟩,⟨Z2493,Z7075,Z2493,Z2493⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R Z4923 u79 79),Z964,Z964⟩,⟨(R u32 Z1614 32),Z6022,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,Z7146,Z2602,Z2602⟩⟩,⟨⟨Z249,(R Z4032 u78 78),Z249,Z249⟩,⟨Z1128,Z5108,Z1128,Z1128⟩,⟨(R u68 Z1862 68),Z6458,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z7353,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z459,Z4488,Z459,Z459⟩,⟨Z1308,Z5411,Z1308,Z1308⟩,⟨Z2055,Z6781,Z2055,Z2055⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7644,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨Z666,(R Z4756 u78 78),Z666,Z666⟩,⟨Z1500,Z5701,Z1500,Z1500⟩,⟨Z2360,Z6938,Z2360,Z2360⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4968 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),Z6138,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),Z7181,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z304,(R Z4104 u79 79),Z304,Z304⟩,⟨Z1164,(R Z5174 u120 120),Z1164,Z1164⟩,⟨Z1943,Z6550,Z1943,Z1943⟩,⟨(R u57 Z2927 57),Z7414,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,(R (R Z4576 u106 106) u120 120),Z517,Z517⟩,⟨Z1341,Z5480,Z1341,Z1341⟩,⟨Z2138,Z6825,Z2138,Z2138⟩,⟨Z3375,Z7735,Z3375,Z3375⟩⟩,⟨⟨Z716,(R Z4798 u78 78),Z716,Z716⟩,⟨(R u32 Z1516 32),(R Z5768 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z7003,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5015 u79 79) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1773,Z6262,Z1773,Z1773⟩,⟨(R u117 Z2740 117),Z7232,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4198,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),(R Z5231 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1971,Z6713,Z1971,Z1971⟩,⟨(R u57 Z3013 57),Z7448,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4670,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1389 u123 123),(R Z5538 u120 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u111 Z2216 111),Z6884,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3427,Z7787,Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4848 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1558 32),Z5816,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u64 Z2471 64),Z7058,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3988 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1107,(R (R Z5052 u79 79) u120 120),Z1107,Z1107⟩,⟨(R u4 Z1825 4),Z6354,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),Z7298,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R Z4332 u106 106),Z387,Z387⟩,⟨(R u57 Z1250 57),(R Z5336 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2012 111),Z6743,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7475,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4719 u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1469,(R Z5583 u120 120),Z1469,Z1469⟩,⟨(R u124 Z2274 124),Z6911,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3488⟩,⟨⟨Z895,(R Z4887 u78 78),Z895,Z895⟩,⟨Z1590,(R Z5864 u120 120),Z1590,Z1590⟩,⟨Z2507,Z7080,Z2507,Z2507⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z4936 u79 79),Z969,Z969⟩,⟨(R u32 Z1618 32),Z6054,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2610 u122 122),Z7158,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z264,(R Z4044 u78 78),Z264,Z264⟩,⟨Z1137,Z5131,Z1137,Z1137⟩,⟨(R u117 Z1900 117),Z6470,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),Z7364,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z466,Z4510,Z466,Z466⟩,⟨Z1316,Z5420,Z1316,Z1316⟩,⟨Z2071,Z6785,Z2071,Z2071⟩,⟨Z3331,Z7654,Z3331,Z3331⟩⟩,⟨⟨Z670,(R Z4767 u78 78),Z670,Z670⟩,⟨(R u32 Z1504 32),(R Z5710 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2364,Z6942,Z2364,Z2364⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4975 u79 79) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1706,Z6162,Z1706,Z1706⟩,⟨(R u124 Z2694 124),Z7189,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z323,(R Z4116 u79 79),Z323,Z323⟩,⟨Z1174,Z5182,Z1174,Z1174⟩,⟨Z1951,Z6586,Z1951,Z1951⟩,⟨(R u121 Z2943 121),Z7428,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4614,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1349,(R Z5495 u120 120),Z1349,Z1349⟩,⟨Z2150,Z6839,Z2150,Z2150⟩,⟨Z3384,Z7744,Z3384,Z3384⟩⟩,⟨⟨Z726,(R Z4811 u78 78),Z726,Z726⟩,⟨Z1533,(R Z5773 u106 106),Z1533,Z1533⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7012,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z5022 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1789,Z6298,Z1789,Z1789⟩,⟨(R u117 Z2745 117),Z7243,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4234,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1209,Z5257,Z1209,Z1209⟩,⟨Z1975,Z6725,Z1975,Z1975⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7454,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4680 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1393 u123 123),Z5552,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2224,Z6891,Z2224,Z2224⟩,⟨Z3451,Z7818,Z3451,Z3451⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4858 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1562 32),(R Z5843 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2476 u47 47),Z7064,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4002 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨(R u4 Z1833 4),Z6378,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2785 117),Z7302,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4362,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5356,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2020 111),Z6751,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7502,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z654,Z4732,Z654,Z654⟩,⟨Z1474,Z5662,Z1474,Z1474⟩,⟨(R u124 Z2287 124),Z6920,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3498⟩,⟨⟨Z913,(R (R Z4894 u78 78) u120 120),Z913,Z913⟩,⟨(R (R Z1600 u79 79) u96 96),Z5958,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7110,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z4903 u78 78),Z935,Z935⟩,⟨(R Z1605 u79 79),Z5986,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2576,Z7128,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4012 u78 78) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1120,Z5086,Z1120,Z1120⟩,⟨(R u68 Z1848 68),Z6410,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2805 u120 120),Z7328,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4394,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5375 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6768,Z2030,Z2030⟩,⟨(R u64 Z3266 64),Z7555,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z659,(R (R Z4740 u78 78) u79 79),Z659,Z659⟩,⟨Z1485,(R Z5676 u120 120),Z1485,Z1485⟩,⟨(R u109 Z2328 109),Z6925,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z4948 u79 79) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1623 32),Z6078,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2635,Z7173,Z2635,Z2635⟩⟩,⟨⟨(R Z280 u78 78),(R Z4074 u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1154,(R (R Z5153 u106 106) u120 120),Z1154,Z1154⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6494,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2848 117),Z7384,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4546,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,(R Z5450 u120 120),Z1328,Z1328⟩,⟨(R Z2081 u120 120),Z6802,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3351,Z7674,Z3351,Z3351⟩⟩,⟨⟨Z678,(R Z4785 u78 78),Z678,Z678⟩,⟨Z1509,Z5737,Z1509,Z1509⟩,⟨(R u109 Z2376 109),Z6976,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4998 u79 79) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1760 u106 106),Z6202,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2725 53),Z7194,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z333 u79 79),Z4134,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1180,Z5207,Z1180,Z1180⟩,⟨Z1962,Z6614,Z1962,Z1962⟩,⟨(R u57 Z2953 57),Z7435,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4654,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,Z5521,Z1367,Z1367⟩,⟨Z2161,Z6852,Z2161,Z2161⟩,⟨Z3415,Z7764,Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z4825 u78 78),Z758,Z758⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5788 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2454,Z7038,Z2454,Z2454⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R (R Z5038 u79 79) u120 120),Z1088,Z1088⟩,⟨Z1813,Z6318,Z1813,Z1813⟩,⟨Z2753,Z7260,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z4252,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5296,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2001 u47 47),Z6736,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7462,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4696 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1429 124),(R Z5568 u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2242,Z6902,Z2242,Z2242⟩,Z3463⟩,⟨⟨(R u65 Z851 65),(R Z4869 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1567,Z5852,Z1567,Z1567⟩,⟨(R u111 Z2487 111),Z7072,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R (R Z4917 u79 79) u120 120),Z942,Z942⟩,⟨(R u32 Z1611 32),Z6002,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,Z7133,Z2585,Z2585⟩⟩,⟨⟨Z228,(R Z4024 u78 78),Z228,Z228⟩,⟨Z1125,(R Z5098 u120 120),Z1125,Z1125⟩,⟨(R u68 Z1857 68),Z6426,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),Z7339,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,(R Z4474 u106 106),Z436,Z436⟩,⟨Z1300,Z5401,Z1300,Z1300⟩,⟨Z2044,Z6773,Z2044,Z2044⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7634,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z663,(R (R Z4750 u78 78) u79 79),Z663,Z663⟩,⟨(R Z1497 u125 125),Z5692,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6935,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4962 u79 79) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1627 32),Z6126,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2660 u123 123),Z7178,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z301,(R Z4094 u79 79),Z301,Z301⟩,⟨Z1160,Z5164,Z1160,Z1160⟩,⟨Z1937,Z6538,Z1937,Z1937⟩,⟨(R u64 Z2879 64),Z7400,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z512,(R Z4556 u106 106),Z512,Z512⟩,⟨(R Z1338 u122 122),(R Z5466 u106 106),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6820,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3357,Z7699,Z3357,Z3357⟩⟩,⟨⟨Z710,(R Z4794 u78 78),Z710,Z710⟩,⟨(R u32 Z1513 32),Z5752,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6997,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1036 53),(R Z5007 u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1764 u106 106),Z6246,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2736 53),Z7198,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4182,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,Z5221,Z1186,Z1186⟩,⟨Z1966,Z6658,Z1966,Z1966⟩,⟨(R u57 Z3010 57),Z7444,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4666,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1373,Z5531,Z1373,Z1373⟩,⟨(R Z2210 u47 47),Z6872,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3422,Z7782,Z3422,Z3422⟩⟩,⟨⟨(R u32 Z774 32),(R Z4843 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1555 32),Z5810,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u64 Z2468 64),Z7053,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3982 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1101,(R Z5046 u79 79),Z1101,Z1101⟩,⟨Z1817,Z6334,Z1817,Z1817⟩,⟨(R u53 Z2758 53),Z7295,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4306,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),Z5312,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2008 111),Z6740,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u64 Z3174 64),Z7469,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z601,(R Z4716 u120 120),Z601,Z601⟩,⟨(R Z1441 u96 96),(R Z5577 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2264,Z6908,Z2264,Z2264⟩,Z3469⟩,⟨⟨Z885,(R Z4883 u78 78),Z885,Z885⟩,⟨Z1571,(R Z5858 u120 120),Z1571,Z1571⟩,⟨Z2495,Z7076,Z2495,Z2495⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,(R Z4930 u79 79),Z966,Z966⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6034,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2607 u122 122),Z7147,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z250,(R (R Z4034 u78 78) u120 120),Z250,Z250⟩,⟨Z1129,(R Z5111 u120 120),Z1129,Z1129⟩,⟨(R u68 Z1863 68),Z6462,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z7356,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z461,(R Z4498 u120 120),Z461,Z461⟩,⟨Z1310,(R Z5413 u120 120),Z1310,Z1310⟩,⟨Z2056,Z6782,Z2056,Z2056⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7646,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨Z667,(R Z4761 u78 78),Z667,Z667⟩,⟨(R u32 Z1501 32),(R Z5703 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2361,Z6939,Z2361,Z2361⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4969 u79 79) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),Z6146,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7182,Z2666,Z2666⟩⟩,⟨⟨Z306,(R (R Z4106 u79 79) u120 120),Z306,Z306⟩,⟨Z1165,Z5176,Z1165,Z1165⟩,⟨Z1945,Z6554,Z1945,Z1945⟩,⟨(R u57 Z2928 57),Z7423,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4586 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1343,(R Z5490 u120 120),Z1343,Z1343⟩,⟨Z2145,Z6827,Z2145,Z2145⟩,⟨Z3376,Z7737,Z3376,Z3376⟩⟩,⟨⟨Z717,(R Z4799 u78 78),Z717,Z717⟩,⟨Z1517,(R Z5769 u106 106),Z1517,Z1517⟩,⟨(R u111 Z2432 111),Z7004,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5017 u79 79) u106 106) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1776,Z6270,Z1776,Z1776⟩,⟨(R u117 Z2741 117),Z7234,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4226,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1193 32),Z5233,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1972,Z6715,Z1972,Z1972⟩,⟨(R u57 Z3014 57),Z7449,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4671,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1390 u123 123),(R Z5544 u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2219,Z6885,Z2219,Z2219⟩,⟨Z3430,Z7799,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4852 u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1559 32),(R Z5839 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2472,Z7059,Z2472,Z2472⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z3990 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,(R (R Z5053 u79 79) u120 120),Z1108,Z1108⟩,⟨(R u4 Z1827 4),Z6362,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),Z7299,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4342,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5338,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 Z2014 111),Z6744,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7477,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4720 u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1470,Z5586,Z1470,Z1470⟩,⟨(R u124 Z2276 124),Z6913,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3489⟩,⟨⟨Z899,(R Z4888 u78 78),Z899,Z899⟩,⟨Z1592,(R Z5865 u120 120),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7098,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z4938 u79 79),Z970,Z970⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6062,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R Z2611 u122 122),Z7159,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z270,(R Z4046 u78 78),Z270,Z270⟩,⟨Z1146,(R Z5134 u120 120),Z1146,Z1146⟩,⟨(R u117 Z1903 117),Z6471,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),Z7365,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4512,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1319,Z5424,Z1319,Z1319⟩,⟨(R Z2077 u120 120),Z6786,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3333,Z7655,Z3333,Z3333⟩⟩,⟨⟨Z671,(R Z4769 u78 78),Z671,Z671⟩,⟨Z1505,(R (R Z5713 u106 106) u120 120),Z1505,Z1505⟩,⟨Z2365,Z6947,Z2365,Z2365⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4977 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1712,Z6170,Z1712,Z1712⟩,⟨(R u124 Z2700 124),Z7190,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4118 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1176,Z5186,Z1176,Z1176⟩,⟨Z1954,Z6594,Z1954,Z1954⟩,⟨(R u121 Z2944 121),Z7429,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4616,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1358,(R Z5499 u120 120),Z1358,Z1358⟩,⟨Z2151,Z6842,Z2151,Z2151⟩,⟨Z3385,Z7754,Z3385,Z3385⟩⟩,⟨⟨(R Z728 u47 47),(R Z4812 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1535,(R Z5778 u106 106),Z1535,Z1535⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7018,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z5025 u79 79) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1790,Z6302,Z1790,Z1790⟩,⟨(R u117 Z2747 117),Z7248,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4238 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1211,(R Z5270 u106 106),Z1211,Z1211⟩,⟨Z1976,Z6727,Z1976,Z1976⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7455,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4686,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,(R Z5555 u120 120),Z1394,Z1394⟩,⟨(R u111 Z2226 111),Z6892,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3456,Z7833,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4861 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1563 32),Z5845,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 Z2481 111),Z7066,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4004 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,Z5071,Z1116,Z1116⟩,⟨(R u4 Z1834 4),Z6386,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2786 117),Z7303,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4364,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5359 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2021 111),Z6755,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3211,Z7506,Z3211,Z3211⟩⟩,⟨⟨Z655,(R (R Z4734 u78 78) u79 79),Z655,Z655⟩,⟨Z1475,(R Z5665 u106 106),Z1475,Z1475⟩,⟨(R Z2290 u106 106),Z6921,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3500⟩,⟨⟨Z914,(R Z4896 u78 78),Z914,Z914⟩,⟨(R Z1601 u96 96),Z5966,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7112,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z4905 u79 79),Z938,Z938⟩,⟨(R u32 Z1607 32),Z5990,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2580,Z7129,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z218 65),(R Z4013 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,Z5087,Z1122,Z1122⟩,⟨(R u68 Z1851 68),Z6414,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z7333,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z4398,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R Z5381 u106 106),Z1282,Z1282⟩,⟨Z2032,Z6769,Z2032,Z2032⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7576,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨Z660,(R (R Z4744 u78 78) u79 79),Z660,Z660⟩,⟨Z1487,Z5679,Z1487,Z1487⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6926,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z4951 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6106,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2639,Z7175,Z2639,Z2639⟩⟩,⟨⟨Z281,(R Z4080 u79 79),Z281,Z281⟩,⟨Z1155,(R Z5156 u106 106),Z1155,Z1155⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6498,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u64 Z2876 64),Z7386,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z493,Z4550,Z493,Z493⟩,⟨Z1331,Z5453,Z1331,Z1331⟩,⟨(R Z2082 u120 120),Z6809,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3352,Z7683,Z3352,Z3352⟩⟩,⟨⟨Z706,(R Z4787 u78 78),Z706,Z706⟩,⟨Z1510,(R Z5739 u120 120),Z1510,Z1510⟩,⟨(R u109 Z2377 109),Z6978,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z5000 u79 79),Z1023,Z1023⟩,⟨Z1761,Z6206,Z1761,Z1761⟩,⟨(R u53 Z2729 53),Z7195,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,⟨Z1181,Z5215,Z1181,Z1181⟩,⟨Z1963,Z6622,Z1963,Z1963⟩,⟨(R u57 Z2954 57),Z7438,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4656,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1368,Z5525,Z1368,Z1368⟩,⟨Z2189,Z6859,Z2189,Z2189⟩,⟨Z3417,Z7770,Z3417,Z3417⟩⟩,⟨⟨(R u32 Z761 32),(R Z4838 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5798 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2465,Z7044,Z2465,Z2465⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3974 u78 78) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,(R Z5040 u79 79),Z1093,Z1093⟩,⟨Z1814,Z6322,Z1814,Z1814⟩,⟨(R u53 Z2754 53),Z7261,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4266,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5297,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2002 u47 47),Z6737,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7463,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4702,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1430 124),Z5570,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2243,Z6905,Z2243,Z2243⟩,Z3464⟩,⟨⟨Z864,(R (R Z4872 u78 78) u120 120),Z864,Z864⟩,⟨Z1568,(R Z5853 u120 120),Z1568,Z1568⟩,⟨(R u111 Z2489 111),Z7073,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z4920 u79 79),Z954,Z954⟩,⟨(R u32 Z1612 32),Z6006,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2598,Z7135,Z2598,Z2598⟩⟩,⟨⟨Z242,(R Z4026 u78 78),Z242,Z242⟩,⟨Z1126,Z5100,Z1126,Z1126⟩,⟨(R u68 Z1859 68),Z6450,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z7341,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z4480,Z440,Z440⟩,⟨Z1302,Z5402,Z1302,Z1302⟩,⟨Z2046,Z6774,Z2046,Z2046⟩,⟨(R u64 Z3278 64),Z7637,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z664,(R Z4752 u78 78),Z664,Z664⟩,⟨(R Z1498 u125 125),(R Z5694 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2348,Z6936,Z2348,Z2348⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4964 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),Z6130,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u123 123),Z7179,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z302,(R Z4096 u79 79),Z302,Z302⟩,⟨Z1161,Z5172,Z1161,Z1161⟩,⟨Z1939,Z6542,Z1939,Z1939⟩,⟨Z2882,Z7401,Z2882,Z2882⟩⟩,⟨⟨Z514,(R Z4564 u106 106),Z514,Z514⟩,⟨(R Z1339 u122 122),(R (R Z5469 u106 106) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6821,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨Z711,(R (R Z4795 u78 78) u120 120),Z711,Z711⟩,⟨(R u32 Z1514 32),(R Z5754 u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7001,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R (R Z5008 u79 79) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7223,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4186,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1187 32),Z5223,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1969,Z6666,Z1969,Z1969⟩,⟨(R u57 Z3011 57),Z7445,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4668,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,Z5535,Z1375,Z1375⟩,⟨(R Z2212 u47 47),Z6874,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3424,Z7783,Z3424,Z3424⟩⟩,⟨⟨Z780,(R (R Z4845 u78 78) u120 120),Z780,Z780⟩,⟨(R u32 Z1556 32),(R Z5812 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2469,Z7056,Z2469,Z2469⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3984 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1104,(R (R Z5047 u79 79) u120 120),Z1104,Z1104⟩,⟨Z1818,Z6342,Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z7296,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4310,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R Z5323 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2010,Z6741,Z2010,Z2010⟩,⟨Z3183,Z7470,Z3183,Z3183⟩⟩,⟨⟨Z602,(R Z4717 u120 120),Z602,Z602⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨(R Z2267 u60 60),Z6909,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3470⟩,⟨⟨Z887,(R Z4884 u78 78),Z887,Z887⟩,⟨Z1572,(R Z5859 u120 120),Z1572,Z1572⟩,⟨Z2498,Z7077,Z2498,Z2498⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R (R Z4933 u79 79) u120 120),Z967,Z967⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6038,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2608 u122 122),Z7148,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z251,(R (R Z4036 u78 78) u120 120),Z251,Z251⟩,⟨Z1134,Z5113,Z1134,Z1134⟩,⟨(R u68 Z1864 68),Z6466,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z7357,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z462,(R Z4500 u120 120),Z462,Z462⟩,⟨Z1311,(R Z5414 u120 120),Z1311,Z1311⟩,⟨Z2058,Z6783,Z2058,Z2058⟩,⟨Z3317,Z7650,Z3317,Z3317⟩⟩,⟨⟨Z668,(R (R Z4764 u78 78) u120 120),Z668,Z668⟩,⟨(R u32 Z1502 32),(R Z5704 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2362,Z6940,Z2362,Z2362⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4972 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1698 65),Z6150,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z7183,Z2667,Z2667⟩⟩,⟨⟨Z310,(R (R Z4108 u79 79) u120 120),Z310,Z310⟩,⟨Z1169,Z5177,Z1169,Z1169⟩,⟨Z1948,Z6562,Z1948,Z1948⟩,⟨(R u57 Z2929 57),Z7424,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4594,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1346,Z5492,Z1346,Z1346⟩,⟨Z2147,Z6830,Z2147,Z2147⟩,⟨Z3380,Z7739,Z3380,Z3380⟩⟩,⟨⟨Z719,(R Z4806 u78 78),Z719,Z719⟩,⟨Z1520,(R (R Z5770 u106 106) u120 120),Z1520,Z1520⟩,⟨(R u111 Z2433 111),Z7005,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R Z5019 u79 79) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1782,Z6278,Z1782,Z1782⟩,⟨(R u117 Z2742 117),Z7236,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4228,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1197 32),Z5234,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1973,Z6716,Z1973,Z1973⟩,⟨(R u57 Z3015 57),Z7451,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4672,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1391 u123 123),(R (R Z5547 u106 106) u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u111 Z2220 111),Z6886,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3445,Z7803,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4855 u78 78) u120 120),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1560 32),Z5841,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u64 Z2473 64),Z7062,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z3992 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,(R Z5056 u79 79),Z1110,Z1110⟩,⟨(R u4 Z1828 4),Z6370,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),Z7300,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4344,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2016,Z6748,Z2016,Z2016⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7479,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4730,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,(R Z5659 u120 120),Z1471,Z1471⟩,⟨(R u124 Z2278 124),Z6917,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3493⟩,⟨⟨Z908,(R (R Z4890 u78 78) u120 120),Z908,Z908⟩,⟨Z1594,Z5868,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7108,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4942 u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1620 32),Z6066,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2613,Z7161,Z2613,Z2613⟩⟩,⟨⟨(R Z275 u78 78),(R Z4048 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1150,Z5137,Z1150,Z1150⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6474,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2845 117),Z7366,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4520,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1320,Z5425,Z1320,Z1320⟩,⟨Z2078,Z6787,Z2078,Z2078⟩,⟨Z3337,Z7656,Z3337,Z3337⟩⟩,⟨⟨Z672,(R Z4777 u78 78),Z672,Z672⟩,⟨Z1506,(R Z5721 u120 120),Z1506,Z1506⟩,⟨Z2366,Z6953,Z2366,Z2366⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4978 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1729,Z6174,Z1729,Z1729⟩,⟨(R u124 Z2707 124),Z7191,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4120 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1177,(R Z5188 u120 120),Z1177,Z1177⟩,⟨Z1957,Z6602,Z1957,Z1957⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z7430,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨Z1363,(R Z5504 u120 120),Z1363,Z1363⟩,⟨Z2154,Z6844,Z2154,Z2154⟩,⟨Z3386,Z7755,Z3386,Z3386⟩⟩,⟨⟨(R Z729 u47 47),(R Z4819 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1544,(R Z5782 u106 106),Z1544,Z1544⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7023,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z5028 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1797,Z6306,Z1797,Z1797⟩,⟨(R u117 Z2748 117),Z7253,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4240 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),(R (R Z5273 u106 106) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7456,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1395 32),Z5558,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2228 111),Z6895,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3458,Z7838,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,Z5846,Z1564,Z1564⟩,⟨(R u111 Z2482 111),Z7068,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4006 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1117,Z5072,Z1117,Z1117⟩,⟨(R u4 Z1836 4),Z6394,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2787 117),Z7305,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4374,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5362,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2022,Z6760,Z2022,Z2022⟩,⟨(R Z3237 u47 47),Z7522,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z656,(R (R Z4735 u78 78) u79 79),Z656,Z656⟩,⟨Z1476,(R (R Z5668 u106 106) u120 120),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6922,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3501⟩,⟨⟨Z916,(R Z4897 u78 78),Z916,Z916⟩,⟨(R (R Z1602 u79 79) u96 96),Z5970,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R Z4911 u79 79) u106 106),Z940,Z940⟩,⟨(R u32 Z1608 32),Z5994,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z7131,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z219 65),(R Z4016 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,(R Z5092 u106 106),Z1123,Z1123⟩,⟨(R u68 Z1853 68),Z6418,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),Z7334,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4406 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5386 u120 120),Z1288,Z1288⟩,⟨Z2033,Z6770,Z2033,Z2033⟩,⟨(R u64 Z3272 64),Z7579,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z661,(R (R (R Z4747 u78 78) u79 79) u120 120),Z661,Z661⟩,⟨(R Z1495 u125 125),(R Z5689 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6928,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4952 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6110,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2645,Z7176,Z2645,Z2645⟩⟩,⟨⟨Z289,(R (R Z4082 u79 79) u106 106),Z289,Z289⟩,⟨Z1157,Z5158,Z1157,Z1157⟩,⟨Z1924,Z6502,Z1924,Z1924⟩,⟨(R u64 Z2877 64),Z7388,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z500,Z4552,Z500,Z500⟩,⟨(R Z1336 u122 122),(R Z5460 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2083,Z6818,Z2083,Z2083⟩,⟨Z3353,Z7688,Z3353,Z3353⟩⟩,⟨⟨Z707,(R Z4792 u78 78),Z707,Z707⟩,⟨(R u32 Z1511 32),(R Z5748 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u109 Z2382 109),Z6983,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z5001 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1762 u106 106),Z6210,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2732 53),Z7196,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4174 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R Z5218 u120 120),Z1182,Z1182⟩,⟨Z1964,Z6630,Z1964,Z1964⟩,⟨(R u57 Z2955 57),Z7439,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4658 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1370,(R Z5528 u120 120),Z1370,Z1370⟩,⟨Z2191,Z6865,Z2191,Z2191⟩,⟨Z3418,Z7772,Z3418,Z3418⟩⟩,⟨⟨Z762,(R (R Z4839 u78 78) u106 106),Z762,Z762⟩,⟨Z1553,Z5800,Z1553,Z1553⟩,⟨(R u64 Z2466 64),Z7048,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3976 u78 78) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R Z5041 u79 79),Z1098,Z1098⟩,⟨Z1815,Z6326,Z1815,Z1815⟩,⟨(R u53 Z2756 53),Z7279,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4286,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5308 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2003 u47 47),Z6738,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7464,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z599,(R Z4713 u120 120),Z599,Z599⟩,⟨(R u124 Z1435 124),Z5571,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2244,Z6906,Z2244,Z2244⟩,Z3465⟩,⟨⟨Z877,(R Z4874 u78 78),Z877,Z877⟩,⟨Z1569,Z5855,Z1569,Z1569⟩,⟨Z2491,Z7074,Z2491,Z2491⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z4922 u79 79),Z961,Z961⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6014,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2599,Z7141,Z2599,Z2599⟩⟩,⟨⟨Z248,(R Z4028 u78 78),Z248,Z248⟩,⟨Z1127,Z5101,Z1127,Z1127⟩,⟨(R u68 Z1860 68),Z6454,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z7349,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z452,Z4486,Z452,Z452⟩,⟨Z1305,(R Z5408 u120 120),Z1305,Z1305⟩,⟨Z2052,Z6775,Z2052,Z2052⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7643,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨Z665,(R Z4754 u78 78),Z665,Z665⟩,⟨(R Z1499 u125 125),Z5697,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2359,Z6937,Z2359,Z2359⟩,Z3542⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4965 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),Z6134,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u123 123),Z7180,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z303,(R Z4098 u79 79),Z303,Z303⟩,⟨Z1163,Z5173,Z1163,Z1163⟩,⟨Z1942,Z6546,Z1942,Z1942⟩,⟨(R u57 Z2922 57),Z7402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z515,(R (R Z4574 u106 106) u120 120),Z515,Z515⟩,⟨(R Z1340 u122 122),(R Z5477 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6823,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3373,Z7733,Z3373,Z3373⟩⟩,⟨⟨Z713,(R Z4797 u78 78),Z713,Z713⟩,⟨(R u32 Z1515 32),(R (R Z5757 u106 106) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z7002,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5014 u79 79) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1770,Z6258,Z1770,Z1770⟩,⟨(R u117 Z2738 117),Z7229,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4188,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1190 32),Z5228,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1970,Z6694,Z1970,Z1970⟩,⟨(R u57 Z3012 57),Z7447,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4669,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1379,Z5536,Z1379,Z1379⟩,⟨(R Z2215 u47 47),Z6879,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3425,Z7785,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4847 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1557 32),(R Z5813 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u64 Z2470 64),Z7057,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3677⟩⟩,⟨⟨⟨Z175,(R Z3986 u78 78),Z175,Z175⟩,⟨Z1105,(R Z5050 u79 79),Z1105,Z1105⟩,⟨(R u4 Z1822 4),Z6350,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),Z7297,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,(R Z4330 u106 106),Z384,Z384⟩,⟨(R u57 Z1248 57),Z5333,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2011 111),Z6742,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z3204,Z7474,Z3204,Z3204⟩⟩,⟨⟨(R Z621 u45 45),(R Z4718 u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1450,(R Z5582 u120 120),Z1450,Z1450⟩,⟨(R Z2268 u60 60),Z6910,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3471⟩,⟨⟨Z888,(R (R Z4885 u78 78) u120 120),Z888,Z888⟩,⟨Z1573,Z5862,Z1573,Z1573⟩,⟨(R Z2506 u128 128),Z7078,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,(R Z4935 u79 79),Z968,Z968⟩,⟨(R u32 Z1617 32),Z6042,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2609,Z7154,Z2609,Z2609⟩⟩,⟨⟨Z254,(R Z4042 u78 78),Z254,Z254⟩,⟨Z1135,Z5114,Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z6469,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z7358,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z464,Z4506,Z464,Z464⟩,⟨Z1315,Z5417,Z1315,Z1315⟩,⟨Z2060,Z6784,Z2060,Z2060⟩,⟨Z3319,Z7652,Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z4766 u78 78),Z669,Z669⟩,⟨(R u32 Z1503 32),Z5707,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2363,Z6941,Z2363,Z2363⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4973 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1700 65),Z6154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),Z7184,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z317,(R Z4114 u79 79),Z317,Z317⟩,⟨Z1172,(R Z5179 u120 120),Z1172,Z1172⟩,⟨Z1949,Z6570,Z1949,Z1949⟩,⟨(R u121 Z2942 121),Z7425,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z543,(R Z4608 u120 120),Z543,Z543⟩,⟨Z1347,Z5493,Z1347,Z1347⟩,⟨Z2149,Z6835,Z2149,Z2149⟩,⟨Z3382,Z7743,Z3382,Z3382⟩⟩,⟨⟨Z722,(R (R Z4809 u78 78) u120 120),Z722,Z722⟩,⟨Z1531,(R Z5772 u106 106),Z1531,Z1531⟩,⟨(R u111 Z2435 111),Z7010,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z5020 u79 79) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1788,Z6294,Z1788,Z1788⟩,⟨(R u117 Z2744 117),Z7239,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4230,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1205,(R Z5254 u120 120),Z1205,Z1205⟩,⟨Z1974,Z6722,Z1974,Z1974⟩,⟨(R u124 Z3098 124),Z7453,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4678 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1392 u123 123),(R Z5549 u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u111 Z2222 111),Z6888,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3446,Z7804,Z3446,Z3446⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4857 u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1561 32),Z5842,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u64 Z2474 64),Z7063,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z3994 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R Z5063 u106 106),Z1113,Z1113⟩,⟨(R u4 Z1831 4),Z6374,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),Z7301,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4354 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5352,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2018 111),Z6749,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7484,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4731,Z653,Z653⟩,⟨Z1472,Z5661,Z1472,Z1472⟩,⟨(R u124 Z2285 124),Z6919,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3495⟩,⟨⟨Z911,(R Z4893 u78 78),Z911,Z911⟩,⟨Z1597,(R Z5871 u120 120),Z1597,Z1597⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7109,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4945 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6070,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2623,Z7163,Z2623,Z2623⟩⟩,⟨⟨(R Z276 u78 78),(R Z4054 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1151,Z5141,Z1151,Z1151⟩,⟨(R u117 Z1907 117),Z6478,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),Z7373,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4528,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,(R Z5427 u120 120),Z1325,Z1325⟩,⟨(R Z2079 u120 120),Z6788,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3339,Z7661,Z3339,Z3339⟩⟩,⟨⟨Z675,(R (R Z4780 u78 78) u120 120),Z675,Z675⟩,⟨Z1507,(R Z5734 u120 120),Z1507,Z1507⟩,⟨Z2367,Z6967,Z2367,Z2367⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4991 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1734,Z6194,Z1734,Z1734⟩,⟨(R Z2715 u120 120),Z7192,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z330,Z4122,Z330,Z330⟩,⟨Z1178,(R Z5189 u120 120),Z1178,Z1178⟩,⟨Z1959,Z6606,Z1959,Z1959⟩,⟨(R u57 Z2951 57),Z7432,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4650,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R Z5505 u120 120),Z1364,Z1364⟩,⟨Z2157,Z6848,Z2157,Z2157⟩,⟨Z3390,Z7757,Z3390,Z3390⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4822 u78 78) u120 120),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5784 u106 106) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2444 111),Z7027,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z5036 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1803,Z6310,Z1803,Z1803⟩,⟨(R u117 Z2751 117),Z7257,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4246,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5281 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1984,Z6733,Z1984,Z1984⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7457,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4692,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u60 60),Z5566,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u111 Z2233 111),Z6897,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3460⟩,⟨⟨(R u65 Z843 65),(R (R Z4866 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1565,(R Z5848 u120 120),Z1565,Z1565⟩,⟨(R u111 Z2484 111),Z7070,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4008 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,Z5074,Z1118,Z1118⟩,⟨(R u4 Z1837 4),Z6402,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2788 117),Z7316,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4382 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2023 111),Z6764,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u111 Z3257 111),Z7533,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z657,(R (R Z4736 u78 78) u79 79),Z657,Z657⟩,⟨Z1478,(R Z5671 u106 106),Z1478,Z1478⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6923,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3503⟩,⟨⟨Z917,(R (R Z4899 u78 78) u120 120),Z917,Z917⟩,⟨(R (R Z1603 u79 79) u96 96),Z5974,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7116,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27471 ok27471)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s22141 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1116988374025961518) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 1022413882503069718) (lf 3825606697) (lf 3825606697)) (lf 8707854109071898132676) (lf 17248690353)) (node (node (lf 9597722763) (lf 1135032459349426276) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1022435875017654328) (lf 131403384938639) (lf 131403384938639)) (lf 52232775721031) (lf 13872496543863466164280)) (node (node (lf 1728659) (lf 9297996781644673400884) (lf 1728659) (lf 1728659)) (node (lf 1116994424494424216) (lf 6493974567954688507918) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 69825364353055) (lf 3162383)) (node (node (lf 2080563215) (lf 138553095848026) (lf 2080563215) (lf 2080563215)) (node (lf 56630687948871) (lf 7305739405685070168100) (lf 56630687948871) (lf 56630687948871)) (lf 136904835899593) (lf 3391835))) (node (node (node (lf 1204363) (lf 1135006071070359604) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1022420480244023328) (lf 11745468587) (lf 11745468587)) (lf 131405666967751) (lf 2007219)) (node (node (lf 11611021453) (lf 9371783745845017919518) (lf 11611021453) (lf 11611021453)) (node (lf 11879686289) (lf 1022435875822960708) (lf 11879686289) (lf 11879686289)) (lf 8191327264458147414166) (lf 9187586568371679461560)) (node (node (lf 963857191810515078) (lf 1026922976333217846) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100906021045) (lf 1153043559927758862) (lf 139100906021045) (lf 139100906021045)) (lf 827491) (lf 3178785)) (node (node (lf 2214846481) (lf 1022405085738827788) (lf 2214846481) (lf 2214846481)) (node (lf 5436416071) (lf 1153030368069730352) (lf 5436416071) (lf 5436416071)) (lf 1859787) (lf 3482023))) (node (node (node (lf 122887) (lf 1116994971095728186) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1022431475628900388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1513254010252525640) (lf 8389566565)) (node (node (lf 7600842263877932630150) (lf 11543167020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 140754334384208) (lf 33538661720085) (lf 33538661720085)) (lf 16711885001) (lf 141304224522429)) (node (node (lf 14563942553) (lf 8043708259921224646714) (lf 14563942553) (lf 14563942553)) (node (lf 1040415) (lf 8191075027137100775446) (lf 1040415) (lf 1040415)) (lf 9003056068993060733092) (lf 3424565)) (node (node (lf 88255274414894044227608580) (lf 1022405085873045518) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 8191345261806441168952) (lf 14564335817) (lf 14564335817)) (lf 16980484301) (lf 3473789))) (node (node (node (lf 1253511) (lf 14630821978) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1022418282294476848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728659) (lf 8121147447)) (node (node (lf 11879456911) (lf 11677384750) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 6789194529629104635916) (lf 1515577) (lf 1515577)) (lf 1810651) (lf 17249050873)) (node (node (lf 1810593) (lf 139651667968076) (lf 1810593) (lf 1810593)) (node (lf 13356277955) (lf 6936804522011184791584) (lf 13356277955) (lf 13356277955)) (lf 66527500755017) (lf 3408207)) (node (node (lf 127004935774371) (lf 124805575901204) (lf 127004935774371) (lf 127004935774371)) (lf 1679437) (lf 17114718383) (lf 837764097751072812)))) (node (node (node (node (lf 286731) (lf 98964972421172) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 1022425977131155478) (lf 11879653543) (lf 11879653543)) (lf 8707854107422429315212) (lf 1153052362329948336)) (node (node (lf 1171595) (lf 1135033558995271782) (lf 1171595) (lf 1171595)) (node (lf 1071953480082866318) (lf 140752723574840) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 103367511432038939215151174) (lf 136905775456441)) (node (node (lf 1243022086067363844) (lf 113261777895476) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 4094124085) (lf 8191075022739054264334) (lf 4094124085) (lf 4094124085)) (lf 140202699612367) (lf 3178773)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 8560081975002093977638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 909421) (lf 3318163))) (node (node (node (lf 1597587) (lf 113258757996598) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1022435873407041568) (lf 11745452195) (lf 11745452195)) (lf 122609439695047) (lf 2023603)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 140752723673156) (lf 3959857203) (lf 3959857203)) (lf 9076798001593970114710) (lf 1007707)) (node (node (lf 3825410071) (lf 14362001462) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 828750296124751892) (lf 16980091061) (lf 16980091061)) (lf 1859779) (lf 3326241)) (node (node (lf 2617548835) (lf 1022418279878557708) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1153042462697816112) (lf 5973286981) (lf 5973286981)) (lf 1663147) (lf 3252619))) (node (node (node (lf 1171591) (lf 13691297868) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 140754334023716) (lf 95119232770189) (lf 95119232770189)) (lf 1513254010252492816) (lf 16712114405)) (node (node (lf 1140973581) (lf 9371783753541599313964) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 140754334482524) (lf 101716973740197) (lf 101716973740197)) (lf 12765696389844770185290) (lf 9445872513899808129212)) (node (node (lf 1532063) (lf 125356808634426) (lf 1532063) (lf 1532063)) (node (lf 499761) (lf 6936804516513626652694) (lf 499761) (lf 499761)) (lf 108203214782563847118798918) (lf 3277113)) (node (node (lf 99517413531813) (lf 1022418280012775438) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107537483) (lf 8191291220809935880252) (lf 6107537483) (lf 6107537483)) (lf 7449927759) (lf 3408255))) (node (node (node (lf 1253509) (lf 15301927012) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 1022431476434206768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698569923) (lf 7986798679)) (node (node (lf 14026940557) (lf 7600977388355065577518) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136297) (lf 1153024868095590412) (lf 66524279136297) (lf 66524279136297)) (lf 2072797) (lf 3383707)) (node (node (lf 12684894349) (lf 119860592590926) (lf 12684894349) (lf 12684894349)) (node (lf 8338874188302428700867) (lf 1153022670414479392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13282128667113555558440) (lf 3244369)) (node (node (lf 8486285992611741450374) (lf 124807186710548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535388872717) (lf 17248936145) (lf 1135001673158066220)))) (node (node (node (node (lf 548899) (lf 918833288956182580) (lf 548899) (lf 548899)) (node (lf 12416524453) (lf 1130525562327777302) (lf 12416524453) (lf 12416524453)) (lf 44535523106831) (lf 958547)) (node (node (lf 1663115) (lf 1144052852743716988) (lf 1663115) (lf 1663115)) (node (lf 3288719405) (lf 1130512370738184252) (lf 3288719405) (lf 3288719405)) (lf 135804653084887) (lf 136905641238713)) (node (node (lf 84023517438318590189256710) (lf 136351522422836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860085) (lf 7674638246268285353998) (lf 68723570860085) (lf 68723570860085)) (lf 140202699579551) (lf 3293461)) (node (node (lf 122606352326807) (lf 139654620758136) (lf 122606352326807) (lf 122606352326807)) (node (lf 127008023109831) (lf 6936804530807277813808) (lf 127008023109831) (lf 127008023109831)) (lf 1958125) (lf 3359079))) (node (node (node (lf 106501) (lf 126452763508790) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 140752723378208) (lf 12550758539) (lf 12550758539)) (lf 131406606491791) (lf 1859795)) (node (node (lf 81605370651179753903570950) (lf 138549069316126) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 1022438074980466758) (lf 12148170899) (lf 12148170899)) (lf 12691900403601495359512) (lf 2056411)) (node (node (lf 5972893717) (lf 16643981366) (lf 5972893717) (lf 5972893717)) (node (lf 483375) (lf 990895278289027092) (lf 483375) (lf 483375)) (lf 107598678076773038304280644) (lf 3309861)) (node (node (lf 11476983971) (lf 1022431474018287628) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 7674692312553558081592) (lf 7047159881) (lf 7047159881)) (lf 8389501005) (lf 3449251))) (node (node (node (lf 204817) (lf 963883579015348302) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 1130506871703568422) (lf 130304007577765) (lf 130304007577765)) (lf 14027448465) (lf 16980549813)) (node (node (lf 2214731789) (lf 125355869110316) (lf 2214731789) (lf 2214731789)) (node (lf 1098981675520925874) (lf 140754334580840) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14832853195) (lf 141304358953183)) (node (node (lf 1532043) (lf 139650460008506) (lf 1532043) (lf 1532043)) (node (lf 401441) (lf 1153022669743390742) (lf 401441) (lf 401441)) (lf 131407277777063) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 1022431474152505358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 8191345264005464424508) (lf 14698520779) (lf 14698520779)) (lf 1958119) (lf 10604290078))) (node (node (node (lf 1384593) (lf 16912523388) (lf 1384593) (lf 1384593)) (node (lf 3288719375) (lf 1044959919931719728) (lf 3288719375) (lf 3288719375)) (lf 16443449541) (lf 16712130791)) (node (node (lf 1204243) (lf 119858445107246) (lf 1204243) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 6493929531958414721038) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 69825364451415) (lf 3260681)) (node (node (lf 120958896832652) (lf 8486529207877977800782) (lf 120958896832652) (lf 120958896832652)) (node (lf 13490495683) (lf 1153040262600785952) (lf 13490495683) (lf 13490495683)) (lf 136904835916005) (lf 3490135)) (node (node (lf 1384489) (lf 124809065988116) (lf 1384489) (lf 1384489)) (lf 121510062301387) (lf 15906709713) (lf 95666437537838)))) (node (node (node (node (lf 1597573) (lf 1026919680147488820) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 1022407286104293408) (lf 15637881001) (lf 15637881001)) (lf 100949364644899552838074382) (lf 2023669)) (node (node (lf 9887797121270128132100) (lf 98966650126366) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702701) (lf 140752723607612) (lf 11879702701) (lf 11879702701)) (lf 135804653068487) (lf 136904835801273)) (node (node (lf 711652314142883974) (lf 918836583665713206) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107757) (lf 7674674275065304383502) (lf 8389107757) (lf 8389107757)) (lf 1144036915530088606) (lf 3227927)) (node (node (lf 14966579343) (lf 124805308178464) (lf 14966579343) (lf 14966579343)) (node (lf 8486466157489772093574) (lf 8117414165925346115632) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958115) (lf 3359083))) (node (node (node (lf 1155205) (lf 12483354682) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 1022418281489170468) (lf 26941055082509) (lf 26941055082509)) (lf 8781650092566125297806) (lf 2007157)) (node (node (lf 113811198713999) (lf 6862999537914772619308) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 140754334302278) (lf 1482805) (lf 1482805)) (lf 16711885015) (lf 14020088513050675347548)) (node (node (lf 10805780631) (lf 1117018059967332406) (lf 10805780631) (lf 10805780631)) (node (lf 450591) (lf 6789122477532624715798) (lf 450591) (lf 450591)) (lf 128108474179749) (lf 3309863)) (node (node (lf 55528894308389) (lf 140752723214348) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 7969885253729721565240) (lf 15638012103) (lf 15638012103)) (lf 1941709) (lf 3375485))) (node (node (node (lf 598041) (lf 1035941173053407310) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 1022435873809694758) (lf 103915460010125) (lf 103915460010125)) (lf 6107619411) (lf 2023543)) (node (node (lf 5436088337) (lf 810743594062610478) (lf 5436088337) (lf 5436088337)) (node (lf 3825655847) (lf 7674566187574735667212) (lf 3825655847) (lf 3825655847)) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 12550660235) (lf 117661435084876) (lf 12550660235) (lf 12550660235)) (node (lf 3825606689) (lf 6936768493214165762080) (lf 3825606689) (lf 3825606689)) (lf 9076870068535266394278) (lf 3211591)) (node (node (lf 56628540203047) (lf 140752723230734) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 1153043563685855302) (lf 13893197963) (lf 13893197963)) (lf 17114718439) (lf 783720902088310828))) (node (node (node (lf 1646761) (lf 17046757502) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 1022420481854636088) (lf 97318524477583) (lf 97318524477583)) (lf 134154915823812) (lf 16577781975)) (node (node (lf 1237139) (lf 12080037940) (lf 1237139) (lf 1237139)) (node (lf 136351858458792) (lf 7674521152677973508110) (lf 136351858458792) (lf 136351858458792)) (lf 69825364451359) (lf 3195149)) (node (node (lf 52229017165847) (lf 138552827412566) (lf 52229017165847) (lf 52229017165847)) (node (lf 13758963909) (lf 6789149506826970382372) (lf 13758963909) (lf 13758963909)) (lf 136904835915977) (lf 3277145)) (node (node (lf 7046766631) (lf 17181925396) (lf 7046766631) (lf 7046766631)) (lf 114912724033677) (lf 15906513073) (lf 11678048302))))) (node (node (node (node (node (lf 90119) (lf 1135002772535476270) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 1022418280549646358) (lf 7046832169) (lf 7046832169)) (lf 8117504253868195217548) (lf 1153052362330144976)) (node (node (lf 1155211) (lf 1135032459483644004) (lf 1155211) (lf 1155211)) (node (lf 792729753094504590) (lf 1022439173552586808) (lf 792729753094504590) (lf 792729753094504590)) (lf 52232775720983) (lf 13872496543863466033208)) (node (node (lf 1243006692703223812) (lf 9371783757939645825076) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104750433446281258) (lf 6789122473134578204686) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 12913288357382309134366) (lf 3211535)) (node (node (lf 52228882882575) (lf 139652607492186) (lf 52228882882575) (lf 52228882882575)) (node (lf 98530627489893313900199942) (lf 8191201135623248773156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712016073) (lf 3473755))) (node (node (node (lf 1335435) (lf 1135006071204577332) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 1022424878290599968) (lf 11611234467) (lf 11611234467)) (lf 114912858267791) (lf 2056439)) (node (node (lf 13758505101) (lf 112160789856286) (lf 13758505101) (lf 13758505101)) (node (lf 797232803100295312) (lf 1022438074846249028) (lf 797232803100295312) (lf 797232803100295312)) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 1253401) (lf 1135009369000722486) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 720658405899026452) (lf 12685107373) (lf 12685107373)) (lf 843875) (lf 3211553)) (node (node (lf 1297054836638023696) (lf 1022407284762116108) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5973286983) (lf 1153035865627951152) (lf 5973286983) (lf 5973286983)) (lf 1859755) (lf 3359091))) (node (node (node (lf 188423) (lf 1135009369605242938) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1022435873675477028) (lf 97318390292645) (lf 97318390292645)) (lf 12396576851988690042896) (lf 8389566517)) (node (node (lf 7600842271574581174406) (lf 102266124582956) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93091568025198314593337380) (lf 1022439175700070488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16711884953) (lf 9445872513900345131228)) (node (node (lf 14564139161) (lf 113262180548666) (lf 14564139161) (lf 14564139161)) (node (lf 8523309111) (lf 8560009908611962896406) (lf 8523309111) (lf 8523309111)) (lf 9003074083391570215076) (lf 3473717)) (node (node (lf 99517413499043) (lf 1022407284896333838) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 1153043562746331192) (lf 15638077641) (lf 15638077641)) (lf 16980484269) (lf 3539325))) (node (node (node (lf 1384583) (lf 14630838362) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 1022420481317765168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698602707) (lf 8523800679)) (node (node (lf 14026940559) (lf 1144009971319881774) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 8191147079233580695564) (lf 3825655861) (lf 3825655861)) (lf 14832853197) (lf 141304291885304)) (node (node (lf 1548429) (lf 9150611993433217990732) (lf 1548429) (lf 1548429)) (node (lf 13624713411) (lf 7305739403486046912544) (lf 13624713411) (lf 13624713411)) (lf 66527500754985) (lf 3440975)) (node (node (lf 127005338443943) (lf 124805710135316) (lf 127005338443943) (lf 127005338443943)) (lf 42336231399437) (lf 16040714415) (lf 11543814188)))) (node (node (node (node (lf 548875) (lf 98965106638900) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 1022431474689376278) (lf 12416524455) (lf 12416524455)) (lf 8707854109071898083468) (lf 1153052362061512880)) (node (node (lf 11476787339) (lf 1144040758250029158) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082833550) (lf 140754334187576) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 103367511432038939215151126) (lf 136905775325369)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 8560009904213916385294) (lf 4094124077) (lf 4094124077)) (lf 140202699612319) (lf 3195157)) (node (node (lf 10805829775) (lf 139653278580836) (lf 10805829775) (lf 10805829775)) (node (lf 127008023060679) (lf 1153018272770555942) (lf 127008023060679) (lf 127008023060679)) (lf 893003) (lf 3514795))) (node (node (node (lf 1597603) (lf 1089590) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 1022438072430329888) (lf 12550791339) (lf 12550791339)) (lf 122609439694991) (lf 2056419)) (node (node (lf 25840603766799) (lf 119857371365406) (lf 25840603766799) (lf 25840603766799)) (node (lf 3557187603) (lf 140754334285892) (lf 3557187603) (lf 3557187603)) (lf 1777753) (lf 1007675)) (node (node (lf 5972893719) (lf 14630469686) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 972865486348091412) (lf 16980091053) (lf 16980091053)) (lf 1859747) (lf 3178789)) (node (node (lf 11208532131) (lf 1022420478901846028) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1153043562209460272) (lf 7047028805) (lf 7047028805)) (lf 9224444023323630321834) (lf 3375481))) (node (node (node (lf 1237127) (lf 13691314252) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 1022413883576811558) (lf 103915460059277) (lf 103915460059277)) (lf 1513254010118275088) (lf 2040053)) (node (node (lf 2214731791) (lf 112161729380396) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447589) (lf 1044959923018727518) (lf 103916265447589) (lf 103916265447589)) (lf 12765696388745191374922) (lf 9335178535360133824700)) (node (node (lf 1794207) (lf 126456320278586) (lf 1794207) (lf 1794207)) (node (lf 499745) (lf 7305739397988488773654) (lf 499745) (lf 499745)) (lf 108203214782563847118798886) (lf 3473723)) (node (node (lf 125906229502117) (lf 1022420479036063758) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107553867) (lf 1153035866433257532) (lf 6107553867) (lf 6107553867)) (lf 7449927727) (lf 1089543))) (node (node (node (lf 1384581) (lf 15436128358) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 1022435874480783408) (lf 1433647) (lf 1433647)) (lf 14564352197) (lf 7986798647)) (node (node (lf 11879587985) (lf 7896134300734210031662) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 675618010907705358) (lf 3825639465) (lf 3825639465)) (lf 16980353229) (lf 3178761)) (node (node (lf 14832377997) (lf 125358150811726) (lf 14832377997) (lf 14832377997)) (node (lf 1613893) (lf 8117414157129253093408) (lf 1613893) (lf 1613893)) (lf 13282196222757367775272) (lf 3260753)) (node (node (lf 1035920284480454790) (lf 124807723646996) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 51132727140365) (lf 17248936113) (lf 1144008872278605868)))) (node (node (node (node (lf 1138821) (lf 927840488345157684) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1044959918186889238) (lf 15637749925) (lf 15637749925)) (lf 52232238784527) (lf 974931)) (node (node (lf 1155085) (lf 94568603549726) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 1022431477239513148) (lf 3288703017) (lf 3288703017)) (lf 122610110881943) (lf 141303956185305)) (node (node (lf 84023517546404981246148614) (lf 138550545711156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 1153018271159943182) (lf 68723570860077) (lf 68723570860077)) (lf 140202699514015) (lf 3326229)) (node (node (lf 122606352326799) (lf 139654889193596) (lf 122606352326799) (lf 122606352326799)) (node (lf 7896134315035445444742) (lf 8191183127821809025072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941731) (lf 3457383))) (node (node (node (lf 172037) (lf 126452897726518) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 140754333990944) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8781650092566125297862) (lf 1859763)) (node (node (lf 81605370723237347941498886) (lf 139648580960286) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 1022439174492110918) (lf 12550824099) (lf 12550824099)) (lf 12691900403601495359512) (lf 2056379)) (node (node (lf 3825475609) (lf 16912449590) (lf 3825475609) (lf 3825475609)) (node (lf 483359) (lf 140750105313300) (lf 483359) (lf 483359)) (lf 107598678076773038304280612) (lf 3162407)) (node (node (lf 12013887651) (lf 1022435872064864268) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 8191201146618365050936) (lf 13490512069) (lf 13490512069)) (lf 8389500973) (lf 3506553))) (node (node (node (lf 335889) (lf 981897977524863054) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 1022424878693253158) (lf 103915728511117) (lf 103915728511117)) (lf 14027432081) (lf 2007269)) (node (node (lf 3288473613) (lf 138550008840236) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319140) (lf 5903597691702104670220) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14967070931) (lf 9445881521099734106334)) (node (node (lf 1794187) (lf 9298185936127558189114) (lf 1794187) (lf 1794187)) (node (lf 4094107697) (lf 1153024868766679062) (lf 4094107697) (lf 4094107697)) (lf 128108608413863) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 1022438071222370318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 1153042463503122492) (lf 13758980235) (lf 13758980235)) (lf 2089199) (lf 10603446279))) (node (node (node (lf 1646737) (lf 16912539772) (lf 1646737) (lf 1646737)) (node (lf 3154436111) (lf 140749300326448) (lf 3154436111) (lf 3154436111)) (lf 1098999269854691524) (lf 16712130775)) (node (node (lf 1543675923) (lf 126455514972206) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280873) (lf 6789077437138304417806) (lf 136901614280873) (lf 136901614280873)) (lf 52232909938719) (lf 3293449)) (node (node (lf 1302559) (lf 9298194954321929224270) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 8191345248612301635616) (lf 13758931139) (lf 13758931139)) (lf 16712016103) (lf 3178841)) (node (node (lf 2751782949) (lf 124809468690452) (lf 2751782949) (lf 2751782949)) (lf 114912724082829) (lf 15906709681) (lf 95666571755566)))) (node (node (node (node (lf 1138823) (lf 1035926879268028468) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1022408385615937568) (lf 1400875) (lf 1400875)) (lf 114912858300615) (lf 2056437)) (node (node (lf 9887797121270329483268) (lf 9371756724247253647390) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702697) (lf 140754334220348) (lf 11879702697) (lf 11879702697)) (lf 122609976533143) (lf 9445854497302812360920)) (node (node (lf 7895918115861830975622) (lf 927843783054671926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810925) (lf 8191183109130111352846) (lf 68723570810925) (lf 68723570810925)) (lf 1144036915530023070) (lf 3277079)) (node (node (lf 122606218043535) (lf 1022395190134030348) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489704943750) (lf 8191201142220318539824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056431) (lf 3391851))) (node (node (node (lf 1351813) (lf 1026922978548154426) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 1022420480512458788) (lf 33538393350157) (lf 33538393350157)) (lf 8781650092566125265038) (lf 8389599349)) (node (node (lf 113811198828687) (lf 7527082324569524437036) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538930286629) (lf 1022435876628267088) (lf 33538930286629) (lf 33538930286629)) (lf 14564384921) (lf 14020088513050675347516)) (node (node (lf 12416393367) (lf 1117019159478976566) (lf 12416393367) (lf 12416393367)) (node (lf 1040439) (lf 6936696430122569564182) (lf 1040439) (lf 1040439)) (lf 9003074085041039229124) (lf 3440941)) (node (node (lf 55528894341157) (lf 140754333827084) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 8191246182614638837816) (lf 14027399365) (lf 14027399365)) (lf 1941677) (lf 3391869))) (node (node (node (lf 598057) (lf 1135020364855738446) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 1044959919260631078) (lf 130303739076749) (lf 130303739076749)) (lf 1761491) (lf 8523817079)) (node (node (lf 5436219409) (lf 98967723868206) (lf 5436219409) (lf 5436219409)) (node (lf 3825655831) (lf 1153009474932572172) (lf 3825655831) (lf 3825655831)) (lf 68725718605901) (lf 1148555360443678942)) (node (node (lf 981886983952547978) (lf 125358016593996) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1441184869865881632) (lf 7674638256163890004000) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 9076870067985174806694) (lf 3227975)) (node (node (lf 88858040197222780681601030) (lf 140754333843470) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 1153043564893814872) (lf 14698504387) (lf 14698504387)) (lf 16040911055) (lf 810742499852582956))) (node (node (node (lf 7379454317793767374980) (lf 1035953267547095140) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 1022424879901212728) (lf 131403519221927) (lf 131403519221927)) (lf 134155184259268) (lf 2039929)) (node (node (lf 12013723795) (lf 1116991671687888948) (lf 12013723795) (lf 12013723795)) (node (lf 136351858458776) (lf 8191029986742780477454) (lf 136351858458776) (lf 136351858458776)) (lf 69825364418639) (lf 3244301)) (node (node (lf 2214846479) (lf 139652339056726) (lf 2214846479) (lf 2214846479)) (node (lf 15369609413) (lf 6789194542823244169252) (lf 15369609413) (lf 15369609413)) (lf 136904835915945) (lf 3293529)) (node (node (lf 3288670245) (lf 1022405086409916438) (lf 3288670245) (lf 3288670245)) (lf 121510062301325) (lf 17248886993) (lf 1026916381478387758))))) (node (node (node (node (node (lf 155655) (lf 1144009971790233646) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 1022420479572934678) (lf 7046897705) (lf 7046897705)) (lf 8707800064226900869260) (lf 1153052362330144944)) (node (node (lf 11476770955) (lf 1144039658604183652) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866342) (lf 1044959920468590648) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 48934106488855) (lf 13872496542763149099064)) (node (node (lf 10182836929063844724740) (lf 112162266251316) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486450858) (lf 6936696425724523053070) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 122610245099727) (lf 3244303)) (node (node (lf 6375596055) (lf 9372081016405773746266) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1153024869706203172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016041) (lf 3342685))) (node (node (node (lf 1597579) (lf 1144013270325116980) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 1022425977802244128) (lf 12550774955) (lf 12550774955)) (lf 122609573945487) (lf 2023651)) (node (node (lf 13758734477) (lf 113260301500446) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 1022439174357893188) (lf 1466419) (lf 1466419)) (lf 9076770979996205891734) (lf 1024123)) (node (node (lf 1677910037) (lf 13690830902) (lf 1677910037) (lf 1677910037)) (node (lf 16980091067) (lf 828744798566531092) (lf 16980091067) (lf 16980091067)) (lf 1876195) (lf 3244321)) (node (node (lf 10805829785) (lf 1022408384273760268) (lf 10805829785) (lf 10805829785)) (node (lf 7047028807) (lf 1153040263674527792) (lf 7047028807) (lf 7047028807)) (lf 2056395) (lf 3424627))) (node (node (node (lf 319495) (lf 1135009369739460666) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 1044959919126413348) (lf 103915728511147) (lf 103915728511147)) (lf 12396576851988690042896) (lf 7852564533)) (node (node (lf 7600842271574514024582) (lf 8412553061706957799468) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93091568025198314593337364) (lf 1044959922616074328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1117012018962432152) (lf 9445872513900345131196)) (node (node (lf 1302675) (lf 117660227125306) (lf 1302675) (lf 1302675)) (node (lf 3691372575) (lf 1153009475603660822) (lf 3691372575) (lf 3691372575)) (lf 1892455) (lf 3522869)) (node (node (lf 125905692565667) (lf 1022408384407977998) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 1153029269363392572) (lf 15638143177) (lf 15638143177)) (lf 15906480301) (lf 3359103))) (node (node (node (lf 1646727) (lf 15301640197) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 1022424879364341808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134467) (lf 8523800663)) (node (node (lf 10805715085) (lf 102266258800686) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 1153018271025725452) (lf 66524279136309) (lf 66524279136309)) (lf 16980353229) (lf 3416479)) (node (node (lf 1810573) (lf 117661569302606) (lf 1810573) (lf 1810573)) (node (lf 13624729795) (lf 7674674284960909033504) (lf 13624729795) (lf 13624729795)) (lf 66527500738633) (lf 3457359)) (node (node (lf 127005338427555) (lf 124806381305876) (lf 127005338427555) (lf 127005338427555)) (lf 51132458688525) (lf 17248936169) (lf 1116987274514333740)))) (node (node (node (node (lf 286739) (lf 837768495663366196) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 1022435872735952918) (lf 15637749927) (lf 15637749927)) (lf 1695823) (lf 1153051262549885104)) (node (node (lf 13624270987) (lf 1135043454465704056) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 1022424880169648188) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 122610110882003) (lf 141303956283577)) (node (node (lf 47832447049751) (lf 119858847760436) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 1153009475066789902) (lf 8389107771) (lf 8389107771)) (lf 140202699579599) (lf 3227925)) (node (node (lf 14966595743) (lf 138553901154406) (lf 14966595743) (lf 14966595743)) (node (lf 118211393151171) (lf 8560118003799113007142) (lf 118211393151171) (lf 118211393151171)) (lf 909387) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 1105974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1022439171941974048) (lf 11745452171) (lf 11745452171)) (lf 131406606491847) (lf 2056403)) (node (node (lf 43433863667727) (lf 125354929586206) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840499) (lf 1022431477910601798) (lf 12550840499) (lf 12550840499)) (lf 66526426882121) (lf 2072827)) (node (node (lf 2214797333) (lf 15301640246) (lf 2214797333) (lf 2214797333)) (node (lf 1135011022429913260) (lf 140748226035732) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1876069) (lf 3195173)) (node (node (lf 11476967587) (lf 1022424876948422668) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 1153049059767681072) (lf 5973352521) (lf 5973352521)) (lf 8389501029) (lf 3408249))) (node (node (node (lf 1368199) (lf 1026932874152804428) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1022418281623388198) (lf 103915728511141) (lf 103915728511141)) (lf 14027448525) (lf 16712114357)) (node (node (lf 3288473615) (lf 117659287601196) (lf 3288473615) (lf 3288473615)) (node (lf 846777897163571364) (lf 140754334498910) (lf 846777897163571364) (lf 846777897163571364)) (lf 12765696389844703002698) (lf 2089087)) (node (node (lf 1532051) (lf 136351925076026) (lf 1532051) (lf 1532051)) (node (lf 466993) (lf 7969822184643240591382) (lf 466993) (lf 466993)) (lf 108203214782563297027211302) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 1022424877082640398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893214411) (lf 8191327249606954909756) (lf 13893214411) (lf 13893214411)) (lf 8523735119) (lf 125353386082309))) (node (node (node (lf 1646725) (lf 15436144742) (lf 1646725) (lf 1646725)) (node (lf 3288719399) (lf 1022438073504071728) (lf 3288719399) (lf 3288719399)) (lf 14832787653) (lf 7986667575)) (node (node (lf 14027071633) (lf 8486430111093989425198) (lf 14027071633) (lf 14027071633)) (node (lf 8120639541) (lf 720654007852498958) (lf 8120639541) (lf 8120639541)) (lf 1826911) (lf 3211529)) (node (node (lf 14832607393) (lf 138552290541646) (lf 14832607393) (lf 14832607393)) (node (lf 11953832472922519257092) (lf 8191201133424225517600) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 13282196222757233557544) (lf 3342673)) (node (node (lf 1035923583082487942) (lf 124807857881108) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 51132458639373) (lf 16040730801) (lf 1144008872412823596)))) (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 140752723296278) (lf 12416589993) (lf 12416589993)) (lf 52232104501263) (lf 974899)) (node (node (lf 9887652990688889487364) (lf 9371720695450234617886) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 1044959920737026108) (lf 3288702993) (lf 3288702993)) (lf 119311441649815) (lf 141303956185273)) (node (node (lf 84023517546408279848181766) (lf 139650057355316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074925) (lf 6936804512115580141582) (lf 4094074925) (lf 4094074925)) (lf 1144036915530088654) (lf 3162391)) (node (node (lf 10671546511) (lf 9371981942711529554020) (lf 10671546511) (lf 10671546511)) (node (lf 8486430125394151096454) (lf 8560118009296671146032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941707) (lf 3211625))) (node (node (node (lf 303109) (lf 136348368306230) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 1022408385884373028) (lf 1417261) (lf 1417261)) (lf 8191291231262545068174) (lf 1728691)) (node (node (lf 81605370723245044590043142) (lf 9371972897029367824414) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550824083) (lf 1044959921408114758) (lf 12550824083) (lf 12550824083)) (lf 1549304248486395928) (lf 2072701)) (node (node (lf 5972959257) (lf 17046683702) (lf 5972959257) (lf 5972959257)) (node (lf 1040443) (lf 140752387293204) (lf 1040443) (lf 1040443)) (lf 107598678076771388835266596) (lf 3211559)) (node (node (lf 8338730055520019054755) (lf 1022439170599796748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1153024871048380472) (lf 14027399367) (lf 14027399367)) (lf 1941733) (lf 3187075))) (node (node (node (lf 598033) (lf 13825515598) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 1022425978204897318) (lf 130304812916909) (lf 130304812916909)) (lf 941365585509941392) (lf 16443547829)) (node (node (lf 5435957261) (lf 139649520484396) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675319574692) (lf 7674485122781442850828) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 14967070923) (lf 1153061709118619886)) (node (node (lf 1794235) (lf 9371972912422530613306) (lf 1794235) (lf 1794235)) (node (lf 4094107681) (lf 1153043560464629782) (lf 4094107681) (lf 4094107681)) (lf 131407143297191) (lf 3260741)) (node (node (lf 8412526040113757855876) (lf 1022439170734014478) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893198019) (lf 1153043563014766652) (lf 13893198019) (lf 13893198019)) (lf 1958095) (lf 10604306462))) (node (node (node (lf 1384601) (lf 17046683653) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 140752723509296) (lf 97318524510375) (lf 97318524510375)) (lf 120960776290500) (lf 17114783975)) (node (node (lf 3422724115) (lf 138550143057966) (lf 3422724115) (lf 3422724115)) (node (lf 136901614280857) (lf 6936651389728249266190) (lf 136901614280857) (lf 136901614280857)) (lf 69825364451407) (lf 3326217)) (node (node (lf 18144022421519) (lf 119861129461846) (lf 18144022421519) (lf 18144022421519)) (node (lf 125907840311491) (lf 1153043561135718432) (lf 125907840311491) (lf 125907840311491)) (lf 15638257865) (lf 3211609)) (node (node (lf 3288670247) (lf 127558583386132) (lf 3288670247) (lf 3288670247)) (lf 121510062301381) (lf 17248919761) (lf 837765197128482862)))) (node (node (node (node (lf 1204359) (lf 1035926879402246196) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 1022413883174158368) (lf 3154485291) (lf 3154485291)) (lf 114912858300559) (lf 2007267)) (node (node (lf 11610988683) (lf 10603642910) (lf 11610988683) (lf 11610988683)) (node (lf 11879702673) (lf 1022425980218163268) (lf 11879702673) (lf 11879702673)) (lf 135804116066455) (lf 9445854497302812360888)) (node (node (lf 963853893275631750) (lf 963872580610506806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399665325) (lf 1153022669206519822) (lf 103916399665325) (lf 103916399665325)) (lf 1144036915261587614) (lf 3293463)) (node (node (lf 999887088878010510) (lf 124803965157388) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1646665) (lf 1153024870511509552) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3457387))) (node (node (node (lf 1613957) (lf 1026922978682372154) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 1022424878559035428) (lf 33538124849165) (lf 33538124849165)) (lf 8781650092016033906830) (lf 8121131109)) (node (node (lf 6420178585566483398790) (lf 98967589650476) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538930286613) (lf 1022439175163199568) (lf 33538930286613) (lf 33538930286613)) (lf 136903762043081) (lf 14020088513050138345532)) (node (node (lf 14563877015) (lf 1144052852273938486) (lf 14563877015) (lf 14563877015)) (node (lf 385055) (lf 7674566193072293806102) (lf 385055) (lf 385055)) (lf 9003074085041039229092) (lf 3457325)) (node (node (lf 88253503491431971867082756) (lf 124804099375118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 8191291218610912624696) (lf 14564270277) (lf 14564270277)) (lf 15906676941) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 14362386518) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 140752723427366) (lf 130304812884109) (lf 130304812884109)) (lf 1794259) (lf 8121147495)) (node (node (lf 9731956877) (lf 9371756733043346669614) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 8191093036038052151308) (lf 31339772698647) (lf 31339772698647)) (lf 191323345494092) (lf 17249067261)) (node (node (lf 1319053) (lf 126457528238156) (lf 1319053) (lf 1319053)) (node (lf 1597507) (lf 8191147090228696973344) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 124804636262420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14698504331) (lf 16040911023) (lf 810742494416699399))) (node (node (node (lf 1138699) (lf 1035953267681312868) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 1022425979412856888) (lf 131403519221903) (lf 131403519221903)) (lf 134155184308420) (lf 66527500640313)) (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424494424216) (lf 8559964868217642598414) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 52232641437727) (lf 3260685)) (node (node (lf 52229017165839) (lf 125358956118106) (lf 52229017165839) (lf 52229017165839)) (node (lf 8412634141899923931268) (lf 8191147092427720228900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712016101) (lf 3342681)) (node (node (lf 3825541157) (lf 1022407285433204758) (lf 3825541157) (lf 3825541157)) (lf 130306155323533) (lf 17248886961) (lf 1035923580733145134))))) (node (node (node (node (node (lf 155659) (lf 1144009971924451374) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 1022424877619511318) (lf 11342766245) (lf 11342766245)) (lf 8707854109071898132620) (lf 1071986469257216176)) (node (node (lf 13624254603) (lf 1144039658738401380) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 140749837197368) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 52232641372183) (lf 141303956299961)) (node (node (lf 1243022085866012676) (lf 8412634130898297126964) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548349) (lf 7674566188674247294990) (lf 1548349) (lf 1548349)) (lf 140202699612375) (lf 3260687)) (node (node (lf 6375596047) (lf 126459138850916) (lf 6375596047) (lf 6375596047)) (node (lf 98531217821732469624815622) (lf 6789194543922755797030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150634525732254580904) (lf 3162463))) (node (node (node (lf 1335443) (lf 102263507337270) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 1022431475360464928) (lf 11611234443) (lf 11611234443)) (lf 131405666967695) (lf 2023635)) (node (node (lf 7527046280383705464964) (lf 9298086841542593069086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1044959921273897028) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061472918) (lf 1040507)) (node (node (lf 2214797335) (lf 13825065014) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 972859988789870612) (lf 12685058221) (lf 12685058221)) (lf 1892579) (lf 3277089)) (node (node (lf 88521290481808) (lf 1022413881831981068) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416069) (lf 8191345257408394657840) (lf 5436416069) (lf 5436416069)) (lf 2056363) (lf 3539315))) (node (node (node (lf 581639) (lf 1144016568860000314) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 140752723410980) (lf 97318390292621) (lf 97318390292621)) (lf 1513254010252525584) (lf 16980582645)) (node (node (lf 1187857) (lf 9297996777246626889772) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 140754334449752) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 104576584825608357357961290) (lf 9445872513900345000124)) (node (node (lf 1302667) (lf 119859250413626) (lf 1302667) (lf 1302667)) (node (lf 499769) (lf 1153018271696814102) (lf 499769) (lf 499769)) (lf 57731273252903) (lf 3178809)) (node (node (lf 125906229436579) (lf 1022413881966198798) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302231115) (lf 1153030368875036732) (lf 5302231115) (lf 5302231115)) (lf 8523735143) (lf 3383707))) (node (node (node (lf 1187973) (lf 15301910628) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 1022425978875985968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14430134419) (lf 8523800631)) (node (node (lf 11879456909) (lf 9371783754641110941742) (lf 11879456909) (lf 11879456909)) (node (lf 8120639543) (lf 8191201122429109239820) (lf 8120639543) (lf 8120639543)) (lf 1810637) (lf 3547567)) (node (node (lf 1810621) (lf 9298122896727891165262) (lf 1810621) (lf 1810621)) (node (lf 14161600707) (lf 8191183119025716002848) (lf 14161600707) (lf 14161600707)) (lf 66527500738601) (lf 3211601)) (node (node (lf 783718705347707014) (lf 124806918242324) (lf 783718705347707014) (lf 783718705347707014)) (lf 51132727140421) (lf 16040927409) (lf 1135001673023848492)))) (node (node (node (node (lf 548883) (lf 837768495797583924) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 1022439171270885398) (lf 11879653541) (lf 11879653541)) (lf 52232238784583) (lf 974965)) (node (node (lf 1400971) (lf 1144050653720461432) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 1022425979681292348) (lf 1450033) (lf 1450033)) (lf 122610110881991) (lf 136905641238745)) (node (node (lf 84022336846697872777953286) (lf 126455917625396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33539064504365) (lf 7305658328797149446158) (lf 33539064504365) (lf 33539064504365)) (lf 122609976598687) (lf 3277077)) (node (node (lf 88521357582479) (lf 139653412798566) (lf 88521357582479) (lf 88521357582479)) (node (lf 127007486173379) (lf 1153024869840420902) (lf 127007486173379) (lf 127007486173379)) (lf 109412288176133264657432618) (lf 3457381))) (node (node (node (lf 1089541) (lf 125353251864630) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 1044959918857977888) (lf 12550758563) (lf 12550758563)) (lf 122609439662223) (lf 2056371)) (node (node (lf 81604190059559036492267526) (lf 136350046027806) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 1022435875957178438) (lf 12148170915) (lf 12148170915)) (lf 1549287205854838808) (lf 2089211)) (node (node (lf 3825410069) (lf 15435874358) (lf 3825410069) (lf 3825410069)) (node (lf 483383) (lf 140749299908628) (lf 483383) (lf 483383)) (lf 57731139018789) (lf 3260709)) (node (node (lf 12013838499) (lf 1022425976460066828) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 7305757431078695960632) (lf 7047094345) (lf 7047094345)) (lf 7315693613) (lf 3424633))) (node (node (node (lf 1630343) (lf 1035940071326973957) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1022420480646676518) (lf 97318390243469) (lf 97318390243469)) (lf 14027448521) (lf 2072821)) (node (node (lf 5435957263) (lf 119858310889516) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 140753059471464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14967087323) (lf 14093884496544902529118)) (node (node (lf 1794195) (lf 138550948364346) (lf 1794195) (lf 1794195)) (node (lf 466977) (lf 8191183113528157863958) (lf 466977) (lf 466977)) (lf 131407277777095) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 1022425976594284558) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980291) (lf 1153040264479834172) (lf 13758980291) (lf 13758980291)) (lf 8523735087) (lf 126452897726469))) (node (node (node (lf 1253521) (lf 16644087928) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1022439173015715888) (lf 26941189316623) (lf 26941189316623)) (lf 14832836805) (lf 17114800375)) (node (node (lf 14027202705) (lf 117659421818926) (lf 14027202705) (lf 14027202705)) (node (lf 66524279119913) (lf 5903633721598635327502) (lf 66524279119913) (lf 66524279119913)) (lf 52232909938767) (lf 3227913)) (node (node (lf 14832607373) (lf 139651802185806) (lf 14832607373) (lf 14832607373)) (node (lf 97926681079912863791333380) (lf 1153024869437767712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257893) (lf 3359063)) (node (node (lf 1035923583015338118) (lf 124808529051668) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 59929625468941) (lf 17248919785) (lf 810743599364210734)))) (node (node (node (node (lf 1335429) (lf 1026919680013271092) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 140754333909014) (lf 15637815465) (lf 15637815465)) (lf 61029271330831) (lf 111830139851395718072385586)) (node (node (lf 9887797105876965343236) (lf 9371729702649489375262) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 1130531062436134972) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 135804250415255) (lf 141303956054201)) (node (node (lf 118208171548823) (lf 9298185932829023305780) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 7305739393590442262542) (lf 8389107765) (lf 8389107765)) (lf 1004422578034032798) (lf 3211543)) (node (node (lf 14966579351) (lf 9372081021903331885156) (lf 14966579351) (lf 14966579351)) (node (lf 8486466154191170060422) (lf 1153022671488221232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941675) (lf 3309929))) (node (node (node (lf 565253) (lf 139646903238710) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 1022413883442593828) (lf 33538393350181) (lf 33538393350181)) (lf 8781587041621250719886) (lf 9224480056518695862450)) (node (node (lf 113810124972175) (lf 9371729710346070769708) (lf 113810124972175) (lf 113810124972175)) (node (lf 837768498751226002) (lf 140752723689542) (lf 837768498751226002) (lf 837768498751226002)) (lf 14564384969) (lf 68727329235005)) (node (node (lf 5973155865) (lf 1035953265466703926) (lf 5973155865) (lf 5973155865)) (node (lf 450607) (lf 6493974572352735019030) (lf 450607) (lf 450607)) (lf 130307766132933) (lf 3227943)) (node (node (lf 1351717) (lf 1044959917515800588) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 7674737348549831868472) (lf 14564270279) (lf 14564270279)) (lf 2072813) (lf 3219847))) (node (node (node (lf 335897) (lf 1026933973798649934) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 1022431475763118118) (lf 130304007577741) (lf 130304007577741)) (lf 1728595) (lf 2007221)) (node (node (lf 3288604689) (lf 9298185928430976794668) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675520925860) (lf 1152999579327774732) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 9224371956933029675210) (lf 1153061709118619870)) (node (node (lf 12550660243) (lf 9372080998813587701818) (lf 12550660243) (lf 12550660243)) (node (lf 4094042145) (lf 6789194540624220913696) (lf 4094042145) (lf 4094042145)) (lf 9076870068535266394310) (lf 3162439)) (node (node (lf 1368103) (lf 1044959917650018318) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1153049060572987452) (lf 14698537163) (lf 14698537163)) (lf 1958063) (lf 1144001175697211422))) (node (node (node (lf 1646745) (lf 17046741118) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 140754334122032) (lf 97318524510351) (lf 97318524510351)) (lf 134155184308434) (lf 17114783959)) (node (node (lf 5570207763) (lf 139649654702126) (lf 5570207763) (lf 5570207763)) (node (lf 101716906541208) (lf 7305586271203111387150) (lf 101716906541208) (lf 101716906541208)) (lf 52232909873183) (lf 3178765)) (node (node (lf 2214846487) (lf 125358687682646) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 1153049058693939232) (lf 15369543875) (lf 15369543875)) (lf 15638257833) (lf 3227993)) (node (node (lf 3825541159) (lf 17181728788) (lf 3825541159) (lf 3825541159)) (lf 130306155323589) (lf 17248919729) (lf 963865986829303854)))) (node (node (node (node (lf 1597575) (lf 1116991672560844852) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 1022418281220735008) (lf 3959791659) (lf 3959791659)) (lf 122609573945543) (lf 2007251)) (node (node (lf 112711552835723) (lf 102265185058846) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 1022431477776384068) (lf 11879686313) (lf 11879686313)) (lf 9076798002144061571270) (lf 9445854497302812229816)) (node (node (lf 963857191877664902) (lf 12482723894) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107381) (lf 1153024868229808142) (lf 12685107381) (lf 12685107381)) (lf 9371950412022486253726) (lf 3326231)) (node (node (lf 1318945) (lf 1022399588180606988) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1153029268558086192) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3285391))) (node (node (node (lf 1105927) (lf 1035930177937129530) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1022425978070679588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1712209) (lf 8121131061)) (node (node (lf 7600770206283894702214) (lf 9297969755648862617644) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 1044959922079203408) (lf 31339638464533) (lf 31339638464533)) (lf 136903762043033) (lf 114852565098911132447113276)) (node (node (lf 12416458905) (lf 112162668904506) (lf 12416458905) (lf 12416458905)) (node (lf 1040431) (lf 7969714098252183502870) (lf 1040431) (lf 1040431)) (lf 8707908163813707907236) (lf 3309873)) (node (node (lf 88255274414891845003001860) (lf 1022399588314824718) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 8191327247407931654200) (lf 15638012101) (lf 15638012101)) (lf 15906676909) (lf 3441021))) (node (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 140754334040102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728707) (lf 8121147479)) (node (node (lf 10805715087) (lf 837765192095285294) (lf 10805715087) (lf 10805715087)) (node (lf 3691307031) (lf 1153011673955860492) (lf 3691307031) (lf 3691307031)) (lf 14832853197) (lf 17249067257)) (node (node (lf 1548449) (lf 138552156323916) (lf 1548449) (lf 1548449)) (node (lf 4765294659) (lf 1153018272367902752) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 3342663)) (node (node (lf 88859811120682653817520134) (lf 124805307432980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8043708269824413548682) (lf 17114718415) (lf 94566925910060))) (node (node (node (lf 1006739467) (lf 1117018060839911524) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1022431476971077688) (lf 96218744414351) (lf 96218744414351)) (lf 1761367) (lf 13872496543863466164312)) (node (node (lf 1466515) (lf 8412553066105004310580) (lf 1466515) (lf 1466515)) (node (lf 136351858360472) (lf 1153003977508569102) (lf 136351858360472) (lf 136351858360472)) (lf 69825364418591) (lf 3293453)) (node (node (lf 6375612447) (lf 126458467762266) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1153018272636338212) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 3359067)) (node (node (lf 7046766629) (lf 1022408384944848918) (lf 7046766629) (lf 7046766629)) (lf 121509793800333) (lf 15638077617) (lf 1035923580867362862))))))
set_option maxRecDepth 524288 in
private def p22141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c43c687b10f7e1ae2378c6f100b930963ba8ad18f6e1c2a54bc4db12c12a4640786ec94a317fc34c8a5101da2a2c5488a7694a31a642ff8585151629dc528807b02822a461ac8a3294a3166c02485a7009a0a1c0258a8b14ee285c4ed8a5f05ba09bc3f9498981e604424adc95b12de13bc4bd495b89e213d44b249539306248e4b484fb12e9245e09e811891ff264c4c084f112f11be661286f891af0e5c21e48c58d5e1acc444c82312ae0cbc49e48838c8a1e963d887a50c2d215e3d48776908b1c8441fc7b50e0120ee3bb87a90e49208e19a833b12451d9e3b3880f8f6e1be23f4c1410fc303ac03d456d838220f42cd86050c0615b401d803d15a229242978aaa8adb03bc30d86230d3a085442b807b181e166c31586230ab2013c35786b30ada20fc19a888a8adb2b4452f85471571070641e862b0c46166c30d81c111fe15b42be86050c0614ec34e853d042a03bc01e807b181e1fa43598a9b06320c5c18687e10396203a3f4c59b0c56188c2ac804f0d662224422883b06160c243f481cb104520ee54b8a510a8e2a422b6c83d0b3615b441d82150b0a181241ec6230b36186c2c1860307821a6a41dc8ff0382169c2cd86b3118a182441d89531102220c03d80e904ca235a41dc6b3153629dc1868357107a20ec51980ed00f5231647f81c10d66245c54d8319061a231441e883b1099245e47f81c10d66254c440888300f60a8446bc8d706162a6a2b6c8ff0382188c30d869d0b0a160c54d8a8b06aa0d4c5198a770bfe15b2050c0a104c923fe0e086230d66186c42b8a9b11fe1a7c545814106aa28ca47fc57d05ea23fc4a98309122d23fe17a857d062e0c3447f48578c46186c34d81430d390706311861b03821a7c63e8857028228ca42bcc7d0c36188c0e0869d0b06161463489891466256c2b6c5a50b361824560856d01d601ec6048049157210dc4ed841110ad256e4ad896a98ff130c34f4c7d838231ee1a78a8a92fb1454566496b90ce21a403d495b8d621abc228845312d6262c4ad861112f907060e0869902ce31ea378c6f102061e7c3874c2d80ba30b43bc4c7b8c5a186c23b4c7398e61bba63cc3ad026a12d42258c758eee31ce3d48768909b0a8403d472d80ba1bc43cf8779096915b656085a5007a00e42028aab13760fa442641c198d2188c2cd861b0cf61814301869b042a03bc1e0814315a231cc11a8253049a26ec524803103fe31d42b687950f6e1cb40e08c7785720bda63ac3a507562ae4555804f007a01ea639c6af042a31bc35982a318e60cd441d4c738b4e166c607807b18e301241464c6f910a221c03d4c698c56166c359861b0afa31a4302853d049a0cb2636c0e300f531ae0a1807a98d318ac311864d0afa1a74165853c8c3f0a6423ec5d7051111d623a861f08f9319e35785e10da9319635786750bb21b525f4c6ad0c9e2fa2631c0eb034d1e763ce86d498c3050c10a80ef00f51e4e3d087928a9b148c2a64c5f8cc6171c3674c5d81c202fa62dc373005931661df807a98af0c9435984e90b6e2f7262acc2d00b9122e22c848a98a716e4301479d8c520c122c7c79d0b1d31462e986d2989f0f5c61f47bb8cee1b4a372c6e50f7530de35483c90b6230da626c22b0b55312e1e680bb08713126310863508ed311e2e280a504c91dfe3e3877e988b193c27486c69887174c36c4c4181f20482080c45f0201129e35986da8943129c31384a0987f17542d54c3987b20f540164bf38a4e176c1c886790ab52f8e1e68c388f33149c29581e88dd31ba43cc858e8f8b163c3dc87c70f31184e292862117c62ff4106853c8c2316c426d860f89ea1a9c30786b90f721ba43bf87c50c25183e27a83cb0b9a1a9c30786110d9e2fcc26343d38f7a1e021e7c3d3079e00b25f9cbf30f010406080802c987b14a4295802c9877055c0ac802c987317146094c378f921b943c087c50dd21ee426d86b90c22131a618cc310f890bee17d858e8a9b0e042a64c35814a099a367c6a70d9d30ce3bf8c318f8e1ee2617c04d03ce17745fe4c2d8f3e1bc22a8c361072909ee026855104f607a2615c03b040e06ac0e842d7806e04c408442cd859a188416b4c298d0e0bfa613c70b184b1edc3914c23855a0c12248c6290c6a127a246c48d092218da2aac5270aaa16aa610c1ab039d307e32b82d0983b1494294837c9837304c2d586b102b53066104820704c110a621483650725305660a8c1707320e5c20f83610801305e1d983b508013056214839a98271acc11285aa982300e412d83fd014d303e026820b00f5303626a85aa98170f442d54c09809e0ee403d4c078a4e1abc33a8636980b0bfc17b864d05a9300e0b482d498031edc3964bfd840e2ff25ffc13f034d2ff602681ab03d52fee026820903d91d5e3da875697f305941334bf7878601ea5fac5e308792fce37287c88f37148432285af0f352fc615682d497cf1ab41958be68e9f149429d46138d4e17341e586cf0c26131a373c6e70e9d2fbe1de869a86eb0dd401645058d62118c28283d709ad2fb6292837b0a852fae32185b306361aea5f4c4e90d852f9e27486ca8f3706ec29a45898d4e1dfc3c086e90dca1ee43e486b90b121b3a17dc7bd0f350be617d807505f12f9631d85b10d752f8e15981ea97c318fc176868297bf1f1c3e24bdd8c9e1b2a1cdc3650735) (ReplayFast.packedGroup 6 0xdc1b7436d806e0db204cc031013102560188094812f00c404b409b8062026a089c043022504460218110822b010c08a410f8086043a082c033020902be02080ae8167010405940b1808202c205ac0410169077602281dc83bf01140ef41db808a076a084c0330211041e0198106820700cc0814385808e0e121c3c047070d0e0e02383828713011c1c446f58f8e1bd23b7c7c70f211dae3e3876e8eab1e7c3aa472f8f3e1cba37ec79f0df91c1e3cf87068ebb1e7c3b5475b8f3e1d7239bc7a90e6d1c663d487188e1b1ea438647518f521d6a3a2c7510e891dc63c587708b1f1e842c747898f621eba3a0c7b10e811e163d8878c8e9b1d343c2477d8e9a1df23b6c74d0ed91d7e3a6875e8f0f1e243cb473f8f121cfa39cc7890e711cc63c487308ea71edc3a947818f6a1e1a399c7b50e65185e3d386168deb1e8c30b405d8dea0172379c6f300b91bb6376805c8dd71bac02e44cd8f921ef43c084cc86071aac18146b98d4a1ae235fc6a50d7d1af635286bc97cb1a945f244c98d521322266c6a90999131e35484c689971aa426545338a4214ca29ac5210a69319e0278c7298bb01246334ac98a522b2248bc04b122d29263578a488eef1abc3bb4c4380923172394c5270e512aae2268aaa951716e4545461f8442187a617c6af18851eee35787ba84f7082413d4bdd840e30ba356c6ad17b931163568c448aa3013c2a84c4180963102611c6b3184510a602784289843081c6104c1181d230420f3c04d03cd07a602681e883d701340f541ef809a07ba1cbc04f072d0e5602783948727013c1c94399809e0e621cdc04f07351b5e35786d68dab1abc36a46d98d5e1b62369c6af0da51b6e35786da83db01340f641cf8076073a26bc6b109ad1b1e35686c6836b14ac0da43698a520da2060c0490181031602480c48ab7149c2ad411b8096046a08ec04b023904860258120823f012c08f40c38092030a05ec049017902fe02480be814f00e405341198096046229ec5250a79150629285408ab3149c2ac45578a4e155a0e6c03b0399075601d81d483a300ec0e841d38076074a1bec03d06f90c16359830497d71a945f5453f8a4a14fa2a1c5250a851b2e35686ca8d931ab436446c58d5a1b12361c6ad0d8531ee0248c7a8d4f1a9435345a58b6a16923ccc04d0f31307601e8c1c95bf08ec11b8ade96cb035c06d8b6485af0e8416b4c83817a022c640c08d0b5531fe1cb852906ce18da63ec5a3046208bc31b846788ca119c0164b8196de2ed41ac8b9c96f305c404180a68b8f0b8c3c781bb1702151c5bc454b8b8e152a63dc0e3083a319a639c41b06ca0e52634c61d0c4a1a6a633c08d017d2616324857d0d3508fe2d781bb047d1a9e35486a713092fbe02784a091af192c63f453b8c922fbc29d43d9804a0f6446b4c51844a0c8c0ae8264959b116c23c4ac9876e0ef41b44ac7827a04ec34f4ac18c52188455cc69b0d3a050c17b4aab8baa0f3421c4a918c96117431b4a8b8baa11343044a5f8a46172c33581d90a95294632085ad0d771a9435d4a338a4e28ca0e0c1c114a20cec19a8826838329440e08a49108e0cbc41b473d8f421cf2528ca510cde297a528ca5118ce297e0a4887706821f42528ca51067e0cec3f84a518382292441b8337100929263378776946715cc3388728848b09142d54a178ba218123b2c7a10ec9284627886ce8f1f06ec3c7473b83761cea2b6c039007615b24fcc03b055a0c7c16a478f8b5e14843228315054e0b8c29982c30e871e3c3d087428e77191429085af0522087418a8533047e1e343d8873a9377167c304497d8c6a11e2428c1f314b520f602e8a91013515b6112856c8fc7019c03582a28eef174c36a47298ba21562377c51118a1188e270847a8b4b1494324857d0a7515b619182668383070401c803d0b4a15b42028039007a188c424456d838200e401d856d0b4e17fc13185ff0ddd1c2e25c849e8ddf1f8c01c803b0ddd1c063d0878e8ddf29dc52482391375188e5608aab07d226ea30dc04106660cc405a459b8f521bbc02e44b38eda068c3a6872885af1124639805c83830b5c30d8623107a15b42c2859b038218244288a51146612cc34c8c7a8c5b19042d6852105a60b440db83070a661aec3c687b10f7d147e38087b50e42068a259cac10c36188c5288a3301b219ec56383ad026a11243b487a90eee12d216bc61b0c4620f42b685850b360704304885114a215cc33d840d158228cc06c897d0d3e2b1c1d6813505ae0e6452f8ab901c2011c207807b027627e450b851f14210b5e5608ac7075a1034316862308fe12cc3bb87750f521edc3b4870b08960b5c52f84a501c2276e09d807a85af0f841ca8551004a2aac1f483e713762b2407380a702de093c54d8a4913f20b0416b497d958225f425f807b01c2276c52f8413091e2b324becac1081a1ac435783991572103c4be4a518fd21f8434f4a1181e612142598111118b1dcc38ac7b50e29147e35886af02e6147c0bb8a108f071e4c3c147e1827e1f82428c59b0b4a01240278437118a1a64528885114bf2b0455c841113b52146316804b009e188c2528851158e121455c4a518096285a462c04b105a285c46282dd151523160268a5e8d471044242885083830704462856d0aba20f4528861b0c8216b429086a30c5a11e423b836b09b2)) (q (ReplayFast.packedGroup 6 0x7d452d4db5840607e45254da1876e36826d9c71b02211d2e4f6848513b90c0e2c7874b060536c6038806f060136be03b8079060136b617388f89b1f14942958d8e9b57049c0884da9808e010c50444a38c4a18c42938529094a128c20f8394920f0bb44834da78a4a14ac10981d09b4b10946874da38542182260ecc15183936862938529091e0e5a6cfc26f052d36761fa8d9b87760df26ccc29f043218126cbca4513ea0afc5424d95950a0d645384d93947214bc53d4d9181d2115227dc4fb1149259628089649b1f08440e849238d9a256c4914d8d943e286415f89de9b1728c4544835914e92b0e5598ac3090a283a6c4c2990c09361e36e86d69b0b054c0a7802c9b0713c44a24d81985a12ba6bfc5910b2e0a226bec5bf0e9d349e09e8d268eab1d543bc4d7b841607aa6bcc1ab039935de159822f060932962ad8ca50aad35d62a182130e9d2e0e2e2826695cf2b9c5c18239173535ce343868d0c6d35c62dc8d6f88a603942034ceb81be328a3c3c5f90bda16aa388c56b0f0e1c4239fc219027e1cfa647c47907fe11da548c45b19d5185e54884db191d18360dd86168c1718342c8860a960b06045824c339866132a35cc6b9186620f2013c39119d2344c254855b122e083401381e69adb141c36d4d6b8276047a6b4cca10d05359e231849e9a270e4433c849e942319945084bed8446089c689476f8ca62fb22a4c67f0ede15226b2c2b105a9185e62c82a70c2d358e1bd85a49ac306ac0f34d5f87a20f6c1be4d5d88b613126adc1411ab303b40d34d5788ba138466443118c860c4435d4d558b0a070403d4d5384e6076a6a8c2bf0379353e08e80fd81fa03ec31b4d4d8a6e1baa6a5c13d092a046a205c0f30209100e20585950805111606c84449a93151c0ee4d4781a200c409681090e1e1bf462a8003012d0bf609d820b05f914de38a8733021e076c0b9826b01790fde29b83f706f935160688031008603cc3784d438b2e16a4203473f8d2a0c0221dc75f0e3d10d621a843a8de7176436d42978de61cfc14b4d4180ea1312326c3c3078201e403b864d05fd34fe03784c49a7b0ee41cc4d3b8c32189c23b4d398282131269bc0f9122d34d61d2859a9a6716542d482609a6319443654d2f87e60ff42d54471826203cc242811288d711ac23886369a5b108c06047b381ba1eca695c083014d1cc607981028dff016402a805b037a1cc438886ff1a53041400380949a4f125408e4d2599ea040a691c41f09360e4a690c7971a3f1c5c68ecad10205346e00380969a2301fc6884d19901e1c0a68bc10519f2044268ac06f08a9344e158802c9a2302c4381880f012d343e04080dd017d343610781d09a17195c16882d51a1308440e74c59854e0b8c161490181d62ffa45fc03d18b10c2e480830b117d231e18a8309118d1ece04080a68ee31dc43d9465b89e2196a5adc0cd01962d6a223c0d9019e2c02220c44100aa111a683c3ad157d12ce5578a590a8e2b12222c4b3088926464c8855f1315341623384a29a0718a431a84a29a0301dc17f47b187661ec267fc1a90379093e12781ce91730c641868317117133f6273847699f7041467ccad10e2d33de1158cd899eb1bf438744b198aa1de42584cf398fa0c12678c5b10d7933be0b38c9499db0894191830499d7195c31b4ce98bb619e41c8855699cf06ec322853299cb08841324ce384420a22670c0d10135337e0dd82c299bb178436d4cdb83960b5266cc31f1845335e173868299ab30e42d54cd38caa1d3a35fc6430b661afa335c2a70c8619aa647c5b1191d334633c85588d7f0c6c35f466b8a4619ac3d24ccf8cae11e2666c6f50f71122e2d48264821b0434336848a8e8b04f408f46178e8a185a665c3cd0a2d332632b8476998f11dc23a865306f9331622d8476998730cc2644cc1827e0bfa239c37308e532fe0528170997b0ab41684cbb8272046265cc1cb0b7e150a65bc47b02820ef42624cb5844a0c12659c2ad0c6d196e32d863b098d32c62d686410d7132be04580c4995b08946114c87845e08c40804c3187a2321a369c643098d163633a85d90da5162e2e280a5080d16262d983190d75131e2c484c70b16163435c8c310d9d2f7e5ef84c70b1a1b3a655c7870ad132a61b08392994f137c22e837b08f5316e1578c5b08f5329610681e68c9b1a6c32682f68edf1dbc3d5458189ce100229dc5810a75328e04480bc99431b943d64c9f81f2327609d8118993718f42af86809933085417b4c978de61ce40ed422985120a2c11481ea992b08ac1824c93991e1322648c0890189323e61986be991b0f5c22e8c8b89c2135a644c089017d321e26f845d09ad32162d886b88f8f16f43e34c158b82193c60a4c838c7631e62d884db152230cc35c4c7381c6030a3ddc5df0f7530d627585c10d91305627586c29523116426d89898792131a41ec3cb098d1f861e484c88f8f194c1bd874e8f7b19bc3dbc5df0da51ed607080c2886b167421a47b186c20e5a3d7c55f0cfd0b5e02382d68f5300c441e462d8d4a18b23d3c04919050f6600d83d88a77149429d47a381b231e23cec6af0f391e860278c148a97148c2a5479f8d622a423cbc04313111bbe35786ee8f2308543f04613809a184a3c6c13b05ed1e2e2e28c348a63148429845498a4615220dfc035037d06f601a81bc86df) (q (ReplayFast.packedGroup 6 0x195632a8cda8c1b14843064c0b8b72302a76fc07500de0a8a76ec0e7014d3b6e10a82a29db3070c1334ed786c60f7a761cec316ce2ce40c18b029d873b0c5a7817d15e532b618e8cac9dab01c403782fe86eb19541ba4d75842a0bfa5dfc6710ab116f60b880e716f10dd62de874f06ea14f25dcc55d036e14f22f1c2850506178c6444b4d977e2d342438bb898870a14621828c8923124448b84a8804b009405f4375838e0dd20e6c5431aea0732769c5bb0c113b461158c22816f02dc21a45338b5a19042994ecf9b0a11a623483db09ad3b361e880a50b8a102275fc6611d7d330e1e484db198632c2765cdc9059d1aae0e181b486071aac1814a5f8abe297a764c2210b7616aa686c3b907252e0e2e28b831a1a0992649c3c909b6324a763c2e50cc21a026aac5831aa933ce3598cf28eab0ea43aa483b826a20ea713c1271c4d37ce0238df29bdf04b46f74c7d8d6631f263fc04f18fd388e0688e229b07360c4a34d45824e3512653c653194d3b162ec8ec49d5704bc7554ea587763a92705c0cf1c1537f60958dfc9bab07cc6ea4d998b763662750c12d020534460648d109a9307e46a44d5183fa354264dc65d193539661098e58833710940cd41d1842607421fbc3c307ed395e1dc8ea089d70ca42754e2582823892164c211059138361df8e0c9bef083472b4cff83e633fa6eec5931bb9348e0cc8df696b70ed4691424f841e093a331c0cf16b5111e06d84468a97198c2a54797824a1e5a377c6770ddd35861038d609b6f03746db46f38cea1bca65cc655197132a61d98ca898cf0ed46334bdd83562f722a8c3b30aa1308601d8c209d8b19d46524ec382ea05e458d4e9f85623a7a760c14d079d3afe173868099cb0a646724d318cde34c2635c21518d53af61be8025014d150632985409d771d4c3ca4eb9876a107c1cc4e59877e39620cdc19b18e5334e0e68cd3039d3ade116828119013ad607184251d67066464441d18a72074209bc1370b353ac62dd86069d5f03846514ead8b3e16a421e4eab857e0422754c3e108a93a9e2c8859f04c13a9601e80e907f201ec00f837c97ef085c5fb4ea38122023c2d54ea18a9e10841ca4e9f855e00b274ec02b039d3a6e07784549d33109474bc0e308a93a562ea83cd1d2716e42d547558eaa0db2748c6770eed34c636f86d699671acc6594ca1862e0bb45288ca1193513ae2758d309d1f304c746c151029a30f2745c2771d1303843d34d3f876a0e52145c0731a7d0a0e145859f05053a1e3e087010a693a1606f8c889d07118c28384d69d0317442ab4e7f831a135a68fc0f31a3d39f609287309cf716d429e4e79846a074a73bc0f1020539d603a8071034d34761c18d1d0eb139ce1f58e7180fe39c23b7c5bd0edd39c60648096849309242d54e6f8316343a736c037074e3152735c3b700f536960cd8da49cd30ed421183929ccf10bc0c98d0e9ccb315439381a29cc7109407180be84d30f1472f425f84be165c1344e618e46068a21dc43b070d397e0a08e029cbb0ac460f4e5b890a12ba72cc5390b0d1d563aa84ae9caf154c0f54e5582860bfa729c3c5098935f60e68d7d03a1394615c81049c9b05047264e4f81e6049423f8d209c9b037c0c981a69c970fe422a4e4981e6049438681029c8f062408c4e45825a05e47134e438cee14347004e4187420e0a71fc21900f538f60a080df034d375e0a081a69a3f049468f8dd69c77062408f4e39831a069a71bc07f019202c271ac14101da05cc0d34e338afa38c62da86049c5f03f408d4e2d80f20bfa715c143181d292636f8a489c530edc1c94e2781e637ba604c2131811388e40787531c451b662ef86d89c4b0f042624e2387da0db40058096803b011c69a4015802a007403d4e218026006c03d4e1f832e383a694c80f1a5138761f680969c3701bc0398d5c9c330f0407684549c2f0d8c1be4e158ce619c41cb42c985920742709c2190b0d38460bc8daa85af176c2ac408783fa00d409980d905ad021604280870b55383e24987449c1b14e41be4e0b882605f40584e0984e602ba6bcc2071af11bc601986f09c0f00cc09883ad0de1368e2dd8da29c0b193c3634e038072039403d441d883a109c2d54e018bbe1b6a3ddc63b0d7509f628687ba84ef09dc13e85aa9bff065c08f4dfd890a044241dc1a3107612ba612c131020630942574dfb885631726fcc42f072506fe0f981a9037d37de2178c889beb116c25c864b08f137ce3ad8c5500020e0a6f8c4550b7210226f7c1a3184e040a6f6c3b3085e32a25fbc0ef17ed37ae01b83a918a937a62428a129bcf379c531835914f1379e1aa835714c137960448c3c9bbb168c6ee4de3866a378619d891e9b97372c51c8a790582279a6efc0cb13a137761338dcd04c92f9e2e1861d17cd376e15e812f020937660928dd781e6043a6e3c35513cd29166e18aa7074e2afa428cdc710a229126eac2c119fd374e09a812d13e1306660c81ea9ba3037404080bc9b9f00ec01c82669b9b14942958d0c89cb13941be4dcb9b9627a415d89e09b970af415f8a3a9b930b5417c4dc783fe07e451a4dc5806e00d451e4dc3875e0eac54f4a8f8a8e2a3a6decdbd0dd9370606880d9136136fe2cd86ed0df634a65688d289b7b2b440844dbb806600dc4f54db9808a01044e24db7810203026dacdb514e2) (ReplayFast.packedGroup 6 0x2f9c31985250a560ca46854fa98a4a149c10c8fa89f5f323c1be4fad8c62187423c4fab93562a341f48a929f530efc2c34fa789b205c27d2ca97132532864d08a1d0472286232ec65d19413e8e10681e89f43168c2c9816304c513261e584c8839300ec2d1859304ca0724074807a9f3f0fe41be4f9d8c62187423d484d8a4a14ac01d820f109a073a7cdc5270a5212541cb4a35946a14bc5294f998a4a221c44285990b42164c1868e8f12a92a5e54b89829f2f037403d4f9582d610027c9ca4714ea08e44dc4a89948e2a2415f89f69f2308343cc4f638a4e14a47b14f8f8c6618741694de79bce288450f835314390936292852b049a3e3610781ce9f1718c430e8f89877a11da7c3c12d01a2166c62a86fb0e1e02547c2c0071d413e0e20680c29bcb03e46f24f81878624c27bfc5970b3e1812636c3c118d93df62d987ba8cb7116432d45838b06161403d47af8cba1eba776c5731dd90bee2d982fa981300ec6044f7b876e349c24a802907253de6025804f0951124631484909eef09dc3d34f75890212145aa4ee780fe3b9a735c04f1cd53ca60eb8f288f071e0c2a64dff827637fa7b9c4e702e13bbe27884c68cd3136c64243d788ba13841eb4651876a0e5a2a6c6690a990f7632b86b10b420f7477744f786521942264c4f709911f1629085ad0f8a29424a6c5110f0b19dc78c45358a6a1e143df8a509263149c2928586915f22bc4a6832f12613dc610981ce9edf195c16a82d1042233027b6cb5302ea2c7a7b5cb1502ea2d227b4c65306ee11ea2a6c5c90a993d9e22c84f10cca131a62cc74118b122be4988149067222ba7b2c08300592d4632b803b05a52c7658e8b5102ea2da22a4c65f070217242a44f6387720e52672c5bb19c93a6e3018e9b0c093d865cf852f16fd3a160c58e848a971f043df87930f12152c16c8c9a8a93157c2a44941861a25025efc77f17bd3d7e0b2840085f7087417d4f5d8a1633727adc72f0e9132962d686b8871f0e3c65240278bb6009a367c5f30b5517362dc8c4c89eb173427a86ce8a77192429d4e338afa182a29dc5d30cde14ea26bc3b7072d0f5e1eb850909ad138e1b984e298c31b847a4453b8b6a15f471989850a76180c630869c814316ec0504f5999ea39f27abc0f90112056a7aac65317713d4e1bc84749c7f0f0c71f4b21964205d45aa4be98b6e1b745f44f518a261ef27a7c4ef18f13d362788c788b0316d41e6837b089a16027a4c5b717d106ce0d982b692373d2448d4f4b841206c413a81e69e9333a448e4f4780fe02ba744c0e11d1217540614f45877a00f402480e118d52ee631f87410f1231645dc8ec69e630ce444d4ea78b723a9a760c3cd089a10023c5c5c5044a0c8c3c580a506f6071476084089e3f195c16a46bf8d7e0c6c0dd8f310f7d32f62798c7899730c7c629c65719792fb622685d518a520f622c84ef107917062e087b8813b0c9c65c809d0caa0ddc5f64eff81e61bc2753c6e30c09353614f8ea699cf18cc78f45c18d521702626c6b31899302e3588c0a8b5f16e477f42c98b5e339a0d7c1af0591316e0228d4c8397188462d409d8b7e0c9c65c81cb04ce19541bb809d1d3d170e2dc8604865713a419585c30d593d0e09686f099c70a646714f41878211522ecc6750bb13cfe10982cc8a7f15bc29f4d1781e6345a2bac6790ae93c4632784e91e213cf61b0837c9b1316ec2eb8d889e77175421b4cd58baa33520e8c1ab03a11b1e1be847a8ca319443634ec78c7e3b1a79cc3bd08f53cde1d8859a8aeb0e442544251848609442d5438b8aea19e42e8838b0aad3cd611282a29e6716ec3024f278ba23c9a798c74105853cbe1c683689d4f08447538d989e5b343c75a84069e4f16d47934f2b87861152794c0a905193c9e2b786048e9f16d43a74f258b76098a2a5c55f0a953c8e2dd82649d9b13c445444e389c63b32188c2a9199a0c42790c1710106056a78fc61d0a4a30841674f1d979e2f5c33e8bb49e3719dc31b4f198ba61b6a78bc32f12693c562f08d6d8cee35b2789c6290db53c462db86ca89ff13fc4ba4309861223f418b894e9323113430349659322263a27dc96509fe13ea4b2c96511513c2e1a0889e92d33c2c4a888a5867e2392280c8a51e22140427c89689e23260c27b896e9227067404480c086130c3418489129e1f2c7c0be8b6e9e1b3c34489831511a53c3618b83191179229645988ab09ea2292626c5d718993b262eb8ec89e170cd4784c33111ed170629183cb0b813c1e35785e118991b5e33b85070dad1ede28487b69e0b0c644614f0397aa2c7c0c18b529e0319dc28884a699b716e42268cda9897174c289844d18953bfe22683cd08093bf614c8221188d3bee22683cd0b1533ee079812519f53be62898e008bb317642ab4ef58cee178477a4ef78a261bca77ac5110db53bce33b849e9b5b0bb46d64cd78cc2335a671c22119c6310c68781ab04c509062d985890522087412087c09de31c343b44eef9d3e18da3b3c767012d3bb633885569dd7188431486a09dd30134027855a8ecf1d9c2214ee78a3e02c267dccfb021d309e61381a29dcb148c77246e9864e02946a18c468b1f148c2e4858e8b83172437444eb8b8213aa120c73d04813b9633487a48d570abc3554ee38bb219d42ac46ab84461aaa770c5950b52099a66dc3cd080d)))) (q (q (ReplayFast.packedGroup 6 0x28f40d480eb034209ac0fb82a3046a1ce41788f5b03791d2651e82e10c4a18cc30e81410d4227ac16982bf11f51bae0fb80450a4a14ac1278dcd135a0ae417887490dd62aa2471c0d5153d1bae01885fd0c022a7c52280d518a912c60228a3d1b8a06a464b41bf87422a720d0c2e10e3a06fc16e8a0713d628f40d4812f1b7607dc02281a105ce2aa446e86eb00ba1ccc3be81dd0bfa2a9c2a38a9d09620edc25a8aa08963149c29483971f3611fc2588aa091bb23242fe8aa691930e7436083a503af3e6c54e41bf93d604bc6dd81f703ae011451e81a9057e076c39a873318021d1c0df82f103421cac3758565154d1ce615c8dcd119228f2395c5fd155106860fb8739147a06a40d0873305b2076a0d0c72b03421d1c39c8a3d00a207dc16c82f111930afc4f542958c022a7a0d0c739147a0bb40d08cff140e0a5453288c9069e288a464c8c9139a033c4508a9e919304e40c78c628e731ce453280d701a60d4c51189ad02d22a3239cc2e10e3b18cc30e824d05a237320d0c2e705da07dc51e81a919fe076c11a82950e72299438e81a11446228454f80d5135a22d406789cc916b16842c98f950f6522863008aa8834306846ec89ea91373ed411a8094912f31fc54e4807828e30f23f6c5270a5609ac13987ec815f149c29580af1c1209ac3f6c1ef14a51f5e1a5834f14f113ae2af88ae802b22d449a80150a4e14ac7dd84eb112e201c3eb81eb1af601e40388075034e379c19c88a1113634043f647d78b32168c7dd84eb112e0a3446488b5126a005419c87d711360b8c6f28a0305be2932464c5990b462256024804d0519201e2cc85a30a4e2ff46e6828489d724d40a48fbb100e22d444a80150b32168c293832f1206255c18b82e314f213ac14c8c69050922d649a8337116a201c44b48b58b32168c2938d0717fa0a1414c8fb491430ce419788a089d723242928955002a14ac0e984eb120522565f38f1711ce0ca45f38f1711ce24d4292852b03a6225445a832519cd22d619b88dc912b3c5c49a80150c6622545a8890318e23cc244ac52b17ce14940e98f1719ce1fb649a8015067222d454b87ed112a1fac47148b58a4a221463888b499cf24d400a852512aa2a5c46448e7926a00542d186330a4a14ac182895511920cdc4738ce703a62a5c4814ce78b32168c319861d19ce0b3c7da82849af7149c295820903d531c6471804d0b32168c63888e29a0f00547c74b5196a22092680c5a30a4a164c294826302de02941be8f9c98d32ff47d04c3b8a4e14ac10681ea985b27fc509854714112ac6319861d05a12a5e17184eb837628e2272c0771c5907263208f4e802b072400a807700f23ec417b40158392005431885250a52187460e84e509d60be434b847689d700540e485250a5213ac1be49978c66187419482d4839307244c94965949e2ab23c7c997144907263c785990b2607244b286030d2e1b8a4b2c5250a5200540e483bd06fa21e401e878f0b32164c2298c6b0c0a1a5c75341c98f1e07245678c6912c9072600a85250a5207241d9898f86fa139c43ac63109bf187423b44b389660ec41d78aba8967341c56241c98392149c4c741c984c21e3c318861d0966137c23b83a3008e1b8c33d887904c21e3c0e48851002a16643198593151e181c5278215152e01dc602816d132e04d406c84b510ea30b254bc03d0a4a14a41be879107c21e8c4cb4a8f8a4a14a46ce4a4f957e151c52b49979436151c51744df802a1e3c2cc86310a4a164c294861d09be01e410a837d151e181a26fc78f0dc619ec43c8015007a18c429285290c3a137c4cb837d07c2293c547c3f508ed293e2cc85930c0e2ab43c887a31449265e0e480150c6601dc1bc8a971562059c60244df89be01dc6ab82f689bf18c429285290c3a0df426f8476932b30ec56741c98c4a18cc30e8015132a0ef431585270422050c17f84b918fe0724130878f159e297455b8547131d26560e48525042200543c786250c6214a430e869b05fe01dc443ccfd06f90726108864d0a5614940e78be71b1e06dc00a836b0dc60bd40e488871326222e2d686411d0e32c2443c6310c3a136423b41c98a56149410881cf17ce363c165801504c21e3c2938887132a265c0e48f990766293c54a46c187560ec455041bf947a06fc529464d82861a5c17f42618a4e14ac6bd40158c62187400a864d08f21a5c13086e28c9b00543c785930b321814126860301de0854312864d0a4a3eb40a188f718dd00567d6878f0b32164c54780150782180a00ac1430d821e3c2cc85930a4e14ac294861d151e180c30286c5042a03bc6ba81eb002a38840e0802d1cd6222c61dca5d0a8e2ada547c1430c66187434b82f905fe084416a46c18f1e18cc30e8acf1f5a1a5c0a182f905fe084437182d504c31b047ce41c98b26168c6e7859900f60a8475881c904c1293e5478a4e91ef2b3c554852f148d238e0ab815918791e3e68086950a4e14ac10c81eb0aba168c292859311ee21dc43c898b126a238c2c182f51b4e24543c788d505323e8413048e38b32168c2c9829d050e038c304489791c60ce444b48078a5614a440288e3100e0cbc61d88e691ef23dc7ddc3371269340629382190a4a34042c34fb7878a3eda7dcc2191f013ede10b893092cb149429389649f6b14942958f8c9f6726b41f58a9e9f63) (q (ReplayFast.packedGroup 6 0x1bb440781a10e1e012c319852b0a52187401d827905720b4408280f1005a020c4d683871ce109e6008871d14ca010453d812f006614942958c2b03a6294c11a8d9e8233012c08c8a3d0076379208cc1a10e1e046453280af153e03ac0c8804b002229ec0978033057e0414002800d1bca1bb401c8c01135a08e40de41198096004453d812f0e3a28f415f810501e204646f240eb802229ec09780c701b6033c06a80d914ca27344d68a2301d602040c78a5304f202f20d0c0af153e1cbc0d0819b81b6033c0cd8a65139a294c104c20904a709e43cc41a1815e2a7c0c8801114f604bc01986250c3a31540238a9d03420edc1dc8aa1154e1a840ebc67d115d068601980af153e06440088a7b025e31540238a9d000a149c29483971f3611fc6128aa083230e741d683a103ae2a82057c0af0156288a057c01114f60d64554860114c9024e0198239012a34a43ee80090dfe1bb2008caa90c62187423c80ab144604b401981a114ca035c04985fb154e080c0578253140e232402e875f02760044407819115a218c430e83c10d2e3e6c2628a9d08f6139c23f810308aa003c206838284a700445688e7c83e7080c00e419181d2038c4d689cd0322076e03f8094815718c430e80aa823301a40ca81188343228404940af808a09845294093815e299404983511445024e0578a65002230041308a530336203c318861d012626b40b5847a8127024c0c8809b1f66058455141918a4a14ac11a82391a1228f2057c01118020984529819b101e06444e681a1135a01fc0578a23012a08d47da81db147902be0c889cd034226b403f801118020984529819b008a02bc4078033025a226c51e81f30b361c940bd81a28343058c2958525049e28f41308a53002230045468dd5046a020c2d085931ebe3b720c8c01118020984529819b15a201241428a3d0322288c09681a10072020461e80f104a62a3414ac2c10209094e2d0859304a605bc20087b28343098452980111802066c1428a3d015e0644511812d101e26b40d08a8d052a08d467083879f660bc60b38aa2852b28f40f980e1042a0a8c13584b105be281c09d8d7514920cec00a42858092085400885250a5600ec6c781cf049e0ae411a89ad1a5204946f28a0683230044600826114a628f40c889ad03b7057c54681a1847a37520c8c169116a0644546419b953e149429580db019e035406c8a65139a26b45118169049e22d45468a3d032308d46ea40af873a0642008c261002102ae0b0847a80231c5c0198a53008a02bc503812509d606843768011153e035414289ac8023004452980af140e04942758033008a1c5c0d086ed01e6076c13580c70e2e1d641e083b507862a8454e8aa71bfa12142a3817301560e247c189cc8023294c0578a07024a13ac01980450e2e0684376819b135a0a140088a9e850b18cc292852b01b603645328a23042a093c0b4813f1809004638b80af0342281c52987350eb2076c1e083b507862a8454e8aa7090a35242a38011070d076e52980af140e1c5c31286330c56149c30e81db1542128c63f8a9d05be11c20edca53015e281c275871703421e5431286330c56149c30e8143037e2a9c0ed847f18fe2a742a384c50cf615aa0edc0f3024a0b7c08941a1940e149c294839d032206840df8aa7074a2a741ca8397083e108c23f8aa5139a060c3cb41bf84321a647c041a1873a1894319862b0a4e18740df8aa08337294c0578a07024a13ac02280330c4a18cc31585270c3a06840cd8077028604fc5508a2301a21bb40c881bf8746128c44b41a18e0601cc06386ed0322038c07689cd144605d47a341918a4a149c0c88a9e8337294c0578a07024a13ac0228717006616642d1819b14ca06844e6828505be37640b98ca28343034c3818f47030606fc552419b815e281c381819b139a03241788f468337294c0578a07024a13ac02287350e2e00cc16f81db1bb206a40c28a3d154a00ec0d08eb511c61bb20c8c3ad148a2a8434c8e12815f04ec52980af04da299419b833f1aea292449a40af8b32164c14a8a65015e0644219860683230d44511813b0c6218740c8811f092611e2057caa914a60a5453281f50b32168c142813b008a00cc31285fb154e232405786db03361bb406380d7019a288c4e6818f034d066e0988aa10d2e193417c86e30422265a057c8c90e6a1c0c3ac852916b6066c54e89cd0a8e35240668009002202bc1c3817308fe047a14acaa9042a04ec5298045006617f446e8aa705ee19340fc8aa102621bb414a86330a4a14ac30e80d901aa288c4d6824f1805127e06c81a288672a9431285991552294c2d086310b46149429386950bf6384c2fe8a9f07720f145328285153a10cc24f8aa104da120420788ea89d707d40fc8a650e562a9a0dfc173037e069c4e68175144506fe0b981a71446035c3768eb5153e348c0df42f182e605d44808a2283bf01140fc86ec834314ac2928211039e16640d08aa70bfa17fc6d18a9f181206fa0d0c6c11b860e940778e6b153903ae16c81a101d61cac553867d1542050439c8c6302e6077c5038cfb13d5077e0c787ed139903ae375872b0e922a9c51e81a903ee0b8431285270a521874075807909d61a8439c8c6305e205cc3a387150e66077c2a38a9d072e3e6c23f8115140d13ae2928527127613ac49c40eb8dd6) (ReplayFast.packedGroup 6 0x3b40a086250c62168c31985250b26149c30e80151c4a161c72c844d03e20b4c13180930aa209e200ac1bf08de0bc41de80ed183a050400a8593089a35540258049009a26fc4e489c505ba20a2059c00d016615ae1df856a816702cc26f456b8c621494294861d110d137e2c985990c0502ce26f800c802b005405984df8c622a3c26f40b3802a03b40a080b3034d024e4de899b1392271c4e1812f1d560afc0698cf5012502ce00a803d0a4e10342a883bb01da18ac0df814102e602cc2c1804b009201344df89bd139215ac4e240b3802a149c20685510c4a18c471280b313b118ae0a080ed0c4a16642c9861d0c0a12c4635869d1c4a0a144ec44b18a4e012402689cf13ae27142a3886c850b18943188279834e02ce0c9818f0951005620685a10b26005423782f1080e39bc4ec40158a4a14a44c7806500e601dc0c8400f801a003c059800d002a0a120c4c5930a4a14a41de837d0b4211bc0ae8406802b00342d086310c3a2a3c07684770282005473f81a6802b18c4547861d08ee06241dd840d0282149c2a88625002a13b413c84a91a62131200ac631151e187423b818901da050431285990962069c0b9818d0292283c4f986db1072347c1a180148ad70b7468f44eb824a345a258c6310c3a11dc0a08191807a041e08381a6831303b40a08189034d02ce293840d0aa228942088415144e28b4292852907760df41f082d1134239c437d870d151e18c430e89df08ee39f470f89fa801f003431885250a4e14a430e800f016628942a883b306fa0f840c882d1083e26845168d11030627ec7cd8cfc8323149429483b306fa149c3d88551015216642d086310c3a10e46d0849b13f6323c1f089a11ce21bec72489de81670034292852901660eec168837d07c206444d78d1102e603b42588a090272069a258ce710df61c3473e89ec832303b4547803d009e12c4083c145100d02ce142800c801f003400781910166041c2d0837f0b3202a421b85a30a4e0e1c6bd896514ae0a3413988ec870f16642c98606820f18c429285290c3a0eec54780ed06fa0f840838d1102e60e1a1e1c1251dfd041e05482d1151e0dfc31285990b4218c40838e7f0312063421e89b50db609e2083ca8f01da12c2059c0b3019203341e182d10bfe269a059c5250a520efc1be83e101661bec3828e7107862a3c07682d10bfe269c08380b502e612c6318861d070f069c09bc14108ed041e135826f1f222692059c5250a520efc1be83e1016605cc68883c305a217ec4dc40b38e1a149431885a30b2614ac30e83870166001c03f83c3151e0b440af8477133a09940df81071ee2372a059c1370a4a14a41df837d07c2189429380b30e06203c04b83c301da17ec5ff81a700ea235c2c343c382ba26c21c3c5ff08e20e1a09bc5250a520efc1be826b1f2204dc52b826f14d2085c23885a10b26101c072858b054504de1358f9105a217fc09b8031134a09bc4d34137878603b41358f910082292c2518a4d040204dc6eb8a58894703b45ff43c381da010413785ff07862ffc53043c383ee04dc6eb8a6a826f0e8c09b41918a4a14a451383bb05a20df44d083e1006201fc06480971a221bec37b8173107e02cc13581911f22286c13785ff143906463868751008228bc1d289df1cfa27ec0c88a1f025e08142cd419184c228bc1d2837f0f1e0e2423f8d6a801f0f0c0068191145610fc2d0837f0b3202a421b84710a4a149c295852909ce0df403c800f094625c2007c5250a52003421f85a106fe1664054843703220f0c51584e706fa01e44ef84e908de11c45178a291332033c02085270a56003c4b984a383d61e3a007c13100660e843208cb111161efc0ff8e0700ba003c07b80f50ebe0e147728e4088e3149429483bf0867139c1be43c3801a10fc142c15d02c20a120c8c37f087e0e8400684d903220e1e0ae828485e318c429285290c3a0bc2142c5a10a4a164c29484071f160df20c8c191019e268403f83eb0ecd064626c85a10b3202a421f8437007a164c30e819b02c627ec365819110b60a140a28181114d06460cd89fb13be16842cc80a9087e10dc067852b0a5228c40c88d85070e136c73e8ef1088506462d08599015210dc292852700ca018c026819110b21e3c3498586870f058c51088531d1a2502178cf8906f90b46292852907763e7a13cc0150c4a18c429385510952248a12ccac304b212042418a0884b32abc2438a0c834304e471d419b809603e41424191944e28a405485990b42012c027810513f610dc3518a248233346404a400d801a27aa082c6250c62012c02784a481d7143437140af85be1fca008c5270a521942006c00d002229ec10081fd14ca1c7451e400d815e2a7c0088a7b025e003450380f3023226b40c881050e1e03ac397819a8323004453d85250a560ae415f82bd147a2a3412c81d28233003450380f3015e2a7c0088a7b025e16642c980d501d6041415c82bf147a1c746d3860681d703cc0218a9f002229ec09780330a4e14a4384870f0e2a31541ce8a4507422a741cb847f02260b7461d8a52801b02bc54f801114f604bc019804b0322068438780eb0232273402086ed101e300413c8a3d057e0414078800d037a0a144d68e71047a3ecc1788a8c850b14ac29480391ec909e60578a9f01d600cc0c8801114f604bc08c89cd0082))) (q (ReplayFast.packedGroup 6 0x27fc6c781cf057208d4694872302ee068a0b7c05700a607c4292852b04c2278c4d288511b1e073c15c82351a521c8c0d1811b82e6327a02ec00103ae002414a8d8f05960d2c54a4001800221d42b380010012003443a8a8f0966374c4f88abb01b2075c0cd824d00661bb45688ac5155e00743928d451d42068c50680f102e63272000c1d7001a21d454784b30336093400481350a4a14a400083e106fa017408d82530b363604392847f02de1d2c0d181731ad505be126813504a61cb433d86ed15a2042415c8dae8237059443a405d8a4a14a4006837d00ca2a3c004803d0b3216842c9852701b2035c09b8dc114d21ecc104816f09d23a3c4b28a9312960c344c64001801a21d4547819b0012149c00080d901ae04dc6e08a6907fe08244b2895c800321d40068a8f0966075c08d819b000209340048135086614dc129805d0eda2a3c22589ee8a6f002409a800d0a4e0ffc29b89ed0e4a215c2cd84af0702213a29bc40d001a2a3c00489ef13da10444de8d0f099f05cc0d1443390ea003454784b303ae066c1268009026a00cc02e876d1b02112c21944439f0a025a129c03300622672126c26104d900060048135001a2a3c01e8525049a094c21984430ed21db442b84b50a6e00044f6803300ba01046d48de5139d00063a8801d00020e142af8864886711fc0068a8f155a12042428abd1bfe282a129c00d151e002431985250a56187406c80d71b8229a41ff824f02de27bc52082d515260b04482424d826a12bc3b98757049a036406b8137155a29a41c48209149d09362578779096237cc556419b801a10cc43a411b801204d40068875151e14942938529157e036408d855107661ec4206837d08fe0f84258411b801204d40068875151e066c4db8abf01b212cc55a80470062166c39281a302e61bb456881d71b0227d423f80991d4204ec078811a83372ad40238009001a21d45478abf01b204d425989f50066066a0ebc00d10ea2a3c25980090a4a14a4129824d099e075c5628abf136e03641ff89f506fa00cc1d98ab5008e066e6c0819b0131075e0068875049a133c0048253151e12cc292852903ae2a0453f89a913ce03641ff803306fa0ecc53e80471b0212140cd8a0283af21d412684cf0c4a187435081d70acf05944d9424d8b4614942c985270a5607c42b38203040a07fc0fc8a61147229340e7824d1831159e0f885270a562a140fb81eb14b5133e00484cf069e2a12267c00d10ea2a3c2b58a81001203440188253096600f42cc85a1086629f4023801d0e4a068c0b98d8108fe12042428a831406012c6f284cf0acd15ae312861d0d4215ac0eb89f08ad70024312861d0d42094c0068875151e12cc21981d70ad62aba219c5250a520ecc219456b840a002406880310a4a14ac023801d0dda1bec5688ea102123aac00382b9148639e404a4567886e145a29bc03f0a4a14dc2af85630f9a017229bc03f0a4a149c43e87cf0ace0172258c3ad088631d4257438786b226a216cc0d701a2269a14ac26110a109e60b98175193e284a136c047008a2952129c13502662a020c8c1f10f32214209bc0d91bbd02ce4de89ed13de10442224099958a37a455a401594d20d6453f400f94260e945044009802a0024007800d02c204dc04c803d0166013c08341378c62187409b40b38962064404cc5250a5201cc0594015801a003c00a80990ad60efc2fe89c70136272429285990b4618cc293861d0d2626f42c38e59041a270c1698287057e27144e4826d05b2236204cc00901be02640a081898316069a04cc56b0019002600a800f001a270400485fd0132026e34a8fa88133287c1a68a1c8013026404d80090412149c049878f151e18c4319861d08ee3d146c682d3121d00261dd82d1151e026450c86310c3a32840048476813728bc51383af13be026c4d080d5070e06240978131143e3d145144189813228641048a1b035228bc0ff8035007a082450d80e1009214ac29480891bca00b44fd80f105be316a04dc9df0b32164c04d812f0262287c5148f450c0d026e02485290a5600f4040802d144e28bc04c8a1903fe026c06d8a1d1bca28641048a1b035203c404080dd13be27ec16f81630a6e28843848294813728bc04c8a1903fe289c1d7809b009214a4295803d010200b407886f113bd026e31885250a5218740238043144a27ec1d98f9b1f5d026651785990b26026404d871d0c0d026e5178099144e149429582111b1e073c15c82cb13be026c5148131031205940198235075e168c2c989a104ca035469481df04a6286a0c4c5a10b160bc204dc049007a168429285930a520ef4237814306fa3e5c2034099809200f431883bb151e038c04c82111b1e01ec0a18cc88133149c0498a25074a0b444d080310a4a14ac50f8099046a3ed40e98c21143a0ae450d80d313be04bc0848ad103bd026650f82050a4e024c51283a5008e149429483bb06fa0f8416889a113be1c740978a1d01a61ea200ac00f002a28c2004c9df0a4a14a41be83e1134200f40c4870f0dfa1cbc04d809901a6002450e8d511e8a287a0c4c9df009239f46f289fa81670df42d085931add0056006803d0a4e02cc1de8015031209e425c87b10c5509e60c480ed028238940d389d90c4a18c42938193031e12a4049c4230aa100560c481bf08de0bc41de85ff05a2) (q (ReplayFast.packedGroup 6 0x1804518405d80020dac7d64057801a2684000836b0155003600e80d100ae267c02a8dc10196266c0068209134a17fc4db8015135e151c0008015135e0d7c75a899d136a05e4243843b0f2d015e068801d001a37042ff89b70196266c10489a5002a26bc2a380570092379202bc0010a4a149c01d887b0a5e268a00ac4230029007630e816500020dac318847a802b149c2948d3e801f0d7c1c1400d81ae0b64006816514d9003626c800980020dac7ce4001801200740968033001e0034000846f05e20f8400a82d105b2015c02e80930e461c9403e89a703e626ba049c009001a0004237801505a2003c16c801d025a0bc41f081a302e6026c568807d020639f404980f1193a267a04dc009003a04b40068001002a0b4400782d900ba015c2ae80330a4a149c04d82611b6a093437683a5156e1a5c45785650ac2261a02ec015001a0004237805d05e1026e004801d025a0034000801505a2003c16c81a302e6015c01985270126026c25c87b10e8a36a409b820506b21bb41d28a66826f0074007800914c229f45018203074a351204dc00d002a0b4404980010012003c02b82d9003a04b4019846f05e2149c457844d0aa2026c5308a7d0406011c1d286ec81370074007800d000211bc17883e1001208141ac82ed14ce0e946a34093801e00241c389a680af002400a800f033e015c04985fb1b15024e02b8009001e365202bc009001a0004237801505a2003c16c801d025a0bc41f083bd0c4a18c40a181bf136e015c1bf807d0e46068c0b98279159e275c34b8c9f1d6a12a4262407d901e2b442214057803a003400083bd00122ad46d08f9b033500562c98599001e181c000800d002a1a647d4401580fa002400e812d0066003c0068001077a166429285930a4e18243498e590b0e018c0f8820d00ae154413680150e1a166c04983a114fe3aac5204093803a28fc7558a7c802b01f4004800f001a000423782f107c21da400a844b0742299c1ac8a7c802b0024007801480fb003c00480d901ae29a202bc009001e0034000846f05e20f8420680570ed2110400a40578b260034000846f05e216842038009003a04b401e85990e1a01f402b843680fb1c342c9800d000211bc17885a1080e002400e812d007a16646d0843900af020473b8c3c803b003c00680010012149c4f2801d0f6212e403e8fa900ad01f600680010a4e00742378551001e0bc42cc859313210076006800913da007400789e50b2616641ac89e713ee026c303401d8012003c00089e5003a27d40df805786b2279a00ec00f13ca16642d1852700ae279c130801d13c6038c2a38287137a09bc4794057801e27941ac8008803b0e94007800d0002279410182d1133a0024237804701ae0bc41f0803d028600744de804918da08444f082390f52049c6f289dc803b003400083bd028600f460789e30a8e2674237800f13ca0bc41f085990b46149c0548e7104de0a1c37d87ff0e6e01ec6a4821103522782007c00d000211bc17883bd007a16842c98057080e03bc2ff800f13ea007410281f913ce38ac4f1401d8012003c00e834f13cd00760048057001a0004007899d01a200c41de859308de0bc42d084070bfe27d407783e1007a3d1463589bd009600fc0278e7113ba27b437d81271a69003e00680010b2611bc17885a100ae101c2ff80090c66149c30e800f01a2032c4db899b012608247a289af134a1c7416989a90a8e268c15f890e801f0024096800d00020ef42c9846f05e2168402b84070bfe03bc01e800f0df61c340848e7d0572373400e8d971426012c635401d801a000400786fb0e1a01f4004812d02120ae46e6846f05e200cc2c985a100ae101c3008ab7148e07fc00e407d801a00042c9846f05e2168402b840700bb149c02e400f8b260034000846f05e2168402b84070a4e075c09b800f135e01762268550801f075c09b805d001204b400680010b2611bc17885a100ae101c2ff83e1007a39c404b807d0006001c37882531c8a003c02580f91879003e293800f012626fa129c001001a094c4e78da113a9094e29380931d6a2aca0ebc00d0002164c23782f10b42015c20385ff07c2002401e89b71ce2275c0248eb51bca066e5658e45142504de0238009025a00cc2c9800d000211bc17885a100ae101c07783e1077a00f41d2805d07861bb43788ad1000e042404b82b9133e373402589a318d63aac4d4405d8b260034000846f05e2168402b840701de0ef401e820503fe07e402e89a91c56269202ec00d0002164c23782f10b42015c20385ff07c200247388ce1046a3ed442882091385015e0b180e70a561494127800d05a200041de8009007a16642d086330c3a0b5402b805d1e8a31ac09b804b009a013c21b819b03ae28244df89fd140a1044160881283af0024006800108de0bc41f080f31cfa37bc387871302ea1cbc3a689d3138627144e58dd5063213720cdc009026e2744505816f82ea389a059c3a118a901763eb800880af003400080e7077a002401e89e900ae012c6358dc680af00244f489dd1b8e0024093800d00020b444f7846f01ce0bc41f083bd007a3d1463589bd009e05d44f683a10165000643a800d08e200040eb805704c214942958db5049e214202bc00100ba07e40eb800900ae09840eb405782de015c02981f10a4a14ac4f189a510a2) (ReplayFast.packedGroup 6 0x110e2328f2e888303247a3443b8cae32ca167c657059d10ce0c58cea880f175c671440183323cb2013c679004d0f8e32b862c86db0c9c166432180060f1410b87e88603382c42281b88167036405942d9830604940798487038236ca169cb6f069e2ed2165c003063a195c0a88bf10386040204fc5bf0ca60dec3b781c508f6000c1bd846102020f3c04f8408852f116c25c8106852b05ec0c08b3c850b05ec0bb8afa84f3018402f81a6849b2fb45458217089a16e42ea83cd19b61004073836b00022f8c62682a28483195c169421d9b62069a0f9c577142d022e63d80c3017e115404585d71d25075e0018e3e83831c1c3ad80b100160e0a0dcc17d0345066e21180be8273116c339870a820f192c23b409b854e0b941c3406d86a20d345b4406b81c634b2034c3a906d9019e32b8d64807b04e407c8e4680770c845f84039800601ec63582170d3900be00180ef17ee31ac34e40298262120c0c184af118a1e5a00cc0030096276a00bc4951a4e00a41cb40038136005c3f88003065e1fd200bc00306620cdc413400384f2000a009c17b03022cda001c01303ae000c41086a501361fbc1268825007a005c40f85a50dbe15cc40b81c1103619042dc85bb0be6172c40887db043a0a4418c82410f8a0f8c5cf40178006075c41080390006006440681d710420c3431d8017005e1eea01cc5ad059500660eb8003104218ec00b8019005f1efc3c4802e8033000c0eb88210b120a543ed4013849a000c41285d303ae208401c803b0026205c32080190f5a1b945288589060e0c343ed8ddd1dc220342dd8c128033075c00188210032207c00988170c82005c017cebf101100660eb8003002e026c3f7824d104a1b7c0e085bb0fc61f6c1488bac802f0934001882501361fbc0eb803b007a15740098817002e207c36f81c10b761f8c3ed82911ec1005e001855d0026205c12688250136005c035855f1036079c7714003849a026c034806700d601b400c83010006201444782ed005e15740098c6f080e1fac2dd83310ada211a017c24d111e00bc44282850866004a017c1d7049a224418b864314a21efc3c48ebf106d004e01d803d0a81000e00c806b00d20c0416c8003033621fc083809b0006200420387e50b760cc42b6884080070c5c321806b00da0bb40f9852d0b5a29443e087bf0f861c043a087890dce10ec2ae85870d020b2429985310d0a185432f81b907520b140988c650bfa17ec001835b0de6004c288885c8027026c0348067005e004c05e81a716062d940208271052d000e098802f000600e40178ae101ae1f2c6c0400381a23e1c0018005012a33d4750443b85da07cc18b8a510f7e1e2464d843b10d510ce035806d0336161a16cc1d705b2066c44042d98032075c44682ed00d601a4180809b100610cc16c443b8cea026c00b806b03ce1ca2219c1d70136200c20382950fcd101e04d803b046a0a440dd87e316f5006601e8df50c96093404d8069002e0064035806d03ce0bdc5198397080e10cc19b8836886701ac0eb86df0cde070455c85bb0aba00f42d284330e760cdc4174433866e1f7a203c06b0136005c0f38a33007a16940eb824d007620143fd87f10ffa1b7c2e381c10b761f621e1cb9d15ca08f45bf41d789d231840eb43b389d21b0a1c3c64519bd075e32781d6864b195c5f842f1864a0b5216cc33110850b562db86470dc21b12168c5d11dd90b2e0cd8816850b16d414242958b7615b2142c03b007a14fa13cc65713f109be02183c284a719c42b9869a8137026c126c33b105507ce0cd886683af01a401e806d08ea357423d419b807600f432985b50a85026e04d887683131484441411984762df204dc1190312292404d8ef90fa1026e034803d00da026a0c4ca4910de07cc313818909da33720c4c18910e218ec01e8069149201b40f9845b098a11d426c819b0076217443081d719061dbc42441f383e6292408c8069007a01b423c84c51dea1f420f9c19b031221c4524811900d200f403686190c72194c3e88ef519ba1314276847509b2075e42e886110aa219c22c8ca48337292401e819b09c211d20cdc06900da3c54262418982321f445248069007a01b477a84c509d211d209bc5b11925046619c882a820f041c40f82e31069041e17382ed101103c631a847a81571864313847a813718643138677098a11e2049cb4902ee2d8202bc509017d014603f80c902323d1a00ec04d009216a42ce828c802b0ecc79e4011803a017402b801101aa003451381410192274406381888023031c000836b0b420f0404980111c32139c6f840118002004402b80d30192271c00a8a6706be280402a840d084a29bc24383830eb22b4473e89e48023015c06480c70126026c00a85ff13ae013c00889bf00a227246bd89c505ba02ac0a0810681570004292803b015620ba028c47f028201440638215034e26f40b98c771a2d026e078819b1af617fc1e08601013604da0cdc0f10bfe35ec0cd813793ae273c2a389c481e317fc1e08d7b01e2066c09b41bf80020dac2978a351b260b744fe419b8bfe05041e086250c3a180434e82851a7104de00085250a4e26fc4eb89c513920b744198937106214bc3f4820f138503c61e0860101362762055c52f1385026e0a082150b260124635884d19820bdc4cb81c08127015c069800d143a))))) (q (q (q (ReplayFast.packedGroup 6 0x564159802c815b249c05688e087a30f4466545478a8e2eb2202c46f08091d7e2e282648a8f2e2c2a38ba0888f111c3af47c98eda1f22403c06500c21312215c42b1eed20167b08bac8073038401c48038af601ea400c17702f62bd23ffc6a30d8d01f603e8e608fdf0d345ac46cb8d96307a1e7c3cf0a761fba365c6cb05991ff60e1802c8e0f050471c425580861c1a122c25504891fee03c8d408fe3050c3f846ff9b421bfa3fac5930b46099a363c45d08d230c43634663848e095c2d5448b8b2a122a097c663025d1fce32189108aab0ef41be4537844232ba1c9c6af1dc617641c985548607087c181425b8a6e10da124c25b04911fc66d784c48fdf00b408083688fdb04f408e47d9808e01140208b0e8eab0ebc3e74707808e1d52097c12f0fb22c8a0f6c1f103da1c1a12fc00104be269c5318a710dc228da3f5cdad115d1fa6585818116851f9e591818115d91f9645187e5115503c631080f08fcb136c45847e388b611ea14ac29515f11f7e2ef87dd887210d41ea83968fb710545db444781ae111a3afc44701b61d7a331c12d0cc51f660948b2887270d941c942b7856e056a3e8c17715e51f3e0198dbc80a309cc028412f825e04b40928b388edf2c3456d807f0edd1bde02486f68f9b013403d47cb85be347a3e4cb5f173a0d545cb47a99756120c5a3479b8a6e2fd23ccc7990f521e6a3e2c295160d1ea606a80cf15a51e6e56c80c9160d1e6606880d901962b52331c133024e2c92223c663088e2c423cac17b02ee2baa3adc75b183d1e460e3837c8f1f2e5c3c5c34f16bd1dbe56d8b2d0a622d123b6c28f17020d5c1a98b688ed318ec053474b825a1d2a3b3c22d19020a1a3afc0cd160d1d6e1088f1e8eb3121461241ab809a06aa3aac04115ed044e07981128a7332a41c9836786ce11ea11dc23b0a71076e11d81da8e9f01fc298474d825a309c08441ab8b1600b40d58f1e8e9704c40928b3e8e93049c09a8b268e8f05dc57e474396ee0d5c5eb473d8a5e08e4468473b8c6a307a08ec0f902391ce62dc8ec08e6b393c26247338f2e33e473e472d8d5e1ac428c472b8b261684202470b96ce2d741a98b6c8e0f1c1c385820303ea2e32385c707170e07e45ca470783ee08141008b8889230ad424842d98742103c16c470397fe069c0a0869e8a633d6404a43c387862b7c298453b86e600b2187c6df0a750aa609f80ed03ad08fe187821f05522fac3df87410f821cf41c3834d047d000e02480028d171a2c0d7846a8dff16842cc84368a7300cc6df40df8a723a74706402581be064c6fc842f00491bee07483bb1c9509ee07180490286075a128c1ab04f601341df8539184209441e78e1686231a9418842b780460ada278c4f1119d1bce15486f28def038403d4237846e22cc4bd84f313050ade01082b68de70a9c48f44ff809a083403d44f189e2233227ccdf5002a04e211ec90d09e2242a11bc23709fe22aa11bc4f91d9904665738119046e08f4571411982322b72375c3870e861e6a370c23d0a5e23422c8c5970b2222520dacbfb03691b6e4ad89528d970abc0e743dd96aa35ac5e143db87b60f72360c16116bd0bde03782f68d7b073c167466785ca1984341420b8416079a236c371098211e2105c20b041a1a721e9c3d308da173e78b895088db0f4c270898309ce25841e484e9132616c422b84d90b9e30cc23644cb8efe132a2e7c879062e0c6448a82cb11a911b635e899287a71b0422d85cf115e199c1e9846d08ae138426c85a50d96190419d8eef12551b2e19d892c8d83173c45783d308da116c27384e112b225d436085a512ed1b0622b8641014d199e333866512510f4e27484e709c20f4a35fc56f0e9d173e27084e90d7e139c1e9c4570c6a116c4bc86c309b2173c3e483d30d811b0e27889808d8326044c4895e8b9f260450885cf11ea33bc41146bf8d7e18d4270833f11e233bc2708947068624aa35fc63b08b6115c27384d90cb6029c4ac46a39e7211da350c4b9115d1a560798dda8d0b037c691467d82560e8c72d4655826a1d52328c17705b6045228fc0c90a3e1102324c20f059d15c633885710c921a72323c3b508463a5a322c573123518e669888ae8c5f03446f740a7879219a426d8c32810b0214053462d8c4e332218ec31d055a1952301c57d0c050b7616e8cfa8c573754160872f0e1e102a1cac1ed03de01e401583948007000c63645f380063a322c1c0030b050f7600183dc8b97000c735453b800614ea2e3c0030f150276001809c8b7f000c66a437580060dd22dec0030b79166e0018ece8b17000c74f456d800631aa2b5c0031b09159e0018bf68ac3000c643454b800634122a4c00319e5119e00184668397000c0e54543800631f22a0c00316f114fe00187908a6f000c61c43cf80060f3a080c003020114ce0018c0e805b000c016407b800601ea298cae904722e121efc09107bd14b62a58cb089bb1abc78d44b3800618bc15a82b3044a3352146c22b1886022414644a980060c7474682ad0d66195c1658cb9064a11dc31b868b04223952087c129021d101e2dd84068167011c0594029875a00a210ec13f043901f6068807c85f71a9417d44918c6a1242238c63d0a91119632186be821b13cc086440b824a102a0cdc0e30335003e1cf800e8077195c01d444b86323df200bc3b7002d) (q (ReplayFast.packedGroup 6 0x79a23bc10108ed07363588c0c804716d40e640218a32313c28e401b8046006c01082270b7d20367b58b6090130fec6c848038c12182c2e885868b5f145c748851a879b16bc1e687b1057d1ff62e985d50a351d2e30c87fc82b3056401646c381b239b20f7c80d0d862b6a0f3c1ef03cd1d262cb89ba83df07cc0f746d39cf600522bcc5531f45152e1f484b08a931d242bc425d90121522125c24b04ba16aa250c4a1009e152a2bcc74b0da604ac59141b5836a098a25fc579177d12f625f84bd00f515e62bc8802904f0cd445247659bea154409c42f780e20bda36dc5150db5199e31f86668c0716d430146718176187a1a6c34d16c50e5e01583968a9b172416bc3810eca1e4c20c8f290a99047608e819c83c319c42bd81e105ad1ff631384788f07078c2bd8bbe8cff18ec33f41d9907a07643c14399982e0e623f7c52106210f7e1b283de8fd316d47aa469f8c521a7a3d2cbcf16a6120c5ea47a394a21aec2d988d08623190c188479184563cd2395cc590f7d1c2e2eb82991da50d561aa870a8db71b6c5ea44059ae216e420246ff8cae307c314869c86cf135c3d8836686ab0d545d9835917351b4e3a4874b16551b0e40680c916191ade000836b0e551ab668f8e7d066e20d438446a7867a0ccc19c88de8427084c0ea4691835a3e322f6cc7b0bf217b474544ff889a17547188d9a877f0efc27f435586ae0d545c9417d82fa1fa2344c6910d1218da34dc5970b3e181a041c0830fde2d82340c35106962e722e2cbd506ae2eaa073c0e70cc60212087c2db021d11ce0808473005914ee70b868089f713ec4bd88b309fa25ba29ac5ad0c8214d2245c0f31e8510262e2848b188e102411382230a751a0600a88508ccb0eec1da83688c3716cc42244f58c7a1a02039c87500e616dc35644f188ba11da039c07302aa13340a58072899b13341998335116513367858950898f0c3478244ad85ea211a254cbfd035a0a0c11944458b061a6a192c0771a2908f6111802c820f080c62a40a388ba041a041c349068e2d5a039c0a300e608f4417808317a108f603980a3047a11144178324888b13c418c88fe847b01cc11e86db0a2a0c961a58b72847b028c2dd84b31969020e0a4823680e701cc7d280a302920d043f24073814601cc36d824d095a1b8a039c0a300e6020c05180730dc619ec1f084c716da2f343d18bc90c020d445cd4083849a14545ea407381460c9435b84451f4a01cc0418317047a24144858c79121911160518cbf1e1a33242b08c22864b028c4bc8981132611643618665088a257c1e484a900e73c34664815108ea1504192845f020201cc3c844a9895213344b644a98b7612cc676444592f2264c33286c31302116405184f51e1a195c2228cb909521b8c0b8882f02922dd44588d0f1ad6209a27acefb12da0f2c266c4cd09e9131e28a84ad8c9612a63598e950ac211da222c2ad0952358c1bccd771a15020e664863508c2117c0b88f1f01061ff2051c889095a028c222861b0d4e25144a889470dfe199422c84c717be19043dc894919e2358c49f40a3888a0de419a80a310b10de67d280a3999211d40b8863506f2028c60f875b05ea01ea256c4ad0d4e25144a8894f11fa251c37f866508b21b4a353c3351e2d12b6222861b0d4e12b44a28951129e23f44a388590cca11643218d631292148452887bf0de61e92256c4ad066a24547d28d63131608fc46a8efd1e11186e184882b0c3625144a8894f128e3d9c18c8641118602744a4482b8c3621844a7461b861a12b619a8992888b1b8c4328bcf0dc622bc30d8bd50a2a103428c817316de04d45e98867128a216441584ad088a11345e548678dc6186c5ea8519065e05cc5998d1f032e2d4a30dc6db081a186c5b74865915e1e3c31d830d10c225144a88f67128d218618c830d118632fc42c485d9c4e2cca30dc61b0dff360c4a8461b826a186c58f86ff16a6120c19a897a8c37032c0dc8721107e186a3c7c78f129d21565848181168117a62f488548b3b16ec61f44378b2a167430442bf8baa113421b8a8a84730afc11c88ba90b7241c4b1408b81c6022a42cc82b127d21562fa85aa90a717442bb855690a3175421e481b878a0f0430543bd877a206a427c00107560e7c55a484d85ce247a01cc0390006182221bce8b086d0a762e98f0085370a6c14e807a90930a7c150807a908f0bcc03d48458b5a2342421c99510f9210662e82768073012401c48378282318a41ac83f088120ce3cb81c10e35044639087230e2a203c68d81108307060c413c8271641141628287e4896718cc25941b9819606e2180c0d906011fa609687e88b8f139c2e344078046101a404c157101111b622f846c8ca3049c32846ff832a3d5a21cc6ff0871044e09281129063117c7b44749825a1d2206fc21301bd110e1ea8442805f0f0401741cb8c6a072a3f4c0d11dcd004e0098af102ee2c023a3c7e902f61d1a3c7c32f126501b6036878e872b154c1ca44398b42166421c40ab9c2a0d8405544f189e22352417c14902aa1462415c94709b6253a0eac6cb03a920a60718ca2904f05f40bc8afe904b033c06d8b129047034404b4183968a2dd40c18b0c9043059c3e4481f87ea05c240dc3c10805205e7b68b6e9027005470b8436902305dc5a3480d8196034456b47cb968e2e2c3e58b2e9013) (ReplayFast.packedGroup 6 0xcac2d0814d044a0c8c6768d770c4218a431a803f005a03c40b680391092130c624847901d63b5c2f5815882db0be478c85010dc62f0c1a38bd481e318846bb829f0b7608942d787fd0bfa05b476b80f11afa2fe2207c40f16362ef42088bba881f168c58b840f1631168e20987da89ff13fc5a645a1864635dc1128323014a171c5c1459d8e4212bc02a81a28b330f1403d82191e7d0e6656383988b270c6c1c3458380962fba2b6cc9d1dd514ee07e81208a5f116c3278276818b15bc3948d791cf50236657808d018914ae339864b08b60412294c28312d1149e2f5813289c716cc35d423d829e138c113823c8a4b04ac0798d2089ff12142418bba89d317543ee44df8cae3b2a26ec5bb02d90b3e76f8f8d1aea0b3a0d7c70b047231ec30f40eb99da03ac2dd8225064633b403081af17f10236046813289af116c77941d38f22074a259c0e3191107361d1883a800300040e6448d80021b3a00dc001003511b600085e6879b00041e6402180020082125c0010495039e00080e688d70004344443d800217b215fc001057d10ee0008662887300042f4442b8002167220ec0011ae50e660008e2e848b000412242d5800210aa15bc0011a9d09260008248853700043b3428d80021a2a128c00104a10216000808484f300042e6408b8002022a13bc00109b909b60008e8884c700042df426180022f8a12fc001189909660008ea2849f000478342438002302a11cc0011d91085e0008eb68413000474a41f9800210ea0f3c0010839077e000827683a700043c341cf80022a4207ec00101f9072e000846a837f000469741ab80021e9a0c8c0010f3d05d6000848c82db000460941598002306a099c0010b550416000863681ff0ddc0e740eb8c52261204ccd7702b101960d586aa80c71ed400080e110810186310869e80bf0e6c1cc405d89fe182a026caab0a750036273800c80833d2c0f3403f8b7612ca01cc64b08d900de2ee8782805f090c34840118bae0a32006c2b10395002607f82b6800300242748001002218c4312800d005e019469c8f79006e09e428886e2806f18c400086250022003401780651a723de4031805f009e01342cc859309ce00dc22a850f0c0a240438e843c806f00e4000401189d2000401b802f00c2017c032800d098a139c008803f01d6115201fc001005e018403185990b26181c6ba8167042d004623f802f00c6013c427804b0022017c0248065007211542068a31142a276455b89f702ea20ca01cc02f00c6137a006c00d000100de017804f009618943188f79100e096442f400d805e018c027804b0a4a149c082885f10560262000c4e9001a0004020803902da17cc01f871d006e074a01fc02f09ca14fa01cc133001b13a400685a30c6614942c9804104ca00e401f825f1e3e168439e4039801a168c2c9804104ca000431985250a563dc478f805d0bf61cfc2d0803880bb003431985a30b260104132852b0a4a3dc478f802f0c1206fa020c16b000100360b6800189d205940b38041026617cc000800d0e3a00de30086b703210036020802f042a395402e40018266074c0998001006e28c44fb8acf1372003409683ab049e37347da82b9046a34a40ef826114b9074e38e824e8083168c29285930082059c0b28265007e20ba0dfc5a30b26098c5448f9311790646017800106d618cc29282cf0fea0c2c0df8fab10b629e2099c02f1f6e0172094c0ef078215b201fc6330a4a14ac01f81d28083059c02e802f0a4a149c1e28e131bcd00fe41a8c1e805f00240b0802e807318cc60f8ddd0d6e00041b58a6313d228ec4d58fab047229e2017c209107a00bc02e80390d2601040268133009e213c0008037007e012c00881290dda2b440c841bf800228ec2978a948323013c026804b0c661494293871d0482372c4058819103a06fc6168a85152a1a544fa4133826608140fc8a4c82672a140fb8a5a808320f401c860104120b5402e80390d2600041b58a45005e20f41048df50982130c2f985270a52135c020871d1b9618cc120884905360c2c51089e90322003409987ce842f1f5c50f8347144100e601782090c66307c41e8dcd005e00e41048dcb102900e6017820915620174261883d1b9a189430e802f0d3a085c2ff805d078a08242c986c50b32160c01c88490536031c21c8f911ec636e41368dcb0be60c2c51089e914f228ec09981fd0f9d16862f9830a887b00041b585250a4e23dc421424f8fea1b82017c209107a18cc292852b108a3c7c127817109ce20f4104821500ba050c34b86250b32168430e8847078203bc01780031e82172c21e84ed0b26187436284e10a4a25ac43988631986212a423c05d0d321a5c26f46e18002149454c8acf13721b845234845907a01740a18c98907b017441e82090d2e379a41ec209107a28c2136c001073e0e9c556420982ce0022099c12d0266279a020c041041209b2417c25f0e7a0d5c3fa80010a4a20ba39ec0010a4a26ac51d873d152920f653a8357153120d6000836b0b2614ac1088cd2861722e4463830a8083011c02089ce905f286451089a10dc228ba415c8af10d2157c43646098b32164c304860480c701940318930825320ac50f812913f520ae0938133140518267dc86088e5b117465b84f08d9f174c74586088bcf179c36740218e5a00820f3c5970362))) (q (ReplayFast.packedGroup 6 0x45402f8b13008e00a438f877d002e2e940368b470c8e19f45d0404780521c7c3be871b002e2e9400f8b5f00da2d1c0938043012a011c02d84ae805301b45a38173005102be0368b4702e61c5c014871700da2d1c07582df171602bc3918017174a007c5af812700be2c4c0b98a77090612145d58ba1085e36dc13f8281021e045624f8ba2821f06fc32340eb802e2e9400f8b5f00da2d1c093805f162605cc0f48114815f007c5af8ae501a21c8c0368b47024e133a00bc05f1626005c0548ba30006050c5cb801f0f1502a60368b47165e03cc00f8b5f01b205cc6f74097890220ea036c05f032a2c4a02fcb2f00da017a03cc0cb02ce058c5d48ae500fe38740be8b9f081a105415d8ba080db1c8c4078721107e01e45a3814b0292007c5af80cb02e61a040b3816317522b9403f8441012e0cc403683e109ee216202fc01f16be04b403c8b47032e017a03cc01f16be02a40b9810b024e0674340816702c62cbc0758ba915ca2e8c73986f9093d01b600f80170f1a01b202fc1b91755014639081b8809f0ee42bc8553072d007e00f818d175500a63cb8b2e803f2cbc0c58b1300522e8c2098825003e2e940a0803d168e005c0b9812501e60b645d0804f076e172c72f8ae51c6e1c143868719021e2e5c72882f68053062c589801f174a050401e8b47002e03b41e087cd00f62e2c1418273015d007e0d2818b162600f45a38483095613b400b8b2f01e600a45d180ed037a01ec3e6858317160a0c13987f6802f005c00f8ae502ba058c17087c8803f007c5a3817300a2062c58986ad165d01460b98b5f01a2389c597404787f60ffc5d186c3173d011602381f118aa0e8c1cf8ba5006b11bc5cf401f802e0b8401e806c802f2e5c0288b5f003e2e8c06c8219002e06a41088b7f006a01c403c80750a662e2c02281f102e6012c62a8727093d007e5cb8219002e06a40288b5f04222dfc01a807100f201d42998b8b008a07c400f8b9f100a07746c8880907c20ff42e181f30bae36dc58980cb049234fc02f835d08fe0dbc32a8753174a1bb424a8127168d09265d68ba10a8e0d7c2b48ebb06dd07765cb801700e22a2c2ea8d991a55007e37d85d5003d06a65d683af07560e945d18b9f17421bec1b0805c802f2e5c0288b5f15ca03441088b7f006a01c403c80750a662e2c0d4804504322eb40f88173002e2c4c0ee8b4704922e94160804b04950b061d783ab074a2e8c5cf8ba108460aee1b084951c51092e0688b8b008a3992124c135076239920eec17303b907a6241819917550776085807100f201d429987ca802f03445c58045175a01fc1398e090e0a1cdc6a981dd05be15142a38b47002e2e9409a8f3680a301c403c80750a662e2c1088173031605740af8b1315ca0f0c02841d7807a2d1c0798b2e837b2cbc1ce83c107760ed45d28b9f174204c41af8415090234720b6cd251ce504ee0ae8ae4824703a40798def01a22b9408dc1630d01044620f8ca881eb2e940748bab01ea2d1c2418525165d03d659780f9033e025462480f5162604445728dd11a1e058c64a8c8d1e410446074809517522e9407a8b13026a034403e83e107d62e8c2598c8d1e921f9207ac475174a2eac09a80e9019606e46f78721000e20fc18080b11746103420a83bb0df62e845728ca906c201f422d83e1198d02565d2813501d22cbc07a8b130196389c6f78095168e001c5d1819706022eaa07ac199032a2eac078cb470906149204ac149012a2cbc0b18b9d028e03a43a682b905822dfc60886c9061102565d48ba5026a03a457280d103461c84391883f101e03c404a8bab01ea2c4c03f8e371ce23874206841507c22e7c5d080151e4e154204acae501e22e9409a80e9175203440d18723101e1c8438a883f032e3ad45a38b13012a01fc71b8b971c3a10343288b9f08fe12146548ba0812b2b945d2813501d203440d1872315a2025415c86570222065c5a3840b165d04460788ba5026a03a45d480d103461c8c4078721107e2eac07a8b1300fe147c71b8e711c123874135840d082a0f845c58b9f174235841ca86d281eb1c9442b8195168e19f42418ba102220f8432340f1974a04d40748ba901a2068c391880f17460eb4739883b162606640ca87a8812b0b845d2813501d22ea457280d103461c8c568880f0e4220fc0a48a7301e20c1c5978ea1021201f4713800701ea0fbc1f283ed168e02543758197032a2eac589817d1c12105c69d8b8b06060bf44c2894881e305245ce8e05061103ae0748eb516261a040b186ad15c903a6408811b033e01b205fc3a907462e7c5d0836116b5021606380d9017e10945d1404b825a2cba00fca7701d20fe41dd80851e66007c1ea8e0d02c634ca00fca7701d20fe41dd8085081a08d411c824b049210ac5ce8b7f0446012c00a837d17420d7400f807502462cbc16081090e121c3c3ab872f1baa2e2c0f48545070a0e8c5d2814102861f2200fc3f907760df400f8b9d14ee03a40428f33046a3a941df81d703e22e2c5cb81a9057606f4397870f1d562cba025ca7701d20fe41dd80850856088c1248b7f04962e7411c8f33046a3c9c2bf8fa3171603ac45f804b168e18ac59740eb94ee03a41fc83bb010a057453b824916fe092c5ce8235165e18ac5a3813b0f91021604285b51d79006e2dd801a807305240a881550b76) (q (ReplayFast.packedGroup 6 0x15aa05dc01d0acd02e600e8560816f0074233400d803a0032058c01d0a8502be00e853e80f70074080402d803a00b203ac01d00f5010600e804100ea1b440fc856119b101d62e984a709ce010433b86df0c5a1fec3268cb880830ab435780410cee073a020ca49185e05240aa85b90d5e145c1e882bf04f20c7c3578209045e01045f683b90ba6098454585b900ea19d41e681650f4101d615686570d5e31fc03a82ce8153174c09940a797b63dd45ec409b8b8a2dd2045c14901130d04011401d803a0d04045801d90f20074044409585fe307a00ec01d105a0cdc3fc401d803a1644127408b8046052419a8838811320e4197882c810b3c3c5ea402799d20f145f9820d0cf2176c774845b0aea04f403d8085086a02dc05c8026810b116c2ba813d19d219e42ed8ee9078a2fcc106845100f501fe338806880eb15bc771406997d201f419781491186144c03e8149010a01a472182e700fe177c18c844b066e1f0c37386d91dee0d6c0cf88e50176047403b807509d2180411440858292253a03fc08900fe0524042894e811301f419780890522144c0a48d31051e144c70086191dee01f42ef88af12960b9c31d844b0f7e1e2475f8c9b0aba23944a480bb051235fc29e822d095102260a488c3010b0cbc03e407f8dba144c6c386190b6e0eca03ecbe9126601f447085131a6222bc05d861f189601fc31d8929124a23040a5858912561ee426d84590792132a03fc07d1dea238203ec14900f30cc448f406d8abe326c17083e280d3144c31c405d8cae162c082404b925e1164291831080931fec72a40458ba6090a01cc4e71df500d63e28177052900c605d850f02ae35dc04c838d0f3500a652488ae80472274011832f113d008e014889900460cac45881550faa16843f288a3044a0c8c45580390b763c8c62881650c860c5c5988b6b1732035c6f780f7014d008e0148899112622740118c57115e0c54458844b0f7e1d0404d87e91159008e449889d004622a43368155115611640148899062a1aa417888b10c8600c46b1860d115900c645886431156029c45140238c9619ec01488991126227417182a702a205540a686b30faa14ac35082b300620bc401188b10fca1194456403189ce11ca011c653005a0ddc0114029995a0c7c1568f1f19721d6c0a8814d0faa00a40e38101005a0ddc2d28e55199d00a618f82ad06f1005e0148b5f007a2d1c0188017030a2eaa00bc045175201240148b5f007a2d1c00b8e7502be05745978ae5024a040c38786fd006a2c4c03f80c902da39c42988e1d17460f8411a83c3173e3564251832501be07541bb805c806b00a45af8017165e012401a8ba1007a2d1c71e8ba507461d62024c02903ae2d7a01ac02916be01140eb802916be04ec5d4802916be1a145898b2f00522d7c01e8b47024a040c0b6870f17461bf407683b5083e3aa4738403180522d7c01e8b4700622e9409581d7165e012c5d58069090a2e840228ba902ba1a145728049006901a6597802916be00c45d2803d0a4a2d1a025cb2f00622e940148b5f007a03c2024c02916be03b401e8b4708fe12145d083b5083e04442148df0806300c45d4804580521b0201acba302da2c4a018c02916be050400b80311ab22e8a018c0170faa00a45af8141007a2d1c0188b97006a2e7402280e5165e0af416e889917160b342cc8c1f17fa081c5ee86290b96155a022cb9d087e136400b8ae507d6228c6a18c350ebe22c4449831b06262264629889e806b00a40af8b5e806300a45af803d168e005c01881691c7a2b9459781d7162604940b64031887e005c0148b5f0062228c1f58ae501ca2ffa018cb9d002e1f5426c802916be050401e8b4714ee05741de84031a8630543af88b1165e224c189873507860c6c44f8699051a22640a6815106e900a60cf811b006a3e9c5d48029174a2cbc0188ba302362b94068804b01d211bc5cf83e900f900d659780311746046c57280d1009603a40b38ba907d601f2018c029174a01a459783c102362b940688031002e012c074819f006a2c4c024808901c63ad40cd8bab174201b45a380f3090e36ac38d804500f6050c410406d802e00a469b8ba4806b01a408d8ae500522e9400b80e900da2d1c70f874501f2352c5d5847f1742105471b87050ea2003c01a406d82362b9459780d102dd01a6597811b15ca034400b804b01d2068c391880f175200a45d283c1033e29dc0b88123168e387c3a28bab00f22c4c03e8f4901160f84282405f81b2389a003c721107e02c40038dee80531a04597805f115e058c57280d101d200a47138b468053058c57280d1006200a400b804b01d21f4c03e874d02ce2ea41f58ba3017e20ec732847f05de35ac5cb405f8052005c034805f01962c4c040808480d32b94068805f895603a400b8a7702ce2cbc7138b471a760a5c3258398808f153c2168d3c805312ac07a81670d01007e38f87150efa167200bc173003e2d7c02f8b1300da2d1c00b8ba500522b9406880a91746066404a8bab0906011c32383f5173e0ea441d4047802e2e940368b4700be2c4c0cc8bab0906007c5af802915ca03440b981cd174100a601480a9174500a602f8b13005211fc00b8ba500da2d1c2418bab090a2e846f68b9f015e1d4c3238e6907c20d740344029803e2d7c0368b47024e05cc01487150e42) (ReplayFast.packedGroup 6 0x145a9873316de00145a9881702f23ad45ea4007800e00640768706803300145a98b3316de0b4c0948049002e1a645eb81b107562f141d28018800f001c0b28ae917aa00145a98b3301e605845b781790c5d001e5ea800516a6001c5e384870079001e00383c1028234e407680750c9602ac29c8367084207840b380370415001e599800516a62dbc0bc8e270196001a01ecbd5166600145a9803d16de05e4399403d97aa0f04599800516a634e439981731e0612cc64687bd046d00660888bc6801f03640658bcb163e10940ef400b82222f12003cb1f0846077a002c019166600f45b7800f179e04d404b800517aa002c58f8085000e06e2005c00b03d10066007803d16de036406880cb17962ba458f806b07f20142007c7ed0017003c5e2800b179600f45b78059179e04d406c809708fe12c41f38bd302ca0062005c059179e00f45b7813508fe00145ea800f178a0ea425788570e4a002c5e380810c8e06e458f408180320164007805187f611d200cc03d16de01645e7813508fe003c5e283a9095e1dcc41f877500162f1c04b8ae901a2388c5e9854b1796006427386468033025c01e8005163e021471b400f807a2dbc02c8bcf08fe025c00783e100322f2c1fc881e803304d406c84b0801f002c5e3849d007a2dbc02c8bcf026a11fc54d80150ca603f40078bcb075a12bc42b8725007a2dbc09a849f02e63274169400f80162f1c1b080150ca600f45b78059179e04d40028bd50c8e2c7c028800517aa00f45b7808500462c7c065800b178e127423f8097107e1e0405a850304d61b3409d8968801700f45b78059179e04d4002847f012e0dfc1d184af0ee61dd43ab880f001e0e0c5e2800b010e2f2c0408019027222ba040cb6f07c20fe44118ae88033021c5e5847f00b22f3c1d18097007a2dbc09a84af0ee61d5c1c1835d001e2f141c48779003237cc06b80d101962e745748209163d00660f88563010200645eb80171c1a07ec5c2408788fe025c02c8bcf074600f45b78135095e1de43ae80d90891016601e8b6f018204f424a84b701762f2c23f8bc700b200f45b780d901f6021c34040fb812e00f45b7800517aa2c7c04281c10e4e06e2043c03d16de2f1c04b86f7042a083c5da8087170902ee01e8b6f01f602ec06b80d10196077c5ce8ae9163e113410440fb807a03045b740bb892a2f1c23f812d027a02ea02cc495178e125c09e847f1536015402c83a1073e2f2c5e281cb01f602ec48b412d807a2dbc002812d17a902ee0b98097007a2dbc0d187210e4e20fc0ca8b1f038202d41d2827117ae02ec5ce4097812e07442068005029630bc36d41d19882025e01e8b6f000a2f5404b812d82fe008a04bc40d000a116c09680970b1a3bcc3b28551199e0be43f58bb4812f045c0b9847f007a2dbc0968bcf012e07445e5409782e6103401e8b6f000a2f540ef809710762f1c1d881f31a7e2f5c2a980bb032a0524294412d825a065458f41e39256251c1a1898283bf2a6c06b80d101962e745748b1f00d636dc1f983fd03bd074606c83ad1075063e2378bc4825b00145ea840d082a3dec5e340dd92022e72002c03d000903060968b32817b0d6400b4005800a37fc1694081976a07f40e88b84800b02f4249849b178e2dbc0408bb516662f3c1d18b6f026a11fc00240bd89262f3c24d8bc707462dbc23f808103c6327a040c0d901a2032c5e58ae91b4a2c7a035c08101ba079c05e80c100d605cc2128bc717aa08340c78b3316a6121c399420d84121ecc06e808103ce03040358bc7017a05cc00b8b6f01ae10945ea84271e66025c5e7827b0ed9025e1d1809683cf1ecc2dd87b304422a6c0f38d8901ba3caa104c7b31536091c12b81e7053236da0e8cbb5153607dc1008205171e2e740e88bd6840f05845e941d183a2397412841f387460ea45e38361178904061d783ad17ae04045e741238286048c26241cf892e073a07fc02b01fd06c610180d704dd04261b08e5707ee37dc2a981b118ce04ca002c033095e30943ba8779000a2b4462a82eb021107a60ca8c4083c705cc41d4019877603bc00c41cd86820ce449a41578bbe098204cc157013106fe29d87451a7500260df80090dba253a0dfc1cd128a3bd40df41d788c6054c00e41cd83c622bc0e6894703ae320c277807f1285078e36f800883bb3d3c4a340098bc2002433786d4801300247a4894e80131ad40e68947115e07744a789430c763d3c00441dd915e253c4a3807f0012075e31d8cbd0045002600481d7188a253a004c9450dae3bd40eb894f0652002429741d7915e1ad41f0863b128a3bd436b827d10b2251c0118943190a1ee43bf84c883ab17242c7821b05ad07360a581bf80460ce448f41bd8c7635a42c441a984463b620cfc5db071d06761928d58833717442bb81e319a1009e1c8802680bb167c2cb80e30355007600e805c806300740184199803a16820cbc01d0479026600e809882530074094417d803a0aa20b7c01d04b505a600e847682cf007425f413b803a0972095c01d0979049e00e8444824700742564073803a01ca08ec01d0811046e00e8848822b00741e7410f803a0b2a01fc01d007d027e00e809e8203007419040f9803a0f6a07ac01d061d03c600e8262813b007404e40eb803a166a074c01d0b15037e00e8e028193007413440bf803a)))) (q (q (ReplayFast.packedGroup 6 0x2d3c2408b4a80eb0d8c016407181060d2c1a88b90809b05ec3e8404399ae1dc4086403b82861a6472940378bae0212017c5e50bde04ca001c003005e1d24611402f855a3c7c60f8097000632b46118ed11dbe167c017860305fd000e15686b3000600ec01b804d029202cc02185f901de025c21e80af03a6307c1708d6b01220ae4039802109a20fc40c1823707ba2cd41e98ccf09d63b5c20d80a6808702cc0a4804d006e00ec00180710f9235ac15c854900e6001400b816506ae1d0c5b88b2d168a2b6c10183b10086034c11d4071809a02cc0a480370076000c2f880670f920ae40398005002e0d5c5968b0d1ad62d14205870f0dfa01c40b28ada80e303340ed40678d6631ec071825f00a5013605480378162013461182310b5235dc65686d10bea17ec1568c950cea189c020803b00ea000c0a4803700ce3ab43d88cce80cf0c94038802d00ce0252038c66508aa01c404c84de809b052415680b10ba6010403a8003183e1394026831d09ba385c3a5404d80ea02c41568c1f1daa3c7c64a86750c4e00ec76d804d1d72308c6bb85a904623dfc72c83690155013603a80b1055a307c2728ed5192a20a401d86750ba60104001845507b20ab460f8f1f042205343a5804d01fe071c01640b380ea0ab47b740b1855a195c35981050172308a01dc2ad0cae021c01d8c2280cf019c1088c1e815f0ab407780970f21026607f8cd28077314c03a80991aea165c2cf82ff04321814108803b0dc502660548c23015e0ab432b80b1046208bc05b822b044a01d404c8c53022e19e42d4806f0cae04fc6e48edb1efe396422183690932244a057c2ad0cae308c0588679046208bc05b822b044a16a4054806f00ea314c09f8dc91db63dfc72c8155029a00b422183690932140404d40a980ea3c44371407580ea0bd4629407580ea0bcc6294075855a1acc29580030cae02a4077860100ea049c1dd874a815302bc6988003055a1acc62981491ab201cc1e9846b083a02a2057c2ad016a01d41dd844f0b4a02cc2698ed1060a32b4151822f015e1af205ac45101de02cc26980af18a502ce5248514815f0ab4359846b083a3dfc1824003855a307c09480030d321a5c054cf7f1845000e1e082ad183e050c78f821100ea114407680030292195c3598e1b098a041423f8175039e021c05440ab829a00b2054c2ad183e3c7c10882b9185205542808183166a13ac5aa4097842a1922043c45b04ed00360a9866f0322174c2dc800d00010216116829b042e0a22040cba717a20d4c5e0406b82ba0894791405f9e2632d202ec6af0151016e2dd82668003053c0aa81b300010166196830b000901562ad8d0d0ab1014e06185d50355014635881d6809f042c27f402588a6009200fc0a5003d00662188018808f18f43d7403d8d6a0c22015c02b033d00de2d3805c804f009c6894033844606d2012c0e50809007e273811c8033038416a400f8d9615f437f400b8982130c03a40078c4225f2002c00516a62ccc09280f3000e2f3c005801916de003c5ea87a51c2205e400f4019800e2f3c0028b5300321e942428bc700662c7c0c98e67004900ce0038bcf000a2d4c00c8485178e1e9423f800b00aa014c5998125019e03345e58b9d076a3ae405785ff0a8a1cc45eb8f1d0e2100960058a9b15d203540698bcb087a2e72005c00b0033001c5e7800516a62ccc07981251536309408183ad07520ec41d1870917962f145eb8bc70e2a044c08482df171d002e0038bcf000a2d4c59980f3024a010c23f87a5090a2f1c081870f0032381c6f5800b179500660028b53166603cc09281030e261df40038bcf090a2f1c3d2847f1536016c25a801916de00cc68f8025176a3c7410081f707722e745c78429009e09d4236402582e607c40128bd704060372012c13f000a2d4c59980f3024a05f41dc8bcb004a037c01e40338cf607c41748cc1176900660028b53166603cc0288dee800f2ccc0028b53000e2f2c01b803317aa011c5b7818b163e033c16c8bc7076e05040b980f3024a040c68f87350e1e0b6c00c8bb4808f05cc02f403780662f540028b53006e2dbc0bc8022806f38f401980051e06008a019c007179600145a98b3301e6049401b80330866057401ecb1f15d205b41034033806e001c5e5800516a62ccc079812500662dbc01e8173102e3abc6488017085e040c5e3870f016607d40fd8b8f1ac22e1201ec00717962dbc06c8058806f00f40408037007a0204023806a8103011c7268b1f031a2ccc0028b53106e375c00b80e505261d3c574406b96de0166002885d16a50146002817716a500f60238007179600145a98b3301e60494021803d0de20e741d083a7178e2f142478ded1a72205c6f78b6e808f001c5e580d900b22dba01ec007179600145a98b3301e60494021805100b2011c01e86f0808f0164003800516a62ccc07981250086011c3784059800e2f2c06380cf1bae064c58f4047898212e40a08bcb074204041d783a7178e2f5c5e2804719521ec401286990af615c42a9828701be350c40940518cf6001c5e58b33000a2d4c0218b6f01b2122c71383a1074e205c3508bc71bda2f1201ec3a7031d00de0028b5302ee2dba00cc00516a62ccc0928033008602bc34c801717ae036c1d78106800f0064003847f000a2d4c5998e350e650066003847f1666) (q (ReplayFast.packedGroup 6 0x554021806d029a1acc090802501be014c7618dd7034e01ac03b86010bfa00ec3ef815d0e52358402d403b87260e6c027840f018500160078225064616ec0aa85d302920534002805f004b1acc28b8d7701e100161918005004a026404d800f044a0c8c17c87eb0292008c2dd805d02aa01b40cc84ed1bf6143430f83df000602b458a8137012a0cf447440258292008c0aa83391255003e0a4808901560524011833901750026305868f0ae61614719803b086e1d2440d8dd7019200940b0836700da3cec0078213001234c428b815500b1002628e84fb0d8e0464004808081c305cc27d851d01af0a1442a401f89ce02943af801f0446089c6a1816902e205146ad40b990022c1459d40b1830a05fc0c38aee8157000c19180d681430bb43a08789058618545f040658036019204fc1970485026e31d87f281231284252838d0a35020e159808280d70c8c0354065864e019203ac1ef0edd01c6357848c80c7139c04f40278ca60dec013403d9916056a018c66f0cee1fea00cc01900c5002600480b0804f139c3f1400580060012004c0271195001e01183391181000e18b8071000e24140018008800f0024003800380ea000a013c4db119d001e2d8800700ea01c40138009062e0c1c488803d122a243432d860f067e0d04485890911b600c4011407580ea032c04880750012010c0038027063207e422b88af0ed2233a048c07500e20c64465407580e20c5c03a8905000e00240218f1909da0c5c488863b004e01c401e8c850f721dfc3f0890c80eb0024021810f03f101c60048071008200240388003800e0c1c063800280e300240cc80ca807b241426d890c800f001c5248009063200f44608337067633dc45b403d800e32b4004400780120524065803d00120c1c112806d000e375c5ff806b004317f47758cec800f002401e80070d2e0c1c112806d00e20a7c0054007801216ec0a68225007a29243598307004201cc676815102ca0acc0038075015500860048027149200f4010814d044a1acc67681510566340c2b68491005a0d940174021844a16ec35980210a3600fc295403d860e032c0048a49007a026c112806d0016024204dc29f1a9a1f22048c151044a05343598091053e33b41598ac1005a11b41b180068123089401e8f2302ca021614b807280db0a84050403d80d6240441b806119d9009e0aa8009861a00f432b84c7013a01b400486b108ba138423d86a31abe08e445240178cae1a8c272873a80130c344a3806d061a005c273893f0c2200241e984d9007a131c04e8085012213b44a184f9129222bc013894b0a5a247a048c47f098e16ec036830d09ce24fc308803d013a00241838c370676317c19f894b11ca0e2c1108ce50532066c322816b018e200c04d8e9908f90216263830d002e139c036803d013a024200bc06d007a131c04e830d060e005c04280918676248405c891c810b3bf44134017807a0024263865708b6331414b86a30976031c08d8349002d01b6004830d12a1002618c830d118601b401185bb0ba61abc01e8307010a0022032c45f08c2019403d4085814a139c0428cc91ee620dc6ad86e880db00a4186806d127e16e42e986af007a195c18c83070cf6230c05284e7010a11ec7b983731ede09640744085814a06a412c807a80db0c3407080e5061a024401e84db00da195c45786df1ea2094c377891f1286252c0ec894480db0f8401e865706320c34461809d00da251428880ec80db0c3401e8319118602744a485210c7619a43df87890f7219ec32b83070d4a116432f86f5054a051c036808500f6301c4a540ed89ae005456640e5861a12ac07080e50c7619a43df878919ae247a072c30d01c222bc36f8f5101ea1bbc4a1894903922512070c14b128d037e0218cdc818b194c06240db869e0d32056c601033a01c2023c2b1055e03a41b081148087039402184ab0c52037c19c833d11c1010e05680e500860ce4060404381b60394279866f115e19d432c863b1906010c497892501da19fc023855d01c103b606d866f115e03942798c830c76010c4928675125e116432c87ad0f561b943b5844b091223041c08157124d02b633a80ad02aa25fa056c0ad01ca0ce41eb892a815b148c072866f115e036c32c80e7018224ac493863b09fa0e0423885c9125a329c2e989250b620f1c07680ad11c210643b187610f120bec34188c1063a1faa076c0db0c5208ac64a854d060e1f043dd40e7867203960a4802281c70304497892b124e23042d985c1089503863e3892c81bf33bc69d40dd866e23ba06dc1490cee24a406cc339004502e636684cd127e02e43208f4d0d9a052c0f140d7818e001206ac1550199034e252816f0a2d03462cb859f01ce1a6a053c6a50cd5026604c80a6819f02643c740cd81320c22065c0991e19031e04c86e2818702644b340c1813224ca05dc099127902e604c894e816f02644bc40b5813223d2059c099065902c604c88d281070ad4016405981320162038c083069e01c2057c091127d02ae293826480130ccc353833900122462054c13d056d029e3c286e280a3141c02840578a16015a04ccbe901320cd462b8de10133315c2e740978fd601360268b3903022c0a01bc43d18e600dc7314095976210445d7409180122392028c67708d20142042c2af0386137a027c04f169a) (ReplayFast.packedGroup 6 0xcbc4704023803e0ccc011401f803e005c31f82b90cf6009c00280cd11ca247c05782990442018c0528f25129206dc3958a50804f007c017891f004e02ba017c29d005b008c19c8006804f0a9c1728661002e1a9431f82b90196009c30d86bb0f7e1d043c482c3058a3b1c33381ff02620ec461284af01ee1dec05381891955007e00f829d00460d14003401f866e247a00bc0b701820cdc05a8ef501b1004e2738a490cae0c9c052801f002e004c0b8402b8b6216b42d98011125a018c460401d8cea194c016401b8cea01a403f802b0035003622f807b03ca003200dc6af0036019400e402d8ade1afc6548e80802b07744a2400f802a0302005c1cd004500260028a4902920894191806d000a008c67686210c5200fc28d800f001632240308703193e0022007c225064601b40a689171bae002c0118225064601b40078008804b01e44704013834a046a008c925065e039c49f4007800e292401680130182000c01188af125618ec0088025125100467218010800f2924016801301820044011809b11f224ac0038925197a390c49440078006139c01c85810e72001c496836b037614d2016c0c1149200b404d87eb05f2004413e8003004622bc47c892907ae197c543892b09e6116400a84e70b0224b42d68311049a247a016c01104fa03040018a49004622bc494863b000224ac012c4f3002a0104199891e8023008c19980010182008c52488af123e010c0028007067a238406f801119ee145c47c847f003224b42da80c50ca6184c04340218cba252200cc44b0f7e1d043e087010c76000c17681bb0b260b2405082c7055615946124015924a24a430b892a80270004063400d8cea0152004c0b101ad000600480010cee19bc314861908ba174c2708d570d4611ec018828b0246307c120832701fe02fc0e381ad04861552004c0010cee19bc30c84e10e5a0024000814b004619dc30c86af09c206fc33780d505f21fac0494009801200040a580230cee186435784e1037e0f5c337800d02be34ec14587f11d66025a006c4e108ba1ffa004c0010086052c01186770c321abc27081bf07ae19d433786290b6a002407580d505f21fac00680b302c6101c0e28032801b2ecc0c28b48801300042da8043029619dc30c86af07ae19bc368800d035e02cc0048037002a01c2006c0010b6a052c01186770c321abc27081bf07ae19bc2e9808d05f21fac396804c8013138406a872d0041000600486af08ba194c082800d0b6a174c0008f18801b13841578831017d00262e980131e32141c2858509001213840aa84d5003216e4006809f0802035405980218046310417c87eb101900662e98f190012135428580250b76053c0a981590a1214dc01185070026006462082f9012d006600985d31e32002426a850b004a16ec0a7815302b2142429b86af046a13840aa80210a0e006401186df0146192c1cc8ed31e661a6437d8b1d017a01d2012c0130012138478c850b00461424283802502e21504687806f023e035405c4025802605540594021804202cc2de4021848a10ec0b840199e32142427084750a0e117423d864b051600247598e1f09aa142c011801300322b242628143012d00661458155017e00842dd801880430174111801981661502004cf190a16141c27080190dbe028c71e88371ab6057c00440199e32142c01185090a0e004c06a821d1d0a057c0d087eb1692060458a40158b2a006401240138026117432b86228027117407c86af002600540178776802b174c357845d01f2004c09985bb0cae041401d8015005a0abc15c85d90eee1b7c21c85f709c2052c05f8d5702a611a40df80230d461cb4024828b0ff604bc02b8ebd03d6178c010803503da09543a387990ea900b62838d6708de3a0a009c6af08ba195c082803b002a0ac415785d30b2e023c0168371007a004c3db8e9a8027004c357845d0cae041415882af011e00b41b8803b01f20ae436f83d709c2052c6ab805108d2008c05480491a720a2c3fd812f00ae11540f5804d004200d43ec874701a21e641028754807b1abc22e8657020a00ec00a801305620abc047802d06e207e401e82330eee1b7c72c8e1306d900f622e86af0cae041415880f903f23d7401e8d570a0e29243fd85868027023c357845d0cae041415882af01f207e415c85d305a2156c76285d910a63d2c7ae827f004600f46b68c6509c213c470f872d0bf600843268035002609540978447009a08043e783a101b500ee023808f0089009663d843680431e543f3400b8646001436f82250076002c7918165010a002c01d8155004a001436f8697004214641aa402189720012005c22500da053400286b30bfa0a7c0058021188215b4295402182561d12005c29f000a0894036800b053216ec359800504da00ec0aa81510dbe008c0108687009e18d4159803f01060244070404f800a1a3401d86df0d6610741e98cc500e5008601080048077089403680050b7631445ff8dd70041009600286df02aa140401f8cec800b32b4002400f8b761acc02980670e15001600782250646174c002879d044a0c8c17c87eb0292008c2dd805d02aa010c2e9806d03320534012803b1bf614346768d7702a2188431a83df1dae013c65d8dd7033a034a027c04d1c1e11e201dc099004b089419182f90fd6052401185bb00ba))) (q (ReplayFast.packedGroup 4 0x19ec0068005002e18ec001800908fe000400e8013013a007c495807d001f249c277800e803f005c001801117ca1f043c9832f1296252452f80ae803b19ec0068005002e006400e832f1296008447e401d8cf6003400280170012197c000892b11f200ac025891e8033003400b863b001200040318011003224ac03e8f4f124d006600b867b0006018c0088be50f7e194c00285bb065e2ee447e400d801a052400c400d8cf600343f58069002e18ec001800908fe00743d187bf0e82007c0a488fd118625243798386803f003400b832f11f2230411f892c801b01a400b863b0d4a000c004865f08fe174c00086af0cae052400c8675003a1e8c3dc801f065e24ac012892d08b2148437a82a5028e0034082401f802e18ec001800908fe01a40a48019003a1e8c3df87890c3619d432b865f000221344a388c3128600544a481bd09ea116427786b9002212ac2ae84d91ea614e4740401980d2005c35280090ba6000400c8947123e230c4a585b308961f0419b88e512860f2c27781d4803301a4000832f01c6087c46040178292033a004c009129a00b2004c9290012242c197894519ee0372004c01f002e18fc15c80010046251400480cb119a138c00c87bf12ee16d43298bb91251008e00f832f1251007e0118331003d008e00f80231dea) (q (ReplayFast.packedGroup 2 0xa4000800701b2000600b80090cbe0004007801900060cbc49588f9005624b422c87ee8007003c00c867b001a001400b863b0d4a000c004865f000223f44a389490de611642908ccd14a1003e00e867b001a001400b863b0006002423f80010026006c008800f065e00544a1400f88fe0004007892a803b) (ReplayFast.packedGroup 0 0x2001c0028002800f022c6f140058292173a001c00b0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22141 : (runProg 6 (evenMask 217) (s22141,get4 s22141 0) p22141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h31 h32 h48 h64 h74 h77 h78 h91 h96 h106 h112 h120
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22141 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4242,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),Z6186,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1971,(R u120 Z2905 120)⟩,⟨⟨(R u65 Z202 65),Z4686,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,Z6514,Z1174,Z1174⟩,Z2194,(R Z3074 u64 64)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5338,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1446 u96 96),Z6934,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2421,Z3382⟩,⟨⟨(R u31 Z722 31),(R (R Z5821 u48 48) u112 112),(R u31 Z722 31),(R u31 Z722 31)⟩,⟨Z1782,Z7515,Z1782,Z1782⟩,Z2706,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4306,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),Z6310,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2009,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z268 78),Z4978,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u120 Z1224 120),Z6610,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2237,Z3102⟩,⟨⟨(R Z545 u91 91),(R Z5425 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1533,(R Z7035 u64 64),Z1533,Z1533⟩,(R u57 (R u53 Z2512 53) 57),Z3469⟩,⟨⟨(R u32 Z766 32),Z5970,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u4 Z1825 4),(R Z7672 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2747 117),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4410,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z6378,Z1100,Z1100⟩,(R (R Z2051 u48 48) u56 56),(R u57 Z2951 57)⟩,⟨⟨Z330,(R (R (R Z5095 u48 48) u91 91) u112 112),Z330,Z330⟩,⟨Z1305,(R Z6672 u64 64),Z1305,Z1305⟩,(R u106 Z2282 106),Z3200⟩,⟨⟨(R u68 Z590 68),Z5534,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u31 Z1563 31) 32),Z7199,(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,Z2610,Z3566⟩,⟨⟨Z890,Z6042,Z890,Z890⟩,⟨(R u68 Z1862 68),Z7727,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2787 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4622 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,Z6450,Z1124,Z1124⟩,(R u121 (R u106 Z2119 106) 121),(R u57 Z3003 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z6818,Z1394,Z1394⟩,(R u106 (R u78 Z2381 78) 106),(R u120 Z3301 120)⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R (R Z5692 u48 48) u112 112),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R u65 Z1689 65),Z7434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2674,Z3682⟩,⟨⟨Z947,(R Z6114 u74 74),Z947,Z947⟩,Z1924,(R u117 Z2847 117),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4254 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z6206,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1975,(R u120 Z2909 120)⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4704,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1179 u95 95),(R Z6530 u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2210,Z3087⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5366 u48 48) u112 112),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1501 32),Z6943,(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2441,Z3412⟩,⟨⟨(R u77 Z732 77),(R (R Z5841 u48 48) u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1790,Z7576,Z1790,Z1790⟩,(R u53 Z2721 53),Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4328 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),Z6330,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2014,(R u121 Z2938 121)⟩,⟨⟨Z281,(R (R Z5022 u48 48) u112 112),Z281,Z281⟩,⟨(R u57 Z1242 57),(R Z6626 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2241,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1545 78),(R Z7071 u74 74),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u121 (R u117 Z2550 117) 121),Z3475⟩,⟨⟨(R u1 Z814 1),Z5986,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z7684 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2751 117),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4486 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,(R Z6400 u64 64),Z1108,Z1108⟩,(R (R Z2055 u48 48) u56 56),(R u121 Z2974 121)⟩,⟨⟨(R u4 Z335 4),Z5114,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R Z6700 u64 64),Z1316,Z1316⟩,(R Z2319 u13 13),Z3208⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z5566 u48 48) u112 112),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u32 (R u31 Z1608 31) 32),Z7238,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,Z2634,Z3585⟩,⟨⟨Z901,Z6058,Z901,Z901⟩,⟨(R u53 Z1879 53),Z7756,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2818 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4652 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,Z6470,Z1128,Z1128⟩,(R u121 Z2126 121),(R u57 Z3013 57)⟩,⟨⟨(R u68 Z373 68),Z5247,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1403,(R Z6847 u64 64),Z1403,Z1403⟩,(R u106 (R u78 Z2393 78) 106),Z3341⟩,⟨⟨(R u78 Z692 78),(R (R Z5725 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1706,(R Z7443 u64 64),Z1706,Z1706⟩,(R Z2689 u56 56),Z3691⟩,⟨⟨Z966,(R Z6130 u74 74),Z966,Z966⟩,Z1937,(R u120 Z2893 120),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4266,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),Z6224,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1984,(R u57 Z2917 57)⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4730,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u32 Z1184 32),Z6544,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2221,Z3093⟩,⟨⟨Z515,(R (R Z5400 u48 48) u112 112),Z515,Z515⟩,⟨Z1507,Z6976,Z1507,Z1507⟩,Z2446,Z3418⟩,⟨⟨Z738,(R (R Z5851 u48 48) u112 112),Z738,Z738⟩,⟨Z1808,Z7633,Z1808,Z1808⟩,(R u117 Z2737 117),Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4350 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z6346 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2023,(R u121 Z2942 121)⟩,⟨⟨Z303,(R (R Z5040 u48 48) u112 112),Z303,Z303⟩,⟨(R u121 Z1271 121),Z6638,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2266 u42 42),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z7133 u74 74),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,Z2581,Z3495⟩,⟨⟨(R u65 Z849 65),Z6006,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),Z7691,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2761 53),Z3861⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4520,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,Z6412,Z1115,Z1115⟩,(R u120 Z2066 120),(R u121 Z2979 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5172 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1337 u74 74),(R Z6712 u64 64),(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u77 Z2330 77),Z3243⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R Z5571 u48 48) u112 112),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z7247 u64 64),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,Z2646,Z3620⟩,⟨⟨Z914,Z6078,Z914,Z914⟩,⟨(R u117 Z1905 117),Z7763,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 (R u117 Z2833 117) 120),(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4666 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u31 Z1137 31),Z6486,(R u31 Z1137 31),(R u31 Z1137 31)⟩,(R u106 Z2176 106),(R u121 Z3027 121)⟩,⟨⟨Z387,(R (R Z5285 u48 48) u112 112),Z387,Z387⟩,⟨Z1418,Z6905,Z1418,Z1418⟩,Z2413,Z3355⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z5738,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u106 Z1740 106),(R Z7482 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2694,Z3722⟩,⟨⟨Z970,(R Z6150 u74 74),Z970,Z970⟩,Z1952,(R u120 Z2897 120),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z6294,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2003,(R u121 Z2930 121)⟩,⟨⟨(R Z253 u14 14),(R (R Z4945 u48 48) u112 112),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u120 Z1212 120),(R Z6566 u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2232,Z3098⟩,⟨⟨(R Z540 u91 91),(R Z5419 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1515 32),Z6986,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R Z2450 u112 112),Z3425⟩,⟨⟨(R u77 Z746 77),Z5895,(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1816,Z7648,Z1816,Z1816⟩,(R u117 Z2742 117),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4396 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z6358,Z1088,Z1088⟩,Z2027,Z2946⟩,⟨⟨Z317,Z5074,Z317,Z317⟩,⟨Z1288,(R Z6652 u64 64),Z1288,Z1288⟩,(R u106 Z2271 106),(R Z3179 u64 64)⟩,⟨⟨(R u68 Z577 68),(R Z5496 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u31 Z1559 31) 32),Z7191,(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,Z2602,Z3505⟩,⟨⟨Z879,(R Z6026 u64 64),Z879,Z879⟩,⟨(R u68 Z1854 68),Z7713,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 (R u117 Z2782 117) 120),Z3873⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4536,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,Z6430,Z1119,Z1119⟩,(R u57 Z2095 57),Z2999⟩,⟨⟨(R u4 Z352 4),(R Z5193 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u31 Z1346 31),Z6787,(R u31 Z1346 31),(R u31 Z1346 31)⟩,Z2348,(R Z3261 u95 95)⟩,⟨⟨(R u77 Z639 77),(R (R Z5673 u48 48) u112 112),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u32 Z1623 32),Z7424,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2661,Z3644⟩,⟨⟨Z935,(R Z6098 u64 64),Z935,Z935⟩,⟨(R u117 Z1913 117),(R Z7831 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2843 117),Z4122⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4672 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,Z6494,Z1161,Z1161⟩,(R u106 (R Z2186 u74 74) 106),(R u121 Z3039 121)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6911,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,Z2417,Z3373⟩,⟨⟨Z712,(R (R Z5800 u48 48) u112 112),Z712,Z712⟩,⟨(R u106 Z1749 106),Z7490,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2700,Z3729⟩,⟨⟨(R u4 Z980 4),(R (R Z6168 u64 64) u74 74),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1963,(R u120 Z2901 120),(R (R Z4228 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4246,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z6190,(R u4 Z989 4),(R u4 Z989 4)⟩,Z1972,(R u120 Z2906 120)⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4688,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R Z1176 u95 95),Z6522,(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2196,(R Z3075 u64 64)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5339,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1472 u13 13),Z6935,(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R Z2426 u48 48),Z3384⟩,⟨⟨Z723,(R (R Z5822 u48 48) u112 112),Z723,Z723⟩,⟨Z1787,Z7528,Z1787,Z1787⟩,(R u120 Z2709 120),Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),Z6318,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2010,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z269 78),(R (R Z4995 u48 48) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1229 u96 96),Z6614,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2238,Z3105⟩,⟨⟨Z546,(R Z5429 u91 91),Z546,Z546⟩,⟨(R u78 Z1534 78),(R Z7038 u74 74),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u57 (R u53 Z2518 53) 57),Z3470⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5974,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u4 Z1827 4),(R Z7677 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2748 117),Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4414,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,Z6382,Z1103,Z1103⟩,(R Z2052 u48 48),(R u57 Z2953 57)⟩,⟨⟨Z332,(R (R Z5108 u48 48) u112 112),Z332,Z332⟩,⟨Z1310,Z6678,Z1310,Z1310⟩,(R u106 Z2284 106),Z3205⟩,⟨⟨(R u68 Z592 68),(R (R Z5535 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u31 Z1566 31),Z7200,(R u31 Z1566 31),(R u31 Z1566 31)⟩,Z2611,Z3568⟩,⟨⟨Z895,Z6046,Z895,Z895⟩,⟨(R u68 Z1863 68),(R Z7731 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2788 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4624 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,Z6454,Z1125,Z1125⟩,(R u121 Z2121 121),(R u57 Z3010 57)⟩,⟨⟨(R u68 Z367 68),(R Z5221 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1395 32),Z6826,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u78 Z2383 78),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z5695,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u65 Z1692 65),Z7437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2675,Z3683⟩,⟨⟨Z950,(R Z6118 u74 74),Z950,Z950⟩,Z1931,(R u117 Z2848 117),(R (R Z4162 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4256 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z6210,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1976,(R u120 Z2910 120)⟩,⟨⟨(R u65 Z213 65),Z4708,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1180 u95 95),(R Z6532 u64 64),(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2212,Z3088⟩,⟨⟨Z493,(R (R Z5383 u48 48) u112 112),Z493,Z493⟩,⟨(R u32 Z1502 32),Z6944,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2443,Z3413⟩,⟨⟨(R u77 Z733 77),(R (R Z5842 u48 48) u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1799,(R Z7577 u64 64),Z1799,Z1799⟩,(R u53 Z2724 53),Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),Z6334,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2018,(R u121 Z2939 121)⟩,⟨⟨Z289,(R (R Z5029 u48 48) u112 112),Z289,Z289⟩,⟨(R u57 Z1245 57),(R Z6628 u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2242,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1546 78),(R Z7077 u74 74),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u121 (R u117 Z2551 117) 121),Z3488⟩,⟨⟨(R u65 Z840 65),Z5990,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z7686 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2752 117),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4488 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,Z6402,Z1110,Z1110⟩,(R (R Z2056 u48 48) u56 56),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z5131 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1325,Z6702,Z1325,Z1325⟩,(R Z2320 u13 13),Z3209⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R Z5567 u48 48) u112 112),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u32 (R u31 Z1609 31) 32),Z7241,(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,Z2635,Z3594⟩,⟨⟨Z908,Z6062,Z908,Z908⟩,⟨(R u53 Z1885 53),(R Z7758 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2819 53),(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4654 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,Z6474,Z1129,Z1129⟩,(R u106 Z2164 106),(R u57 Z3014 57)⟩,⟨⟨(R u68 Z377 68),Z5259,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1405 32),(R Z6884 u74 74),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u78 Z2394 78),Z3351⟩,⟨⟨(R u78 Z693 78),(R (R Z5732 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1712,Z7449,Z1712,Z1712⟩,(R Z2691 u56 56),Z3692⟩,⟨⟨(R Z967 u91 91),(R Z6138 u74 74),(R Z967 u91 91),(R Z967 u91 91)⟩,Z1939,(R u120 Z2894 120),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4272,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z6226,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1986,(R u57 Z2921 57)⟩,⟨⟨Z228,(R (R Z4914 u48 48) u112 112),Z228,Z228⟩,⟨(R u32 Z1193 32),Z6546,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2222,Z3095⟩,⟨⟨Z517,(R (R Z5401 u48 48) u112 112),Z517,Z517⟩,⟨Z1509,(R Z6981 u64 64),Z1509,Z1509⟩,Z2447,Z3420⟩,⟨⟨Z740,(R (R Z5852 u48 48) u112 112),Z740,Z740⟩,⟨Z1813,Z7640,Z1813,Z1813⟩,(R u117 Z2738 117),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4352 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,(R Z6348 u64 64),Z1070,Z1070⟩,Z2024,(R u121 Z2943 121)⟩,⟨⟨Z304,(R (R Z5041 u48 48) u112 112),Z304,Z304⟩,⟨(R u121 Z1279 121),Z6642,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2267 u48 48),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u31 Z1556 31) 32),(R (R Z7136 u64 64) u74 74),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,Z2582,Z3498⟩,⟨⟨(R u65 Z854 65),Z6010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),Z7694,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2762 53),Z3863⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4524,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,Z6418,Z1116,Z1116⟩,(R u120 Z2072 120),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z5176 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1338 u74 74),Z6716,(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u77 Z2334 77),Z3258⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z5575,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u32 Z1617 32),(R Z7256 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2649,Z3633⟩,⟨⟨Z915,Z6086,Z915,Z915⟩,⟨(R u117 Z1907 117),(R Z7765 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 (R u117 Z2834 117) 120),(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4668 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u31 Z1146 31),(R Z6489 u64 64),(R u31 Z1146 31),(R u31 Z1146 31)⟩,(R u106 Z2183 106),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5293 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1435,Z6906,Z1435,Z1435⟩,Z2414,Z3357⟩,⟨⟨Z705,Z5745,Z705,Z705⟩,⟨(R u106 Z1743 106),Z7483,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 Z2697 120),Z3725⟩,⟨⟨(R u4 Z973 4),(R Z6158 u74 74),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1954,(R u120 Z2898 120),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4294,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z6298,Z1023,Z1023⟩,Z2004,(R u121 Z2931 121)⟩,⟨⟨(R Z254 u14 14),Z4951,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u120 Z1215 120),(R Z6568 u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2233,Z3099⟩,⟨⟨Z541,(R Z5420 u91 91),Z541,Z541⟩,⟨Z1518,Z6989,Z1518,Z1518⟩,(R Z2451 u112 112),Z3427⟩,⟨⟨Z749,Z5954,Z749,Z749⟩,⟨Z1817,Z7649,Z1817,Z1817⟩,(R u117 Z2743 117),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4398,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z6362,Z1090,Z1090⟩,Z2028,(R u57 Z2947 57)⟩,⟨⟨Z327,Z5076,Z327,Z327⟩,⟨Z1299,Z6654,Z1299,Z1299⟩,(R u106 Z2272 106),(R Z3180 u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z5500 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u31 Z1560 31) 32),Z7192,(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,Z2607,Z3530⟩,⟨⟨Z882,(R Z6028 u64 64),Z882,Z882⟩,⟨(R u68 Z1857 68),Z7715,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R u117 Z2783 117) 120),Z3874⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4548,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,Z6442,Z1121,Z1121⟩,(R u121 (R u106 Z2112 106) 121),(R u57 Z3000 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5201 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u31 Z1347 31),(R Z6792 u64 64),(R u31 Z1347 31),(R u31 Z1347 31)⟩,Z2356,(R Z3263 u95 95)⟩,⟨⟨(R u77 Z651 77),(R (R Z5687 u48 48) u112 112),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R u32 Z1632 32) u64 64),Z7428,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,Z2665,Z3645⟩,⟨⟨Z938,(R Z6100 u64 64),Z938,Z938⟩,⟨(R u117 Z1914 117),(R Z7847 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2844 117),Z4126⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4674,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1162,Z6502,Z1162,Z1162⟩,(R u106 (R Z2187 u74 74) 106),Z3052⟩,⟨⟨(R u65 Z427 65),(R Z5324 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6914,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2418,Z3375⟩,⟨⟨(R u31 Z713 31),(R (R Z5801 u48 48) u112 112),(R u31 Z713 31),(R u31 Z713 31)⟩,⟨(R u106 Z1755 106),Z7501,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2701,Z3730⟩,⟨⟨(R u4 Z982 4),Z6174,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1965,(R u120 Z2902 120),Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4250,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z6194,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1973,(R u120 Z2907 120)⟩,⟨⟨(R u65 Z207 65),Z4690,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1177 u95 95),Z6526,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2198,(R Z3078 u64 64)⟩,⟨⟨(R Z464 u42 42),(R (R Z5356 u48 48) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1495 u95 95),Z6936,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2438,Z3385⟩,⟨⟨(R u31 Z724 31),Z5837,(R u31 Z724 31),(R u31 Z724 31)⟩,⟨Z1788,(R Z7530 u64 64),Z1788,Z1788⟩,(R u120 Z2710 120),Z3749⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4310,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),Z6322,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2012,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z274 78),(R (R Z5005 u48 48) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1235,Z6618,Z1235,Z1235⟩,Z2239,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1536 78),(R Z7042 u74 74),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u121 (R u117 Z2538 117) 121),Z3471⟩,⟨⟨(R u78 Z785 78),Z5978,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1828 4),(R Z7681 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2749 117),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4416,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,Z6394,Z1104,Z1104⟩,(R Z2053 u56 56),(R u57 Z2955 57)⟩,⟨⟨Z333,Z5109,Z333,Z333⟩,⟨Z1311,Z6682,Z1311,Z1311⟩,(R Z2293 u112 112),Z3206⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z5552 u48 48) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u31 Z1570 31),(R Z7201 u64 64),(R u31 Z1570 31),(R u31 Z1570 31)⟩,Z2613,Z3570⟩,⟨⟨Z897,Z6050,Z897,Z897⟩,⟨(R u68 Z1864 68),(R Z7747 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2789 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4649 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,Z6462,Z1126,Z1126⟩,(R u121 Z2123 121),(R u57 Z3011 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5228 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1398,(R Z6828 u64 64),Z1398,Z1398⟩,(R u106 Z2391 106),Z3331⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R (R Z5718 u48 48) u112 112),(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨(R u65 Z1698 65),Z7438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2680,Z3684⟩,⟨⟨Z956,(R Z6122 u74 74),Z956,Z956⟩,Z1933,(R u120 Z2890 120),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4258,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z6214,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1977,(R u120 Z2911 120)⟩,⟨⟨(R u65 Z214 65),Z4722,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1181 u95 95),Z6538,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2216,Z3091⟩,⟨⟨Z512,(R (R Z5390 u48 48) u112 112),Z512,Z512⟩,⟨(R u32 Z1504 32),(R Z6945 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2444,Z3415⟩,⟨⟨(R u77 Z735 77),(R (R Z5845 u48 48) u112 112),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1802,Z7586,Z1802,Z1802⟩,(R u53 Z2728 53),Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),Z6338,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2020,(R u121 Z2940 121)⟩,⟨⟨Z301,(R (R Z5036 u48 48) u112 112),Z301,Z301⟩,⟨(R u121 Z1268 121),Z6630,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2250,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1548 u96 96),(R (R Z7081 u64 64) u74 74),(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2560,Z3489⟩,⟨⟨(R u65 Z843 65),Z5998,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R Z7687 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2758 53),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4490,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,Z6406,Z1113,Z1113⟩,(R u120 Z2059 120),(R u121 Z2976 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z5158 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1335 u74 74),(R Z6708 u64 64),(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R Z2321 u13 13),Z3211⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z5569 u48 48) u112 112),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z7243,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,Z2639,Z3613⟩,⟨⟨Z911,Z6070,Z911,Z911⟩,⟨(R u117 Z1900 117),Z7760,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2820 53),Z3950⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4656 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u31 Z1134 31),Z6478,(R u31 Z1134 31),(R u31 Z1134 31)⟩,(R u106 Z2167 106),(R u57 Z3015 57)⟩,⟨⟨(R u68 Z378 68),Z5263,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1407 32),(R Z6886 u74 74),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2401,Z3352⟩,⟨⟨(R u78 Z694 78),(R (R Z5736 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1734 u42 42),Z7450,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2692 u56 56),Z3696⟩,⟨⟨(R Z968 u91 91),(R Z6142 u74 74),(R Z968 u91 91),(R Z968 u91 91)⟩,Z1942,(R u120 Z2895 120),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4288 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z6230 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1995,(R u57 Z2922 57)⟩,⟨⟨(R Z249 u14 14),Z4920,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1196 32),Z6562,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2224,Z3096⟩,⟨⟨Z518,(R (R Z5402 u48 48) u112 112),Z518,Z518⟩,⟨(R u32 Z1511 32),Z6982,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2448 u112 112),Z3422⟩,⟨⟨(R u77 Z742 77),Z5856,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1814,Z7641,Z1814,Z1814⟩,(R u117 Z2740 117),Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4358 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z6350,Z1076,Z1076⟩,Z2025,(R u121 Z2944 121)⟩,⟨⟨Z306,Z5046,Z306,Z306⟩,⟨(R u121 Z1280 121),Z6646,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2268 u42 42) u48 48),Z3158⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R (R Z7171 u64 64) u74 74),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,Z2585,Z3500⟩,⟨⟨Z859,Z6018,Z859,Z859⟩,⟨(R u68 Z1851 68),(R Z7696 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R u117 Z2780 117) 120),Z3866⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4526 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,Z6422,Z1117,Z1117⟩,(R Z2078 u112 112),(R u121 Z2981 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z5177 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1339 u74 74),Z6725,(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R u77 Z2336 77),(R Z3259 u95 95)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z5576,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u32 Z1618 32),(R Z7291 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2658,Z3637⟩,⟨⟨Z916,Z6090,Z916,Z916⟩,⟨(R u117 Z1909 117),(R Z7767 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 (R u117 Z2835 117) 120),(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4669 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,(R Z6490 u64 64),Z1156,Z1156⟩,(R u106 (R Z2184 u74 74) 106),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z5296 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1436,Z6907,Z1436,Z1436⟩,Z2415,Z3359⟩,⟨⟨Z710,(R (R Z5789 u48 48) u112 112),Z710,Z710⟩,⟨Z1744,(R Z7487 u64 64),Z1744,Z1744⟩,(R u120 Z2698 120),Z3726⟩,⟨⟨(R u4 Z976 4),(R Z6162 u74 74),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1961,(R u120 Z2899 120),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),Z6302,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2007,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u120 Z1218 120),Z6602,(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2235,Z3100⟩,⟨⟨(R Z543 u91 91),(R Z5422 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1531,(R Z6991 u64 64),Z1531,Z1531⟩,(R Z2452 u112 112),Z3428⟩,⟨⟨(R Z756 u95 95),(R Z5958 u74 74),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1818,(R Z7651 u64 64),Z1818,Z1818⟩,(R u117 Z2744 117),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4400,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z6370,Z1093,Z1093⟩,Z2029,(R u57 Z2948 57)⟩,⟨⟨Z328,(R (R Z5081 u48 48) u112 112),Z328,Z328⟩,⟨Z1300,Z6662,Z1300,Z1300⟩,Z2276,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z5508 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u31 Z1561 31) 32),Z7196,(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,Z2608,Z3531⟩,⟨⟨Z885,(R Z6030 u74 74),Z885,Z885⟩,⟨(R u68 Z1859 68),Z7720,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2785 117),Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4594 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,(R Z6446 u64 64),Z1122,Z1122⟩,(R u121 (R u106 Z2115 106) 121),(R u57 Z3001 57)⟩,⟨⟨(R u68 Z361 68),Z5207,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,Z6803,Z1349,Z1349⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),(R u120 Z3292 120)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R Z5688 u48 48) u112 112),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1659,Z7431,Z1659,Z1659⟩,Z2666,Z3647⟩,⟨⟨Z940,(R Z6102 u74 74),Z940,Z940⟩,(R u117 Z1917 117),(R u117 Z2845 117),Z4127⟩⟩,⟨⟨⟨Z175,Z4676,Z175,Z175⟩,⟨Z1165,Z6506,Z1165,Z1165⟩,(R u106 (R Z2188 u74 74) 106),Z3072⟩,⟨⟨(R u65 Z428 65),(R (R Z5333 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1444 u91 91),Z6915,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2419,Z3376⟩,⟨⟨Z714,(R (R Z5817 u48 48) u112 112),Z714,Z714⟩,⟨Z1761,Z7509,Z1761,Z1761⟩,(R u120 Z2703 120),Z3732⟩,⟨⟨(R u4 Z984 4),Z6178,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1966,(R u120 Z2903 120),Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4252,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z6202,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1974,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z208 65),Z4692,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R Z6529 u64 64),Z1178,Z1178⟩,Z2207,Z3085⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z5357,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1500,Z6940,Z1500,Z1500⟩,Z2439,Z3386⟩,⟨⟨(R u31 Z725 31),(R (R Z5838 u48 48) u112 112),(R u31 Z725 31),(R u31 Z725 31)⟩,⟨Z1789,Z7567,Z1789,Z1789⟩,Z2716,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4314 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),Z6326,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2013,(R u121 Z2937 121)⟩,⟨⟨Z277,Z5010,Z277,Z277⟩,⟨(R u57 Z1239 57),Z6622,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2240,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1543 78),(R Z7048 u74 74),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u121 (R u117 Z2544 117) 121),Z3472⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5982,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1831 4),Z7682,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2750 117),Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4418,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R Z6398 u64 64),Z1105,Z1105⟩,(R (R Z2054 u48 48) u56 56),(R u121 Z2973 121)⟩,⟨⟨Z334,Z5113,Z334,Z334⟩,⟨Z1314,(R Z6688 u64 64),Z1314,Z1314⟩,Z2316,Z3207⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R Z5559 u48 48) u112 112),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z7237 u64 64),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,Z2623,Z3581⟩,⟨⟨Z899,Z6054,Z899,Z899⟩,⟨(R u53 Z1874 53),(R Z7753 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2817 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4650 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,Z6466,Z1127,Z1127⟩,(R u121 Z2125 121),(R u57 Z3012 57)⟩,⟨⟨(R u68 Z372 68),Z5234,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1401 32),Z6845,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u106 (R u78 Z2392 78) 106),Z3339⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z5723,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R u65 Z1700 65),Z7441,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2681,Z3690⟩,⟨⟨(R Z964 u91 91),(R Z6126 u74 74),(R Z964 u91 91),(R Z964 u91 91)⟩,Z1935,(R u120 Z2892 120),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4260,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z6222,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1982,(R u57 Z2914 57)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4726,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1182,Z6542,Z1182,Z1182⟩,Z2220,Z3092⟩,⟨⟨Z514,(R (R Z5398 u48 48) u112 112),Z514,Z514⟩,⟨Z1505,Z6964,Z1505,Z1505⟩,Z2445,Z3417⟩,⟨⟨Z736,(R (R Z5846 u48 48) u112 112),Z736,Z736⟩,⟨Z1803,(R Z7596 u64 64),Z1803,Z1803⟩,(R u53 Z2736 53),Z3780⟩⟩,⟨⟨⟨Z35,(R Z4346 u91 91),Z35,Z35⟩,⟨(R u117 Z1067 117),Z6342,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2021,(R u121 Z2941 121)⟩,⟨⟨Z302,(R (R Z5039 u48 48) u112 112),Z302,Z302⟩,⟨(R u121 Z1270 121),Z6634,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2264 u42 42) u48 48),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u31 Z1554 31) 32),(R (R Z7117 u64 64) u74 74),(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,Z2576,Z3493⟩,⟨⟨(R u65 Z845 65),Z6002,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),Z7690,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2760 53),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4493,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z6410,Z1114,Z1114⟩,(R u120 Z2062 120),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z5165 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R Z6710 u64 64),Z1336,Z1336⟩,(R u77 Z2325 77),(R Z3232 u64 64)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z5570 u48 48) u112 112),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z7245,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,Z2645,Z3619⟩,⟨⟨Z913,Z6074,Z913,Z913⟩,⟨(R u117 Z1903 117),(R Z7762 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2821 53),Z3954⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4662 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z6482,Z1135,Z1135⟩,(R u106 Z2173 106),(R u121 Z3026 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z5278 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1409,Z6902,Z1409,Z1409⟩,Z2412,Z3353⟩,⟨⟨(R u78 Z698 78),(R (R Z5737 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1735,(R Z7452 u64 64),Z1735,Z1735⟩,(R u120 Z2693 120),Z3716⟩,⟨⟨(R Z969 u91 91),(R Z6146 u74 74),(R Z969 u91 91),(R Z969 u91 91)⟩,Z1944,(R u120 Z2896 120),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4290,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R Z6232 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1997,(R u57 Z2929 57)⟩,⟨⟨(R Z250 u14 14),Z4936,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1205 u56 56),Z6564,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2225,Z3097⟩,⟨⟨Z526,Z5406,Z526,Z526⟩,⟨(R u32 Z1513 32),Z6985,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R Z2449 u112 112),Z3424⟩,⟨⟨(R u77 Z744 77),Z5862,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1815,(R Z7642 u64 64),Z1815,Z1815⟩,(R u117 Z2741 117),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4366 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z6354,Z1087,Z1087⟩,Z2026,(R u121 Z2945 121)⟩,⟨⟨Z316,Z5072,Z316,Z316⟩,⟨(R Z1282 u91 91),(R Z6650 u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u106 Z2270 106),Z3177⟩,⟨⟨(R u4 Z566 4),(R Z5494 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u31 Z1558 31) 32),Z7190,(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,Z2598,Z3501⟩,⟨⟨Z864,Z6022,Z864,Z864⟩,⟨(R u68 Z1853 68),Z7712,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R u117 Z2781 117) 120),Z3868⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4532,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,Z6426,Z1118,Z1118⟩,Z2083,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u4 Z351 4),Z5181,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1340 u74 74),(R Z6730 u64 64),(R Z1340 u74 74),(R Z1340 u74 74)⟩,Z2342,(R Z3260 u95 95)⟩,⟨⟨(R u77 Z637 77),Z5586,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u32 Z1620 32),Z7423,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2660,Z3642⟩,⟨⟨Z917,Z6094,Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z7768 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 (R u117 Z2836 117) 120),Z4118⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4670 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R Z6492 u64 64),Z1158,Z1158⟩,(R u106 (R Z2185 u74 74) 106),(R u121 Z3037 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z5297 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6910,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2416,Z3372⟩,⟨⟨(R u31 Z711 31),(R (R Z5796 u48 48) u112 112),(R u31 Z711 31),(R u31 Z711 31)⟩,⟨(R u106 Z1746 106),(R Z7488 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u120 Z2699 120),Z3727⟩,⟨⟨(R u4 Z978 4),(R (R Z6166 u64 64) u74 74),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1962,(R u120 Z2900 120),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4302,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),Z6306,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2008,(R u121 Z2933 121)⟩,⟨⟨Z264,(R (R Z4972 u48 48) u112 112),Z264,Z264⟩,⟨(R u120 Z1221 120),Z6606,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2236,Z3101⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5424 u48 48) u91 91) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u78 Z1532 78),(R Z7000 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2453,Z3430⟩,⟨⟨Z758,Z5962,Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z7666 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3823⟩⟩,⟨⟨⟨Z88,Z4404,Z88,Z88⟩,⟨Z1098,Z6374,Z1098,Z1098⟩,Z2030,(R u57 Z2950 57)⟩,⟨⟨Z329,Z5086,Z329,Z329⟩,⟨Z1302,Z6666,Z1302,Z1302⟩,Z2278,Z3183⟩,⟨⟨(R u68 Z589 68),(R (R Z5525 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u31 Z1562 31) 32),Z7197,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,Z2609,Z3550⟩,⟨⟨Z888,Z6034,Z888,Z888⟩,⟨(R u68 Z1860 68),Z7724,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2786 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4596 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R Z6448 u64 64),Z1123,Z1123⟩,(R u121 (R u106 Z2117 106) 121),(R u57 Z3002 57)⟩,⟨⟨(R u68 Z365 68),(R Z5208 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u31 Z1358 31),(R Z6805 u64 64),(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R u106 Z2379 106),(R u120 Z3295 120)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R Z5691 u48 48) u112 112),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R u1 Z1663 1),(R Z7433 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,Z3651⟩,⟨⟨Z941,(R Z6110 u74 74),Z941,Z941⟩,Z1919,(R u117 Z2846 117),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4682,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,Z6510,Z1167,Z1167⟩,Z2189,(R Z3073 u64 64)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5334,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6916 u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2420,Z3378⟩,⟨⟨(R u31 Z715 31),(R (R Z5818 u48 48) u112 112),(R u31 Z715 31),(R u31 Z715 31)⟩,⟨Z1765,(R Z7511 u64 64),Z1765,Z1765⟩,(R u120 Z2705 120),Z3733⟩,⟨⟨(R u4 Z986 4),Z6182,(R u4 Z986 4),(R u4 Z986 4)⟩,Z1968,(R u120 Z2904 120),Z4236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22141 ok22141)

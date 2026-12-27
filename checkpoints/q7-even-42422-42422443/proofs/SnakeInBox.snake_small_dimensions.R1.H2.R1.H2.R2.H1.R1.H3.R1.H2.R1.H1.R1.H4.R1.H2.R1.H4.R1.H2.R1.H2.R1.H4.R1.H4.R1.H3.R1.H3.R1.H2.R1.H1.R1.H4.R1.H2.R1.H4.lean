import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s29808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1130491477735243802) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016073) (lf 1153043560733065242) (lf 16712016073) (lf 16712016073))) (node (node (lf 1253509) (lf 3449251) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 8486430114392524308532) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606508239) (lf 1022435874480783408) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906709681) (lf 8191327237512327004198) (lf 15906709681) (lf 15906709681))) (node (node (lf 14027071633) (lf 98965107212340) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 126459138850916) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 8191048000041778364428) (lf 119311441748119) (lf 119311441748119)) (lf 17114783975)) (node (node (lf 10805797005) (lf 9060712524) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 1022395190134030348) (lf 16711622837) (lf 16711622837)) (node (lf 17047478478) (lf 6936804515414115024916) (lf 17047478478) (lf 17047478478)) (lf 3514795))) (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 11543740460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 140754333941786) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 7674701306558673305632) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1022431477239513148) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 1153043562209460272) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 1089612) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 6443188300) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 1153035863212032012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775325369)) (node (node (lf 1548437) (lf 117656804655190) (lf 1548437) (lf 1548437)) (node (lf 105016045559963) (lf 1044959917515800588) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 7010456384819777716246) (lf 57731139018789) (lf 57731139018789)) (lf 3195157))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 139649654702126) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1022408385884373028) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 7010510435711887654948) (lf 7315693645) (lf 7315693645))) (node (node (lf 11611021453) (lf 94566926254124) (lf 11611021453) (lf 11611021453)) (node (lf 96218744414351) (lf 737356) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1022439174357893188) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1153040264479834172) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 15301640199) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424645268) (lf 1026933971449806926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117012018962432152) (lf 7010483402019495477262) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2056315)) (node (node (lf 4228079631) (lf 9060712538) (lf 4228079631) (lf 4228079631)) (node (lf 12685058221) (lf 1022401787740766228) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 8191237156723686408214) (lf 57731273252903) (lf 57731273252903)) (lf 3227941))) (node (node (node (lf 335879) (lf 3309929) (lf 335879) (lf 335879)) (node (lf 12550791339) (lf 837768495059386420) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 1022420480646676518) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2089199) (lf 1153049058962374692) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 12080685108) (lf 3288473615) (lf 3288473615)) (node (lf 1369121227842879504) (lf 125358687682646) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2007189) (lf 1130525566756962392) (lf 2007189) (lf 2007189)) (node (lf 2040053) (lf 1153035867104346182) (lf 2040053) (lf 2040053))) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 16577257623) (lf 9371972927815693402198) (lf 16577257623) (lf 16577257623)) (node (lf 6510338127) (lf 1153035863346249742) (lf 6510338127) (lf 6510338127)) (lf 14093884496544365527102)) (node (node (lf 11476967587) (lf 1035953267547095140) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1022401787874983958) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 8191147086930162090010) (lf 57731273498665) (lf 57731273498665)) (lf 3178809)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 810742497369554988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848774) (lf 1022418280818081818) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 8191102054232423186464) (lf 893027) (lf 893027))) (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 8412679166894570913844) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 140754334122032) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248886961) (lf 8191201142220318539824) (lf 17248886961) (lf 17248886961))) (node (node (lf 1543675923) (lf 12482723847) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1153009474932572172) (lf 119311441649815) (lf 119311441649815)) (lf 2023655)) (node (node (lf 1269909) (lf 113258758094926) (lf 1269909) (lf 1269909)) (node (lf 136901614280857) (lf 1022405085738827788) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332689952801) (lf 1153024868632461332) (lf 53332689952801) (lf 53332689952801)) (lf 3227913))) (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 98967723868206) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1022418281220735008) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 7305793446681575456800) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 810742494416699399) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 126456320278586) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502259728) (lf 1130531062436134972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 1153025970560024632) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 13825064967) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 125351037239372) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769417) (lf 1153002877996924942) (lf 66526963769417) (lf 66526963769417)) (lf 136905641238745)) (node (node (lf 2214813711) (lf 1035945571099918422) (lf 2214813711) (lf 2214813711)) (node (lf 9224227824150619963546) (lf 1022401787338113038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132933) (lf 7010483406417541988374) (lf 130307766132933) (lf 130307766132933)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 15637815465) (lf 927837189072076846) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 1130506871569350692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 8191147092427720228900) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 1035922481221517356) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 16643981388) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564352149) (lf 1022431477910601798) (lf 14564352149) (lf 14564352149)) (node (lf 1859795) (lf 8191246185913173721150) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 15435874311) (lf 1677910037) (lf 1677910037)) (node (lf 12819308711) (lf 1035941172315209806) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844702937114) (lf 7305649321597894688782) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1007675)) (node (node (lf 6375530511) (lf 125353251864672) (lf 6375530511) (lf 6375530511)) (node (lf 69823216705583) (lf 1022413882368851988) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 1153035863883120662) (lf 131407277777095) (lf 131407277777095)) (lf 3211559))) (node (node (node (lf 335889) (lf 3457387) (lf 335889) (lf 335889)) (node (lf 6862972516324592599178) (lf 12080332852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784583) (lf 1022425978204897318) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911055) (lf 1153018272770555942) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 98965106819124) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 139652339056726) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 140754334449752) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007221) (lf 8191327260602071187536) (lf 2007221) (lf 2007221))) (node (node (lf 14563877013) (lf 9060433996) (lf 14563877013) (lf 14563877013)) (node (lf 1107986675349635222) (lf 8322285658) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6376087639) (lf 1153049057485979662) (lf 6376087639) (lf 6376087639)) (lf 141304358756543)) (node (node (lf 1351717) (lf 125353386279012) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1022413882503069718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751456828358694338600) (lf 7010609509406131847194) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326265)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 10847144904496058220550) (lf 11543347244) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 1022424877887946778) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 1153018272367902752) (lf 1007727) (lf 1007727))) (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 1116991671688183860) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491791) (lf 1022431476971077688) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153052362330144944) (lf 1153029268558086192) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1812127763) (lf 927843786745823290) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579237) (lf 139654620758136) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 8191147079233580695564) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164312)) (node (node (lf 10805747853) (lf 1035941173053407310) (lf 10805747853) (lf 10805747853)) (node (lf 33539064487979) (lf 1022418279878557708) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457250336) (lf 8191246162823429537812) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178765))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 113261375242286) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1022425977802244128) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 8560181050895361425440) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 11543085063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 102262903504954) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912791167120) (lf 1022431477373730878) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023669) (lf 8191327247407931654200) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 14362402902) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 963883576398102606) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297584074776) (lf 7010438366023221690382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 141303956054201)) (node (node (lf 4228128791) (lf 1144031962157006934) (lf 4228128791) (lf 4228128791)) (node (lf 33539064504365) (lf 1022424877082640398) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081079461) (lf 8191102048734865047574) (lf 134706081079461) (lf 134706081079461)) (lf 3293463))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 1116988373153300526) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1022431475628900388) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 8191201135623248773156) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 1144008872278605868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 13825212494) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777861) (lf 1044959921408114758) (lf 1777861) (lf 1777861)) (node (lf 2007157) (lf 1153040264614051902) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 16644104312) (lf 2214797333) (lf 2214797333)) (node (lf 16577405095) (lf 1026938369496268886) (lf 16577405095) (lf 16577405095)) (node (lf 53332690034775) (lf 1153018271159943182) (lf 53332690034775) (lf 53332690034775)) (lf 14020088513050675347516)) (node (node (lf 1318945) (lf 126450683084807) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1022424877485293588) (lf 17114325179) (lf 17114325179)) (node (lf 135805189808295) (lf 6936696432321592819738) (lf 135805189808295) (lf 135805189808295)) (lf 3522861))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 1044959919260631078) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040714415) (lf 8191201136722760400934) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 98962489376775) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 16643981402) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 47834326425623) (lf 140754334498910) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 1153043564893814872) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 125353251864652) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 136347764326490) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364418639) (lf 1153006176934510612) (lf 69825364418639) (lf 69825364418639)) (lf 9408965512754617893054)) (node (node (lf 88253503491431971867082756) (lf 126452763689062) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1022431474689376278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 1153025968546758682) (lf 136904835916005) (lf 136904835916005)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 11543511084) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 1022439171539320858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1153022670414479392) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 9150611980239078457396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 140752723574840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153051262549885104) (lf 8191291214212866113584) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10403111059) (lf 102261024309253) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 1026938369496236108) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 8191210129628363997196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303956299993)) (node (node (lf 1319053) (lf 1144027564110495822) (lf 1319053) (lf 1319053)) (node (lf 94905178115550791936065562) (lf 1022425976460066828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 8191327227616722354196) (lf 1892579) (lf 1892579)) (lf 3293453))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1130525562998865952) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 8191327234213792120864) (lf 1663147) (lf 1663147))) (node (node (lf 9887797105876965343236) (lf 927836090164428844) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 102262903668794) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586579) (lf 140754334236734) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 1153025970828460092) (lf 2007219) (lf 2007219))) (node (node (lf 1482901) (lf 1106010) (lf 1482901) (lf 1482901)) (node (lf 9002857885867424759972) (lf 9371909873022863589454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 7010456380421731205134) (lf 136903762043081) (lf 136903762043081)) (lf 9445854497302812229816)) (node (node (lf 6375858209) (lf 126452763508826) (lf 6375858209) (lf 6375858209)) (node (lf 1423171021246464044) (lf 140752723230734) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074085041039229092) (lf 8191201127926667378710) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490079))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 1116988373421981742) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 140752723410980) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 1153030367264423972) (lf 8523735119) (lf 8523735119))) (node (node (lf 927837190347636870) (lf 11678048302) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 26941189365777) (lf 13825441870) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564237461) (lf 1044959922079203408) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 8191246189211708604484) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 1106044) (lf 5972959257) (lf 5972959257)) (node (lf 12013854871) (lf 1144031961552732246) (lf 12013854871) (lf 12013854871)) (node (lf 53332690001999) (lf 8191210130727875624974) (lf 53332690001999) (lf 53332690001999)) (lf 2089087)) (node (node (lf 10805772432) (lf 9060712544) (lf 10805772432) (lf 10805772432)) (node (lf 1597507) (lf 1022439171136667668) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 8191093043734633545754) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260721))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 98962086920244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945547) (lf 1022420481317765168) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248936113) (lf 8191246172719034187814) (lf 17248936113) (lf 17248936113))) (node (node (lf 10805715085) (lf 1026919680147488820) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 15435874400) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 1153002877862707212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114800375)) (node (node (lf 10404369013426299748362) (lf 126452897726540) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1405189058262794264) (lf 139646433460320) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 140202699579599) (lf 8191093040436098662420) (lf 140202699579599) (lf 140202699579599)) (lf 3195139)) (node (node (lf 125906229436579) (lf 1144050653854679160) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 1044959918186889238) (lf 15369576645) (lf 15369576645)) (node (lf 16712016101) (lf 1153035864151556122) (lf 16712016101) (lf 16712016101)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 810742496027377708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 1022407285701640218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016041) (lf 7231862355198526914592) (lf 16712016041) (lf 16712016041))) (node (node (lf 1384581) (lf 3473785) (lf 1384581) (lf 1384581)) (node (lf 103915460059301) (lf 9150512901047276126260) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945487) (lf 1022439173015715888) (lf 122609573945487) (lf 122609573945487)) (node (lf 17248919729) (lf 1153043561538371622) (lf 17248919729) (lf 17248919729))) (node (node (lf 14027202705) (lf 1144013270325116980) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 136354743648356) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 1153006176397639692) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959)) (node (node (lf 1319067) (lf 139646903238732) (lf 1319067) (lf 1319067)) (node (lf 16711622825) (lf 1022398488668962828) (lf 16711622825) (lf 16711622825)) (node (lf 139652943757518) (lf 7674674278363839266836) (lf 139652943757518) (lf 139652943757518)) (lf 3383707))) (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1022407286104293408) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 7969849211738563002400) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 12482986042) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395921) (lf 1022435875286089788) (lf 53331750395921) (lf 53331750395921)) (node (lf 974947) (lf 1153049059767681072) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 622599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 125351037190220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 8191327223218675843084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956283625)) (node (node (lf 1548429) (lf 1026938371710943318) (lf 1548429) (lf 1548429)) (node (lf 105015911276699) (lf 140752723214348) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 8191048005539336503318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227925))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 95663954690094) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 1022413883442593828) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 8191102056431446442020) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 94564442800135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 786508) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1044959921273897028) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1153043563014766652) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 15301927012) (lf 14429659287) (lf 14429659287)) (node (lf 12819308723) (lf 1144027563506270286) (lf 12819308723) (lf 12819308723)) (node (lf 52232909905995) (lf 8191075022739054264334) (lf 52232909905995) (lf 52232909905995)) (lf 1024123)) (node (node (lf 6375563279) (lf 139646433181703) (lf 6375563279) (lf 6375563279)) (node (lf 103916332548268) (lf 1022405086275698708) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563847118798918) (lf 8191246163922941165590) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260709))) (node (node (node (lf 598023) (lf 3342697) (lf 598023) (lf 598023)) (node (lf 11745452171) (lf 12080218164) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531337228) (lf 1130506871703568422) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958095) (lf 6789194543922755797030) (lf 1958095) (lf 1958095))) (node (node (lf 5435957263) (lf 12080021511) (lf 5435957263) (lf 5435957263)) (node (lf 1369121227842846736) (lf 126458199326806) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443285653) (lf 1044959922616074328) (lf 16443285653) (lf 16443285653)) (node (lf 16712114357) (lf 8191327255104513048646) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563877015) (lf 113258623778892) (lf 14563877015) (lf 14563877015)) (node (lf 855785096216887446) (lf 1117010363654537302) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8523620447) (lf 8191327224318187470862) (lf 8523620447) (lf 8523620447)) (lf 115457101795695841518534718)) (node (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1022405086409916438) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 1153018271965249562) (lf 66527500754985) (lf 66527500754985)) (lf 3227961)))) (node (node (node (node (lf 286727) (lf 3227975) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1022420479841370138) (lf 127007486189767) (lf 127007486189767)) (node (lf 893003) (lf 7674638256163890004000) (lf 893003) (lf 893003))) (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 9150548929844295155764) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439694991) (lf 1022420481854636088) (lf 122609439694991) (lf 122609439694991)) (node (lf 15638077617) (lf 1153024870511509552) (lf 15638077617) (lf 15638077617))) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 15436054630) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 8191093036038052151308) (lf 135804250415255) (lf 135804250415255)) (lf 2023639)) (node (node (lf 12684845197) (lf 113258623926350) (lf 12684845197) (lf 12684845197)) (node (lf 1116994424494424216) (lf 1022407284762116108) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287299617) (lf 8191210134026410508308) (lf 53332287299617) (lf 53332287299617)) (lf 3260681))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 8412526041208705155118) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1022420480244023328) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 8560172043696106668064) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 810742499986800684) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 136351925076026) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632368042000) (lf 140752723607612) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 8191246182614638837816) (lf 811059) (lf 811059))) (node (node (lf 1243022085866012676) (lf 13825531982) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101716973740197) (lf 126450683084876) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769369) (lf 5682272792713718054926) (lf 66526963769369) (lf 66526963769369)) (lf 136905641238713)) (node (node (lf 4228128795) (lf 1117010364258517078) (lf 4228128795) (lf 4228128795)) (node (lf 9224218816401005428890) (lf 1022405085873045518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 8191075027137100775446) (lf 130307766132901) (lf 130307766132901)) (lf 3162391))) (node (node (node (lf 122887) (lf 3490145) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 963865986091106350) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1022421580024102948) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 8560081973902582349860) (lf 1941733) (lf 1941733))) (node (node (lf 113809185431691) (lf 1035922481355735084) (lf 113809185431691) (lf 113809185431691)) (node (lf 7010555477762724118670) (lf 1015884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728709) (lf 1022435875957178438) (lf 1728709) (lf 1728709)) (node (lf 1859763) (lf 7969930293024530235454) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 15436144742) (lf 2214797335) (lf 2214797335)) (node (lf 12819308695) (lf 1117005965608026190) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388194831515674) (lf 8560027918612425900046) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2089211)) (node (node (lf 6375858199) (lf 125353386082400) (lf 6375858199) (lf 6375858199)) (node (lf 8523341883) (lf 1022418280415428628) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 1153040261929697302) (lf 131407277777063) (lf 131407277777063)) (lf 3309863))) (node (node (node (lf 598033) (lf 3506539) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 12080382004) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1022431475763118118) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 8191183122324250886182) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 927840488345157684) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 786522) (lf 11879702673) (lf 11879702673)) (node (lf 52232775721031) (lf 1044959923018727518) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 1153040265822011472) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 8926265420) (lf 12416458905) (lf 12416458905)) (node (lf 1107989974287171734) (lf 139646433230938) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451407) (lf 8191029990041315360788) (lf 69825364451407) (lf 69825364451407)) (lf 9445881521099734106334)) (node (node (lf 29140078338083) (lf 1144039658738401380) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 1022418280549646358) (lf 1613893) (lf 1613893)) (node (lf 13282196222757367775272) (lf 8191201130125690634266) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3375437) (lf 548875) (lf 548875)) (node (lf 10847144907794660253702) (lf 113261241024556) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023109831) (lf 1022425977399590938) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 7674674284960909033504) (lf 909387) (lf 909387))) (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884133) (lf 98964368736308) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297862) (lf 1022435875017654328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1071986469257216176) (lf 8191246178216592326704) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10134659219) (lf 963872580610506759) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 17046683772) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804653068487) (lf 1153018271025725452) (lf 135804653068487) (lf 135804653068487)) (lf 13872496543863466164280)) (node (node (lf 12684894357) (lf 1117005966212005966) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550665770) (lf 1022420478901846028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827491) (lf 1153030366190682132) (lf 827491) (lf 827491)) (lf 3195149))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 117659421818926) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 1022431475360464928) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1153030366995988512) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 963872583160873018) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1022439173955239998) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1153040264211398712) (lf 2056437) (lf 2056437))) (node (node (lf 12147957909) (lf 737285) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 8412679181188222074958) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987383320) (lf 8191029986742780477454) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 136904835801273)) (node (node (lf 6375612439) (lf 9060483162) (lf 6375612439) (lf 6375612439)) (node (lf 68723570860085) (lf 1022425976594284558) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497435301) (lf 8191147084731138834454) (lf 130307497435301) (lf 130307497435301)) (lf 3326231))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 95665833852974) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1022435873675477028) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 1153024869706203172) (lf 8523735143) (lf 8523735143))) (node (node (lf 927820697673220230) (lf 837765197128482862) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781505959783715618958) (lf 125358150811726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2007257) (lf 140754334302278) (lf 2007257) (lf 2007257)) (node (lf 8389599349) (lf 8560289153779092930622) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410069) (lf 1015813) (lf 3825410069) (lf 3825410069)) (node (lf 16577405079) (lf 1035945568885227606) (lf 16577405079) (lf 16577405079)) (node (lf 53332690034767) (lf 1153022669206519822) (lf 53332690034767) (lf 53332690034767)) (lf 1711436586065756220)) (node (node (lf 6509830169) (lf 8322285573) (lf 6509830169) (lf 6509830169)) (node (lf 140200551866543) (lf 1022425976996937748) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 7010483408616565243930) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408175))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 12080611380) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 140752723427366) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248936169) (lf 1153024869840420902) (lf 17248936169) (lf 17248936169))) (node (node (lf 10805715087) (lf 98965106982964) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 1015898) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 140753059471464) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 1153049062854688862) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 125351037075463) (lf 1269787) (lf 1269787)) (node (lf 1405154423310975000) (lf 139646433460314) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6376054863) (lf 6789122476433113088020) (lf 6376054863) (lf 6376054863)) (lf 17249067257)) (node (node (lf 88255274378863047984037892) (lf 126452897906790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 1022435872735952918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016103) (lf 8191237158922709663770) (lf 16712016103) (lf 16712016103)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 125355869110316) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093574) (lf 1130525562596212762) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 7010609512704666730528) (lf 614443) (lf 614443))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 9150620987438333214772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 140754334187576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 1153035865627951152) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 1035945568885194828) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 1153025967607234572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956299961)) (node (node (lf 1548449) (lf 117656670388310) (lf 1548449) (lf 1548449)) (node (lf 94905178124557991190806554) (lf 1022431474018287628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 1153040261795479572) (lf 1859779) (lf 1859779)) (lf 3326221))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1044959918857977888) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1153040262600785952) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 963864887183458348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 1116994970491748410) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 1022425980218163268) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 1153029269363392572) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1089632) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 113256140849230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043033) (lf 8191048001141289992206) (lf 136903762043033) (lf 136903762043033)) (lf 9187586568371679461560)) (node (node (lf 1812127759) (lf 136348368306266) (lf 1812127759) (lf 1812127759)) (node (lf 103916399665325) (lf 140747018821646) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003056068993060733092) (lf 1153024868766679062) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211553))) (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 12550774955) (lf 102266661453876) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 140754334023716) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 8191291207615796346916) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 963865986829303854) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 139651802185806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449493) (lf 140752723771472) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 1153040265016705092) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 17046683653) (lf 5973155865) (lf 5973155865)) (node (lf 12819161239) (lf 1026938369496318038) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701911) (lf 1153025967741452302) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902529118)) (node (node (lf 1335331) (lf 139646903238752) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1044959918052671508) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 8191102050933888303130) (lf 1908841) (lf 1908841)) (lf 3309873))) (node (node (node (lf 1384583) (lf 3375481) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1026919677798481972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 1022424879364341808) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040730801) (lf 1153030367398641702) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456909) (lf 1035926879268028468) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 16643981408) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 8191029985643268849676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16712130791)) (node (node (lf 12550627475) (lf 136348368306252) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 1117019159747559526) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139652943757518) (lf 1153011674492731412) (lf 139652943757518) (lf 139652943757518)) (lf 3227907)) (node (node (lf 99517413531813) (lf 139646903238780) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 140752723296278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 8191327230915257237530) (lf 15638241481) (lf 15638241481)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 7600869300864496861228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1022408385213284378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150634525732254580904) (lf 8191093047033168429088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646725) (lf 3506553) (lf 1646725) (lf 1646725)) (node (lf 103915728511141) (lf 927840487606960180) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967695) (lf 1044959919931719728) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906513073) (lf 8560118009296671146032) (lf 15906513073) (lf 15906513073))) (node (node (lf 7674638256168252850316) (lf 1144013269854748679) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466531) (lf 15301836900) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 7231844329804901122060) (lf 135804653084887) (lf 135804653084887)) (lf 2089207)) (node (node (lf 10403094669) (lf 139647037456460) (lf 10403094669) (lf 10403094669)) (node (lf 16711622809) (lf 1022399588180606988) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 7969822183543728963604) (lf 53332690018385) (lf 53332690018385)) (lf 3178761))) (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 94564040409132) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1022408385615937568) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 8191210140623480274976) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 12483035194) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 1022439173821022268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 1153024871048380472) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1105996) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 136347495645260) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1153040261258608652) (lf 1777753) (lf 1777753)) (lf 141303956283609)) (node (node (lf 846764701211852940) (lf 1026938371845161046) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 140754333827084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 1153006177068728342) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277077))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 7896134300734210031662) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1022418281489170468) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 1153012775078117412) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 1026915281966759980) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 15301640268) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777875) (lf 140752723673156) (lf 1777875) (lf 1777875)) (node (lf 2056403) (lf 1153049060572987452) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 15435874309) (lf 14429642899) (lf 14429642899)) (node (lf 12416606375) (lf 8486529207877977800782) (lf 12416606375) (lf 12416606375)) (node (lf 12765696389844703002698) (lf 1153009475066789902) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1040507)) (node (node (lf 6375858203) (lf 139647037456474) (lf 6375858203) (lf 6375858203)) (node (lf 1564735) (lf 1022407285298987028) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1153030366324899862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861))) (node (node (node (lf 335877) (lf 3359083) (lf 335877) (lf 335877)) (node (lf 12550758563) (lf 113261777895476) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1022421580158320678) (lf 1695823) (lf 1695823)) (node (lf 1958063) (lf 8191147093527231856678) (lf 1958063) (lf 1958063))) (node (node (lf 2214731789) (lf 12080701492) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227708629008) (lf 136353804124246) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1098997070428668052) (lf 140751984681048) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007269) (lf 1153043563685855302) (lf 2007269) (lf 2007269))) (node (node (lf 10805780629) (lf 117656670355532) (lf 10805780629) (lf 10805780629)) (node (lf 1107989974287270054) (lf 1144031961553010774) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232909938767) (lf 1153040261392826382) (lf 52232909938767) (lf 52232909938767)) (lf 141304358953183)) (node (node (lf 11476983971) (lf 1117018060839911524) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1022407285433204758) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 8191183115727181119514) (lf 66527500738601) (lf 66527500738601)) (lf 3277113)))) (node (node (node (node (lf 548871) (lf 3260743) (lf 548871) (lf 548871)) (node (lf 10846892702916925472774) (lf 102266124582956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 1022421579353014298) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 7969786161343779700768) (lf 892971) (lf 892971))) (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 130304812916909) (lf 98962489688116) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439662223) (lf 1022424879901212728) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248690353) (lf 8191210149419573297200) (lf 17248690353) (lf 17248690353))) (node (node (lf 3422724115) (lf 102263507484730) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1153011673955860492) (lf 122609976631495) (lf 122609976631495)) (lf 2039929)) (node (node (lf 1269901) (lf 113258758144078) (lf 1269901) (lf 1269901)) (node (lf 1531963) (lf 1022408384273760268) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315920) (lf 1153025968144105492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293449))) (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1130507970812559392) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 1153029267484344352) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 837764092583575559) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 12483264570) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448521) (lf 140754334220348) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 7969930289725995352120) (lf 679987) (lf 679987))) (node (node (lf 1243022086067363844) (lf 14362386518) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101716973740181) (lf 8322285644) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438467608) (lf 5903633721598635327502) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141303956185305)) (node (node (lf 6375612443) (lf 1117010364392734806) (lf 6375612443) (lf 6375612443)) (node (lf 9224227823600260169882) (lf 1022408384407977998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644005) (lf 1153009475603660822) (lf 134705812644005) (lf 134705812644005)) (lf 3211543))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 1026916379263713326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 1022424878559035428) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 1153018272636338212) (lf 1941677) (lf 1941677))) (node (node (lf 113811198713999) (lf 1116987274514333740) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 17046683724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728661) (lf 1022439174492110918) (lf 1728661) (lf 1728661)) (node (lf 1728691) (lf 8191291221909447508030) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 16644087928) (lf 3825410071) (lf 3825410071)) (node (lf 16577454265) (lf 1144027563506499662) (lf 16577454265) (lf 16577454265)) (node (lf 104576584825607806998102042) (lf 1153011674090078222) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056379)) (node (node (lf 6375858191) (lf 126450683084805) (lf 6375858191) (lf 6375858191)) (node (lf 8523341871) (lf 1022420479438716948) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 8560289131788860375062) (lf 128108608413863) (lf 128108608413863)) (lf 3440941))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 33538124898341) (lf 125356405981236) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232238784527) (lf 1022435873809694758) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718415) (lf 8560118003799113007142) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 98964972716084) (lf 5436088337) (lf 5436088337)) (node (lf 11879686313) (lf 15301640282) (lf 11879686313) (lf 11879686313)) (node (lf 52232775720983) (lf 140752387334238) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 1153043564356943952) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 6443073543) (lf 14563942553) (lf 14563942553)) (node (lf 1107989973884518550) (lf 125352647884890) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6376087631) (lf 1153003977911222292) (lf 6376087631) (lf 6376087631)) (lf 9445881521099734106302)) (node (node (lf 55528894308389) (lf 1117019160351539302) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 1022424877619511318) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196222757233557544) (lf 1153024869035114522) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 117659287601196) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 1022431474957811738) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 7969822190140798730272) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1026919677798645812) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 1022439173552586808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153052362329948336) (lf 1153030368069730352) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10403094675) (lf 102263507599418) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 113256140750924) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976533143) (lf 8191201122429109239820) (lf 122609976533143) (lf 122609976533143)) (lf 13872496543863466033208)) (node (node (lf 1319061) (lf 113258758373454) (lf 1319061) (lf 1319061)) (node (lf 94905178124558541550665754) (lf 1022421578413490188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 8191291198819703324692) (lf 843875) (lf 843875)) (lf 3244301))) (node (node (node (lf 1597603) (lf 3293529) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 11677679662) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1022435873407041568) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 8191291205416773091360) (lf 2056395) (lf 2056395))) (node (node (lf 42334217707533) (lf 94566926090284) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 1116994970223067194) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 1130525565012131902) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1153043562746331192) (lf 2007267) (lf 2007267))) (node (node (lf 1253525) (lf 1089626) (lf 1253525) (lf 1253525)) (node (lf 103915996881045) (lf 8486466157483194499150) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 1153003977508569102) (lf 14564384969) (lf 14564384969)) (lf 9445854497302812360920)) (node (node (lf 4228128783) (lf 125353251864666) (lf 4228128783) (lf 4228128783)) (node (lf 68723570860077) (lf 1022431474152505358) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705543946405) (lf 1153018271696814102) (lf 134705543946405) (lf 134705543946405)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 95665833902126) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1022439172210409508) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 8191210142822503530532) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 11678031918) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 126457662455886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777813) (lf 1022435876628267088) (lf 1777813) (lf 1777813)) (node (lf 8121131109) (lf 1153043563148984382) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 1089660) (lf 5972893717) (lf 5972893717)) (node (lf 12819259559) (lf 1117010363385856086) (lf 12819259559) (lf 12819259559)) (node (lf 69825498701915) (lf 8191201123528620867598) (lf 69825498701915) (lf 69825498701915)) (lf 1711436586065690684)) (node (node (lf 6509830161) (lf 8926494816) (lf 6509830161) (lf 6509830161)) (node (lf 17114325167) (lf 1022431474555158548) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 8191075029336124031002) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211569))) (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 139650057355316) (lf 33538124849165) (lf 33538124849165)) (node (lf 100948774286038799349235726) (lf 140754334040102) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040927441) (lf 8191210143922015158310) (lf 16040927441) (lf 16040927441))) (node (node (lf 11879456911) (lf 1026919680013271092) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 17046683738) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 140754334580840) (lf 65426780905495) (lf 65426780905495)) (lf 8523800663)) (node (node (lf 6107127827) (lf 125353386082380) (lf 6107127827) (lf 6107127827)) (node (lf 1405189058262892584) (lf 1144039658134208608) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8523604055) (lf 8191075026037589147668) (lf 8523604055) (lf 8523604055)) (lf 17249059064)) (node (node (lf 88255274414891845003001860) (lf 136348368339064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755716) (lf 1022439171270885398) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257865) (lf 8191246166121964421146) (lf 15638257865) (lf 15638257865)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 126455380754476) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 1044959918455324698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 8191201133424225517600) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 12482871354) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 1022424880169648188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 8191327243009885143088) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 102263507877946) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1117010363385823308) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 8191246158425383026700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775456473)) (node (node (lf 12684796045) (lf 117656804606038) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559987) (lf 1022435872064864268) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859747) (lf 1153043560330412052) (lf 1859747) (lf 1859747)) (lf 3244303))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 136351119769646) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 140752723378208) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1153043561135718432) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270329483268) (lf 94566926204972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 13825065036) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728707) (lf 1022431477776384068) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 1153030368875036732) (lf 2023651) (lf 2023651))) (node (node (lf 5838675991) (lf 1106016) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 113258019897422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885001) (lf 1153006176531857422) (lf 16711885001) (lf 16711885001)) (lf 9445854497302006923448)) (node (node (lf 4228079639) (lf 136348502523994) (lf 4228079639) (lf 4228079639)) (node (lf 12685107381) (lf 140754333843470) (lf 12685107381) (lf 12685107381)) (node (lf 9003074083391570215076) (lf 8191210135125922136086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321))) (node (node (node (lf 139271) (lf 3211625) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 7600896326860307644468) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1022413883576811558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 8191327236412815376420) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 1026916381612605486) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842879528) (lf 14362034262) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 2007237) (lf 140754334384208) (lf 2007237) (lf 2007237)) (node (lf 7852564533) (lf 1153043563551637572) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 17046741118) (lf 10268893333) (lf 10268893333)) (node (lf 16577454247) (lf 117656066457686) (lf 16577454247) (lf 16577454247)) (node (lf 6510338135) (lf 1153029266276384782) (lf 6510338135) (lf 6510338135)) (lf 14093884496544902529086)) (node (node (lf 2617548835) (lf 139646433230855) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 140752723279892) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 7231916395095520575514) (lf 66527500755045) (lf 66527500755045)) (lf 3424565))) (node (node (node (lf 1646727) (lf 3408249) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 1116991671688069172) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945543) (lf 1022425978875985968) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248919785) (lf 8191291208715307974694) (lf 17248919785) (lf 17248919785))) (node (node (lf 14026940557) (lf 1116991672560844852) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 1015904) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1153003977374351372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16712130775)) (node (node (lf 12550627467) (lf 136348502523980) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 124805308178464) (lf 12416622761) (lf 12416622761)) (node (lf 14967029966) (lf 8191102047635353419796) (lf 14967029966) (lf 14967029966)) (lf 3293443)) (node (node (lf 125906229469349) (lf 139647037456508) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1153040262198132762) (lf 15638241449) (lf 15638241449)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 810742496966901804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1022413882771505178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1153011675298037792) (lf 909421) (lf 909421))) (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 963869282344288308) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 140752723509296) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248886993) (lf 1153022671488221232) (lf 17248886993) (lf 17248886993))) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 139653278580836) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 8191075021639542636556) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975)) (node (node (lf 12684845205) (lf 963883579015348302) (lf 12684845205) (lf 12684845205)) (node (lf 136901614280873) (lf 1022401787203895308) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690018337) (lf 8191201126827155750932) (lf 53332690018337) (lf 53332690018337)) (lf 3211529))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 927836089560449068) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1022413883174158368) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 1153025968949411872) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 98965106622469) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 125356808634426) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 1044959920737026108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 8191210153817619808312) (lf 974899) (lf 974899))) (node (node (lf 1243006692703223812) (lf 13825515598) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568025198314593222676) (lf 8322236492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526963769431) (lf 1153043559793541132) (lf 66526963769431) (lf 66526963769431)) (lf 141303956283577)) (node (node (lf 2214813719) (lf 1035945570965700694) (lf 2214813719) (lf 2214813719)) (node (lf 9224227824150620029082) (lf 1022399588314824718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 6936696430122569564182) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293461))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 8486430111093989425198) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1022420480512458788) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 6789194542823244169252) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301985295) (lf 1026915279751708679) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 15435874380) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352197) (lf 140754334285892) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 8191237178713918963774) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 15436128358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416606359) (lf 9150611994532729618510) (lf 12416606359) (lf 12416606359)) (node (lf 12765696389844703002650) (lf 6125057700878335901710) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1007707)) (node (node (lf 4228046863) (lf 125351037239301) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 1022408384810631188) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 8191291199919214952470) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407))) (node (node (node (lf 204817) (lf 3391851) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 117659824472116) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 1022424878693253158) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 8560081975002093977638) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 98964972601396) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 14362312790) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 140752723837016) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1153049061244076102) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 8926216268) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287270038) (lf 125351037239386) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364451415) (lf 1153043559927758862) (lf 69825364451415) (lf 69825364451415)) (lf 141304358887647)) (node (node (lf 8338730055520019054755) (lf 1117018059967332359) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1022408384944848918) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 1153022670011826202) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309881)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 7600896322462261133356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 1130507970409906202) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 8191147090228696973344) (lf 909411) (lf 909411))) (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 1035926877187555380) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 1022425979412856888) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153052362330144976) (lf 1153025970023153712) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5570207763) (lf 102263641702458) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286643) (lf 16644014200) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976631447) (lf 8191102043237306908684) (lf 122609976631447) (lf 122609976631447)) (lf 66527500640313)) (node (node (lf 1548443) (lf 1026933973798649934) (lf 1548443) (lf 1548443)) (node (lf 34638710399003) (lf 1022413881831981068) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457315872) (lf 1153029266679037972) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326217))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 11677564974) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1022424878290599968) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 8191246169420499304480) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 11543814188) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 139650460008506) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 1022424880303865918) (lf 14027448465) (lf 14027448465)) (node (lf 111830139851395718072385586) (lf 8191291218610912624696) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147925139) (lf 14362001415) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 963883575995449422) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900403601495359512) (lf 6936651389728249266190) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141303956185273)) (node (node (lf 2214780943) (lf 117656804884566) (lf 2214780943) (lf 2214780943)) (node (lf 1548349) (lf 1022413881966198798) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 8191093041535610290198) (lf 128108474179749) (lf 128108474179749)) (lf 3277079))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1035923578652672046) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 1022425978070679588) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 8560118002699601379364) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198697611) (lf 94566926483500) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 13825163342) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14161584277) (lf 1130525565549002822) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056518695862450) (lf 8191327250706466537534) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 16643981319) (lf 5972893719) (lf 5972893719)) (node (lf 12416508055) (lf 117654187360342) (lf 12416508055) (lf 12416508055)) (node (lf 1826911) (lf 1153012773601722382) (lf 1826911) (lf 1826911)) (lf 1711436586065756268)) (node (node (lf 10551960982613441822734) (lf 126452763508832) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12819325103) (lf 1022421578950361108) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1153043560464629782) (lf 131407143297191) (lf 131407143297191)) (lf 3457325))) (node (node (node (lf 598041) (lf 3482023) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 126455917625396) (lf 33538393350181) (lf 33538393350181)) (node (lf 43435743043599) (lf 999890383385903142) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718383) (lf 1153022670817132582) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 98962086723591) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 15435874394) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 140752723886174) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1153049061915164752) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 9060483148) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 126452159529050) (lf 1515577) (lf 1515577)) (node (lf 8523604059) (lf 8191048004439824875540) (lf 8523604059) (lf 8523604059)) (lf 9445881521099733975230)) (node (node (lf 55528894341157) (lf 1117019160485757030) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 1022425977131155478) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257893) (lf 8191210137324945391642) (lf 15638257893) (lf 15638257893)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3359055) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 11543461932) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 1022435873004388378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 8191183119025716002848) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1035926877187604532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 1044959920468590648) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153052362061512880) (lf 7969930285327948841008) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14161191059) (lf 102260621656071) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 117654187327564) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 1153024868095590412) (lf 135804116066455) (lf 135804116066455)) (lf 141303956300009)) (node (node (lf 12684894349) (lf 1144027563976278094) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550600218) (lf 1022424876948422668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876195) (lf 1153035863748902932) (lf 1876195) (lf 1876195)) (lf 3260685))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 11677728814) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 1022439171941974048) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 1153035864554209312) (lf 2056363) (lf 2056363))) (node (node (lf 9887652990688889487364) (lf 94563100622855) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 102262903619642) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 1044959920871243838) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 8191210156016643063868) (lf 2007251) (lf 2007251))) (node (node (lf 12147957909) (lf 737287) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 963883578277150798) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885015) (lf 5903651735997144842254) (lf 16711885015) (lf 16711885015)) (lf 9445854497302812360888)) (node (node (lf 6375612431) (lf 125353386082394) (lf 6375612431) (lf 6375612431)) (node (lf 68723570810925) (lf 140747018625038) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 1153022669743390742) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408159))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1035923580129165358) (lf 11745468587) (lf 11745468587)) (node (lf 113263322349706) (lf 1044959919126413348) (lf 113263322349706) (lf 113263322349706)) (node (lf 7449927727) (lf 8191246171619522560036) (lf 7449927727) (lf 7449927727))) (node (node (lf 927837190414786694) (lf 11677319175) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 136353267253326) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 1022439175163199568) (lf 16443449541) (lf 16443449541)) (node (lf 8121131061) (lf 1153049060707205182) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825475609) (lf 1015815) (lf 3825475609) (lf 3825475609)) (node (lf 12819259543) (lf 117656066408534) (lf 12819259543) (lf 12819259543)) (node (lf 6510338139) (lf 1153024868229808142) (lf 6510338139) (lf 6510338139)) (lf 14020088513050675347516)) (node (node (lf 1297089471455625232) (lf 8322285575) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139650796044462) (lf 1022435872601735188) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076843046387410583718) (lf 1153009475872096282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244337))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 963869282075770932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 1022418282294476848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040927409) (lf 8191237165519779430438) (lf 16040927409) (lf 16040927409))) (node (node (lf 14026940559) (lf 1026919677798285319) (lf 14026940559) (lf 14026940559)) (node (lf 3557187619) (lf 15301640288) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 1152999579327774732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986798679)) (node (node (lf 6107389979) (lf 126452763508812) (lf 6107389979) (lf 6107389979)) (node (lf 11511308765289616048152) (lf 126452159529056) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604047) (lf 1153009475469443092) (lf 8523604047) (lf 8523604047)) (lf 3162371)) (node (node (lf 99517413499043) (lf 136348502556792) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 1130525562327777302) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 8191291202118238208026) (lf 15638257833) (lf 15638257833)) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 136350985551916) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 140752723329050) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 1153024869437767712) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 113262180548666) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1130512370738184252) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 1153040263674527792) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 1144016568389681159) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 117656066375756) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 8191291194421656813580) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775456441)) (node (node (lf 1220749) (lf 117656670437462) (lf 1220749) (lf 1220749)) (node (lf 105016045559979) (lf 1022439170599796748) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069)) (lf 3178773))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 11677958190) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 140754333990944) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 1153049058693939232) (lf 8389501029) (lf 8389501029))) (node (node (lf 11610988683) (lf 94564040146951) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221903) (lf 14362001484) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 1022435875822960708) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 1153035866433257532) (lf 2023635) (lf 2023635))) (node (node (lf 10256777027746147745798) (lf 15301910628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857884217955877012) (lf 1144027563506221134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711884953) (lf 6936696425724523053070) (lf 16711884953) (lf 16711884953)) (lf 9445854496202495295672)) (node (node (lf 6375563287) (lf 8926494810) (lf 6375563287) (lf 6375563287)) (node (lf 12685107373) (lf 1022399588717477908) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 1153025968278323222) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 204807) (lf 3260777) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 8412553066105004310580) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 1022418281623388198) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958119) (lf 1153040262869221412) (lf 1958119) (lf 1958119))) (node (node (lf 2214731791) (lf 1035923580867362862) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 14362083414) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1613973) (lf 1022439175700070488) (lf 1613973) (lf 1613973)) (node (lf 16712114405) (lf 8191291226307494019142) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780631) (lf 17046683655) (lf 10805780631) (lf 10805780631)) (node (lf 16577454231) (lf 1144031961552781398) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701903) (lf 1153030365788028942) (lf 69825498701903) (lf 69825498701903)) (lf 14093884496544902398014)) (node (node (lf 11208532131) (lf 139647037456480) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 140754333892628) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 7674638252865355120666) (lf 57731273498697) (lf 57731273498697)) (lf 3473717))) (node (node (node (lf 1187973) (lf 3424633) (lf 1187973) (lf 1187973)) (node (lf 103915728511147) (lf 8412643138097551884340) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 1022431476434206768) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906709713) (lf 1153035864956862502) (lf 15906709713) (lf 15906709713))) (node (node (lf 11879587985) (lf 1116991671687872519) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 17046683744) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 6493947545257412608012) (lf 122610110882003) (lf 122610110882003)) (lf 2040055)) (node (node (lf 102264984453258) (lf 8926494796) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622745) (lf 17181925475) (lf 12416622745) (lf 12416622745)) (node (lf 17047478486) (lf 1153018271562596372) (lf 17047478486) (lf 17047478486)) (lf 3416479)) (node (node (lf 125906229502117) (lf 95669054717996) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 1022405086678351898) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 8560289133987883630618) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p29808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce439b86030c0217cc3a5874d0a6e2d9c4e58b5b0126159c1778cf1078615ec09c8b289e83337435986bb0e6e17cc30086030e721d2c31a862b0b1233c429b84d50af62ca40498f4100a6125a594c6c70c6a18ac3a686b300ee03d417784970786106419e8035040527260ab86010c061a2c644823301d62724386853709a2331c594855b0aaa2d42594c03f0e9633c42bd848308fa2ef4669804b08423d824e4cb2913913fbe35986bb03e63fb629f87389fd315ec20d8cf108d2334a5bacfd90e962c1a5a0c537136f15ec67849b5936e26d404949c99392272c04948579e7a1e1a0f9c1f30c023f643a688571682322434587bf07020f0c177828518b6089463a83851e892d06113822d18ea316c1988f5896531d2c2578b4116ea2ca47c18b6690af07cc39986011fb2215c7f48feb833630fa7f4cc8901d633a40ac81a117be00ec67486c50d66139402383fb07be334c0c78051084a3084039810b0f171e2c093886d0f493d762998b7f80e63d7441948579fb207cc34587bf16fe2c141d7885692e325c43c44fe7885e05642c5853309563f76418897190f2207a42bc7330be6180412585db0e82250c58088571136222c3a987550db63f7479d885d85de024a42bc74b160e1bcc3298aed0d8a1aec42b88990b863ef41fe854f0ace146457047bf99ba011c0208cc7174a116c4b841f39fb21aec31586b30e1a1a443478735048e040c221816f19ea3f9c135828b050a2e9462d803904623fa42f6885d11121efc0f981dd18ea24fc7a24fe9884e10b46698cc700b2011c0494fe78e9a3f961c083c28f8321e43e04fd98d8618ac3a686b30bf23f6434885b9050a0f0a7f1c0f701253f860d182989fbf05bc0494b378ad62cda7eecb051fb7191c50d4fd98d861aec37185f90e6e0cc42dc4fd784a60ed41cb4fd585ce19941684fd3872e3f3c2a64fd186da0d9408c8161028d3c1e1df8f069f1b1d2c3378f8c9f9f1fd43fd88429f5703fc0ec4f2b9f561db2413c881104d219e7958866903b213440e4fcd82de091c08180929f971fec3fa485b90de216a7e4c4130ba53f1e44c87eb0ebb1d143ae86a707253f16796888a9f8712d42a885449f831d240bb85570a913efe4478848902f226c40b4f6d8b2a3db27dec6f30ca61d6a7ddc0f501a53ee620085c29ef7212c7bd4fb7848e0e2a7dac51506d93e16220809290cf20ec4338f848f6b221c3da4fb39eba01ca7d8c7bd0fc721e43f14835906a1f9e42287e69f5f12d427c4fad8b9a18127d5c6c107493ea6434861c9f4f19843b54fa58e061daa3bfc77f11193dd63a3844f0c8a3dd241cc2610c751e0e3a3884b1ef620e43ad87830d36222c3a74fa3913620e27bdc7470a92151c3098f7a8ec31d143b04fa1909216427cfc4131df13e7632c876090971d0c44c889d0f061dfc445883b1f391e063c0884a9ebf01cc7af837a9f3b15242a3860b0d3e1d3a7c7c6471f1e1d6a7cdc4bd097e00da7ccc24905e11486385836c8a37148435f851a9f2f198c31d4f9588aa114c01b4f938e8a1bcc329875c8b8f16542e34f918b3219a420987070bb13e3e7b887549f1b0f4c3b64f8b87aa1db27c4c5990b3a08827c3cf010eb53e162a286a90c39219630e888b11362192420c78110813e0e3228f1f8ad61d147c0874f11161e0c41c88991e3d3e062b584510cb21d1434d869f0eb63df42a24f7f911e20ea7becf2b10750f9e05783e7024200da42cc859113d3dee352875a9ef3166c2ce80369eef1bd42b8875a902b21bc40a4f75913a1dfc41d88990f06222c3a7869f0a893dce3a2875c9ee33d9444c4859910221627b7c3bf07493bfe77f861c9edb10042e3475b8e8a1d6a7b5c54508be20e444d88129ed305bc1c54f6790723d9644d888a9ec7036406b802b010e051a7b0c37900e63d7e3f28f5d90da1e2a7adc3070d9e04741b345cb87be105a15cc0570b960ae41104f59808a08e40ef8204868300fc0aa812c866f0cdc35c83409eaf22243dd406580d2019404c80b69eab0bf41d24f538e16051a7a8c2fb06cd3be63848ef889ff13fc28286ce9e9f010c0b380929e9b16642e7863a9e97077c1014e3188f212c2715c23b04720a5a714ce291c6210847154e29884e10b47144487890e0f8c20a4f498e9a096c31d4f4782de111c7a240018022000413781f09e8b015c11e80929e87144c28686ce9e83016421d80929e7f16643a587010d9d3cf644487be9e770e242fc8a6c9e7305ac0ec4807910e201a79bc7431e6a15241ca88390d421d5e3c1888b0ead3cd63a187eb0fe61e0c3c0888b1082151c2a4869f0c161d5a799c25b053a06341d54f31888a024a797c6af072621d444087ee9e5b226c3f54f2b8efe2272794c4a1089a117a786c5930dba190c7864f2785fa0cfa792c5970b6d3c8e38586ce9e4307a416b82769e3f1d1432c84510eb61a942a24f1d887e1cd278dc17707353c6677d88469e2f1d5430683929e2b1b6c32383b70ea13c4e3a2875f0ec21a6c30387509e2322743f6c88f0fd93c3e17a83929e1b07bc2d34f0b89421632784c745107220ec3c1877f111622743a786070eb53c1e12d83a89e0b05dc12a85470d5a0e6a781c7450cb609443ae8f018c3a227477fc88f10cd3bf63a38177072d3bee44d88989df31664335821f0bb13bde38287709deb1564226840108e5) (ReplayFast.packedGroup 6 0x1d343fa86410d6626fc4fd891d13e2233c22782530ca61874434886f107e113c7e089d4906314dc28c46b38086011c3a587410d8a1acc36c84e50a6e20c446888bd1182232445d844f0aaa1bcc7848fc290630104022883090ab21bc42a48319912316c1388ba48feb260c4bb890d12fe22d44b386f30ca60ed43fa896a8f431e840ed47f58aaa3e3a3d0c041008e248466e8cc708b62e923c4c6530b8518d643c878900e514c6254834192e201ca0edc3410d661aec79d85430c0618ac46d869503e61fd431a8b370be6176c2cf87410d8e1c3466e8c3f0a621ccc3d080930a76058c0b48bdf1fd2334c2118ff300762ff40268c9b02ae3374076862b0d2a31d413582e71062076c7fa8c5b045e0c7442bc07310ae07c27fac6c70d763d641b44ff38db218fc2c9833d067607a41d785a50ea23fbe4298881112131d63a68c749fd32f7c01d80ed0d8e1d343598419006a0f7c663842910620b9c101833d18eb0f0c5988cac90632ff40268c9b02ae088463a82291ec11e8607a82eb177a1d2c3a681b507ae32e2298ccdd0d661aec59b8c3f01da1c34674842f02b2162c254881f095721e4418853286831acc35d8f3b0a86180c31588db0d2a18d459b85f30e1a119466e8c3f01da3fa439c8ce902b2162c1a0841b1fe603d47f7434199ba33a421784650d8a1aec2738531106220bc43c8889103e1e8425583411fe6147c07a8ff182c2024a1a0c4170b9600bc663845b174a03ec06181a3050e067c6568c5b17be0c841a04fe999ba3fa429d809301ea2ef47f9846d0a0633c27f4ccdd08ca1d2c7f44f57856a088259bcb2913921ce23d5c8870f5527260b589c88c6b18ac31a805300b2125c59b87331eae3fcc7f84873911e21cc3574ff399ba334c2358bbc9fe31b1402a80590d76147c4c38ce909de334a7abc05517f9236e2a18f3b1eae236a598cb31141a0ecc5004b31876a0edc52d48db8d761acc59887390d16180c46d8fef870a024a3c5c78b00e5236e6748c890d8a1aec31b862b00aa014c02b805917fa2ef463a82cf19a6147c15284ef11b53f667ec81271fd720bc7f2c8890f413d5e79d81f30a861fd4598868b0bb6036c07e810101ee3d5a7ecc42b0a653d5e36c863f0b261d046448ce9187e2e945de81590072025c025874f112621bc42a85a50b4608b4138842b1e8301cc05b8cf598c61e1a5b3c83110f22d063de81d696632d0425785370e962cc25a0c7330c0614fc0498b3780ae015435d86c706d12cc62bd8b2f99e21d2c597856b8ad615442a98555167115ae2b58b430aca2d7a2b5c5670ad62cc2597c74b165e2dac2b8cb3b0ae22d3a597c74b10ce15665ac8559167d219e2ad855f165d1fd62a186031e761b1c35d862b0d662d9c34a88670e721fd459b8ca90d761acc39c874b095e2d0259bc6bb0d661ce459b84af195314fc0494b378d761acc39c8537166d327e3f187d68f273d5c3c94c4988321272433c62b16ce1a542a186031e7618dc43383c518920e1404980f705a21d2c3a68aad16260f2451f4c49878a1b1c35d89b780aa015c1b648678a86180c79d8867070a327a433c9b70c562d9c34a85430be607cc3a587410e9a12bc5898af3155a28845858afd15b2194c37982530c86155422888670ec526de2a187330c562d9c34a85f30c0607cc2cf8f3b0c6e0e1464f80fd053626dc14c4b658dba21d644088750d5d26de3a586c50d760cc41028035004e024c2578cb9082e0d2c28f8b37136d2d3643c8830966f1d2c59b8b73169a15945b24b3798922cdc5ab4c498ace15c459e4b678a8607cc79d86bb0d662d9c39c83850c061aec35987390702312464fc959012531262cf874d05de0824556874d0786288453983b103de31225b3cb670e962c4a631c8890f252d9e2a1868b0c063cec31a862b18c62da44e08b670a9e157c2ad8b3d16ae126429d80f50125318e57e855516cf33c43a585370afd2ca60b689c981fe024a3fac05500ae0da22a1c1f31e761b0c35d862b0d661a4434787371392091c08185430fea024c7a280590baa1efc4f945438a861fd6022804719ea316c2d08cc68a871b6431f81030d661aec39b89c90b26150a3dfccf518ea170466945438c561b0c35d8f450baa091c04980590e9a242c4a5854305ce22cc1da8fe516cd150e3a589610de6194c49c874d12161d0446c83c904aa0e0447283b305ea0e4c3f887ef0fea21bc44087fb10d221d4452861d0d5e150c3b141f39e761b0c35d862b0e9a1acc0f987bf165217e4348868f0b6e1cdc2dc82470206011c0498f4500b217544ac890b12962d9c1da83b3116607fc4724b679952318c2e08c9e96533cec3158b2916ce091c30186909e771aec31586b30c021a3c5bac4430e692d9e3df81f31e762c143a68cad16ce0bbc5ba4f3b8f7e07cc31b862b0e9a1a545828cad16ce03f414d8b75954e0ed450d4b67927e250c0494b5b8202024a594c7bf03e61aec35987370c0618046568b5b16520ecc5824b5b8e9a2a9a594c6c70d6629b419d8b05008618dc1da89431436024c17789cb81820a6a3dfc1f30d8e1aec3a686b3139217e465687bf0e72326c0b4833b17be0c6c53647bf8bf22c142fc87be93931aec359873502de1cda3dfcf3b07662a9a0f9cfeb0d661aec0f987370e723f64582862b19362dd47f789c90d2a1efc7a086bb0d66)) (q (ReplayFast.packedGroup 6 0x3caa444c7491e35221e32a8ef491031654805487f8d7e33d243cc74b1f1521de3a688ce8fd71d243f547898b2a1e22438c0571ead21be12389c890db1d14663486b8e923f5a431c7471f85217e02a8f62800308b40004851888638c21cbc749072d168e2c985a28b8716542e141f5807a07d20f8c03d03e10fc601f83f087df00fc1f743f3807e0fca05dc039017502de01c80b6817300e405c40bd807202f209fc04d027d04a601d81288193012c064420f809e083a108c04f04210836027820c825b00ec09643f5807e0fd2109c04f042504ae01d812a824f00ec093440580a21012203c051080d100e028840288130144204475f8e8a1d7a2e2c5950b89213644788508f1b226c3c648239136208a401c86d10051f0e43687c28f2f21b43cb482190da217a3ecc86d0fb120364368820901721b4406477b90f21dea400c87910011e8e43c87a28ff721e440547d18ff61f42415c84d10551ee642687b890c321bc7d44853910221fa3eec8810fb9201644088528ff31fe440248458ff2218a41bc7f9106d20463fc88108fff211443047db908a1f6a3e5c8450f951f1642287c48ef322243bc47c791121ffa3bbc8870eed1e3e44387c68d5f21dc357478d90e21aba30ec86b0c3901ce3c780728f0f1e3403947858f0e01ca3bec78500e500663be80188ef71dec00c47798ef2006241dc56f079605dc1ca86ad0e8a0e5c30d86a70c2a1d8c44e888f107615327cec7451f390e4e3a4839287371d241cd43958e920e521ccc74907311d3e3a1874e8eab1d0c3aa47638e8a1d8a2a4c7470a9115363a3854c8a8b1d1c2a245478e8e151a2a5c7470a9516962c985a48b4f164c2d3500780b2401a802c05320093c763268f1c924f1d2c49347f58e961fd27ddc0531f751e862cc87a09e0f1d347834fd584ae3f527d3c74b1f4d3e963a58fa49ea701547a942b984760ae22e5c0590b953dde32c8f769eab1d347aa448780b2121a7a5c2391e95088602b82208833016420c441d80b2107220bc059082d105602c84148837016420d476f8e961dba3b6c74b0ed91dae3a5876a8ee31d2c3b84ef78e963bda101c04504050eb63a683ac83cf16740f343e98b360fa206ac05301a9036602980d88bb316642ec414780aa051a06bc05301ad034602980d081a7014c06940c38082030a2dcc5970b7116ee2cb85ba8baf16642eb45d58b3217522e9c5990ba508060228200841301141044205808a0812103c045040d0fee02383fa874b1d341d243a78e9a0e9a1d4c74d07510eae3a683aa9e2b1d0c78a45bd8b2e16f2804c0532011400e3a190029ff71d0c7fd4f65808a3d922a1c64b0a8527c632689f09f13015c7c44d0d84e609bc68647778eee0062298c4230a61406e06880a9203302ac31d50178832166c1f286cea02b1b3c091900ca02718cc13382650d9e404626084c3006d403e70f8ebf0b163b02806c63320193f660aa803f1fb1403631880b11ef1402e32985c4a01303dc23d9004a00f0f8c20b50058156034a3abc599043e1d5a801c7470e922ada800c6df0bf21cd27ffc64303de09da7fec5630ade2da27fdc7470e8a2dca7e4c6fd0cc616642f98fc89ff3016428d4ff78b3a18cc10282989feb113425084769fdb1b847f64f1d85de3c3a1c1c385070516de36f8f1d0b6d3fa637e86e10a6e1ce252bc65b0ca6295a624c02f08aa312239fc4bb09c91cf639e86b10e7d3f1e0b181610e710e0e1c180929f7f1bfc30183830e6d3dbe7028d75063a385a7b2c07b004e081279dc6e10a7a1cd2787c663095e1a526a5c6630c0212b43474d498db209546a3c3c91a8d22367df888c9a8f196c64dc743193533d635b85010e71334e36c863f0ea31d0c3a849fb8b321d5a427c25b05310086010884e924f1be43fa4021804227c44aa80470a860114186893f115e0edc0f7892713f531d637c8f8c924f00840ed826106060f3c1d2818f07591f7e3ef87cf90de1f3a460ce531b120c7475240218042213a44cc6630d21213e4b888e08ea71d0c3a947eb84aa3c3a3abc5f30df61e8203ac27f0c7500860238543127e1bfc4aa830d00fe020c0ed875705e2334c01083c3008a22bc1db81ef1ca5008603f808305e21b6c63a895d115e07bc46a83cd0c7e1d0c4a386f311aa196c0418075003e08842c9807f0036034401085db0b4a213c44d88990fd61d8a010c94700ea008402280850d22198c4938417018e2302669c5f30cbe1a4263ac3d10fe91fae2b789348eaf255431f86ff0db61d0c0ed87eb0fea257446a8c75120e0ecc12a82f507921d5a663c4b50ace151a64dc7511eca3f1a40dc86f103531d6181825b1edd316e2b3875a974b010c020801d003605fc0d247eb92aa0f1431f86db0e8623540f989070766095417a875787261d5c3f549718dc625c20f9c041008a07ca59bc043008a0bf41de833e93f70f0c72949f180820114173825705311f3613b885311021f324dfc62f0d2925c6021804505f60e0419e496783de311a48ec22518e1236e67a8072919f0acc15d83ac9183351c6a585c11a9122f63328261079e0b520f9c25b03e521a603f808305e11fd6330876c8f43197c2ea47418086011c27285250b19150e2cb85428d670c0c1b245438dbe17e42db41f3877e0a720edc1db008201142a181f30c6e1e8434582990d1617cc2c9874b0e82) (ReplayFast.packedGroup 6 0x3428d8c0e500720134084878aa35f19fc33a863aa35b1cbc1c551ab80e201b40348b6796ce14b28d4c733088e18148d485bc83db1f1c7f2807100da049c096801703da0fca8d4c733234f192c30251a590221eca8d1c3db07dd126e09284e4892b125424d51a180a201346e1519f8cce1dc216fc7870fb60b7a778c58b1de146761f7919b8ff21e6a8ccc08d0a81465e0438540a32b1fe43d45193884e18d28c8c7090cd6087c2ea436b845e00f4026814d1f650d8e1b586c106c5463e0aa810909de04fa8c6c70f06ed135e2a086e10df61b3a263c4c709ae1b3a8a9c0f122a5047e08f86cea317042409351898e3a18143838540a30f0bec367518583c608123e2c5ad040901be037806b00e207c43e287a70f32460e094800f016d45ee037806b002200548bd518186a60d1c367517f86b21b3a8bec795016d45ee05b911d024d45e60858126a2ef11f428a8414a2eb3f9409351738f8a1e9a8b8c7ab027d45be04384b0a2db0c1c01b516b860200da064c097019145a604f80f101a51d7677d8f2d0eb9459e36586bd06d145967b991639e220e4a8b0c2410409457e374813906760cfc8aec2430405456e2aa90b6a2b303fc79c4f85808e3e128abc74d22ab2cc45398a2107622ab28a9c09f018545462b3908ca29f287c1da8aaaa29b1ba47cd84e48b473fbc2d1514b8d4e0e4a8a4c2270425451e38485d8a28b10bc66c5143999631b42e08ce28bdb1e1c3ff85eca283181c3a7513f8de63e4c42c87889ec710d47b1513d83ba07c289dc287040544e65ed832118ad44de15d80f505e144d63238754a2671d3417e86e3075618cc36751318e9a0c0c79141eb85ee07ac192511b8606446a897c0f301ad44b6334821d0bb144ae0948fe50f5944a632d8762a24f06ec6a0512586060d9a447c3d3111d448e13090d6a2431b4c3a9511f86060f441d3511d8f2e1e9288dc3cf223309841d64461889e1182889cfb32225445e376875ea22b05cc1d55113906614ba873c6ff21cd444618183cf21a5443e37a875ea21b087c1b6510b8c8a1d52884c119028d441e35286130a89434e13090d3208540de1c09036a20b228c44a87610ebe181c881c69b0e9d440638283d10ed93bf612a8efca1ff0c0c36750e78dc6439a87ec6ed219943ee37486cea1e3210c4208fcb114643c287cc6690e0e104c2e950f38dda43ca87bc1ef0dba169287ac61b073543ce1e6875ea1e30f2c3b0875f0c2a1a9c1cd50ed879a43b2877c3b30fd543b632d8760a06f0bec81b48798e0a19bc43c50eb860a0882874c3c704aa2222873c3810e71439617d83810671438e12b829aa1c3095c16850df82ee0e6286ec1ef0645431e1e883030e0a431c3b650db8cde0f4c3b850d983fe0cfa86bc3bd1ea942e61de90b8a1ab04e48514f8d8d3e409a447c2611f1a223c36090d3831e0eb2868c44f1f813df67be8548a19f3e5431d50cd8e9e3dc43af507d8cd241f2865c6e71e49432630b8544a18f18bc862c3ad031e0e92861c09f006d4306323874ea17f1b6c813503b8c8a40ea85ec1ff0b7142ee38385d4a1730bf41d350b790961d7a7c5c65d1f1542d6374813909c942ce13383a8a16305dc1cd861b1f8142be36d87528c1318243a747f78fee1e8c094478d8f1a222a856c0c70cba3fd2855c6d3204d42a631c829aa14f1144063865d08ed223e3378261111d42967b38548a1471ba419d50a190822254813509f993e0b9284ec2fd067541261df904885270a4c31d509b9fca1e1284cc1ff0c9e16f284bc25305ea0e6278ccf190b1d425612d83a4a1270bf43675091911a163a1a0c431046e0d04253508f9082228c3af508d8dda1b4c83d508b8efe1d3a844c63f0db21d3a843c0a901b1421612d8f54a1070994840c2671f3541fe0fb8296a0fb104c249507b9e12151430586130e9e3dc43ad50799092211c3bf8efb20ef1d3c83ac6070eb541ce77d854520e3184c3ad506f9ee21d42836c1e3040141ae07b82d0872b0bd41d98394a0d30f7c20a5067a04e12847fbcff711290e563a88fc5072941960d38dbe9c6738dc719846b1a89418e6a98d690e1e3592830c7c707e1417e44a874ea0bb04647a9505b9efe151282cc3ef0ff201ca82bccf5092d17fe71d8e3309de36b22dbc5ff0b6d21ce439889ca0ab0c4c2d25053814e0342828c6e10a7a1ce2827c77f10f941360b78540a0971b542ee8712a093096c1d55047877a0eaa822c7870f960832821c2610749410681d8548a07f029c06c4e3f9c7e38ec3878e18a07b1e1c3ed82e29ed73dac779503b9ece1d4281cc6470ea140de371833aa06b1eac3be50338dca3c92818c0a71f7540be05380d2a05b113c431502b8cde3e92814c2f50735409e322874e910f128444350258da6408e3228ff320433d9c3a7501f81ee035a80ec81b107d406e3368fa4a017140c2a04ff78f0216327f9c4b51fcf113c2a24fd79a8a06c469a4fd388a215127e8c44f0a913f0e3c387db05c93ee629387109f5309541cd4f8f81ea035a7c5c25110c1125631684949ed73ad43878ef09ec70f7c20c4f5782ae3d82298c0510a613cce3a18ff29e571d247e94f1b8e8e3daa78bc7431f1d3c163a68f329deb0f1c7824e318e863c5a67ac0532035331e2cb8ff69893008c62449c9936e3f422dbc5970b6d233e0768fe691371bdc7dc488f8e96))) (q (q (ReplayFast.packedGroup 6 0x88401680d0a52308940ee81f4a51f1234817480b897614dc37084e4800b202c7d9800508054a3621a848d20d13cc60818f30a5170adc110802d01a94a2601f842b1f654a1e5e385c117a54a162778bf89c5738ac4388366a5072e6c2c58b9ca503338c2c38ceaa4ff029c7bc527d982e162c60a52778c6649da93dc38113cd49e602a805722cd49869308c4519160c845e54bb581be2ed293bc29d22c20a6a93acbc302aa30d2939c45b01d202f2938c18d03322ffa937c31b02a604a292dc34b17d9495e92b8cc30852336248ed25b123a315a936c321227949ae0ac815117ad49a6078809f01a1499e0729265813202da8b0c5970b3a4582931c0ef01c22ed2930d261179a0c645e2526186360c74623525f985230ac18d8bc2a4bb32842c58ca2a4b708c41158c40a4b300fc01e8c4ca4af10c42168cbc90af077442b5251a4a21e1292ac0e501da2e6a929c6350f0a1e548c1cfe5230549467f2812ca49f0ccc4f3524d99b2162c671524b809e012c5d65249813e0352923d247190a089c6385247846a08ac62e522588724892922ccdf186a30dc2c28c3299bf337c66a858719ad337e2c5858919bd490e5eb858b17a949065e984ef177d48fe0448087071548f60478091071548ee2cb859904961814047838a93cf165c2ce89e6a47311fc20b52378b4230ba91ac051009a2fba919c0eb1f8548c635e86c90b32166c28f851d08fa105a917ccf319ce1c3c64c522d8b2e16741228204a457120c8b452298aa2489e25a8546998f01fc04480fd0206331a911d22318491ffe3ff8786a44b16642cd85030831488e2e08c3085bf0a9416f521f99ce336c2c58c3ca43b10f41fd472180861c828c6cc5717b60c7464b517f988a168464650bd9eb20b32828c0fd09613eb635e86cb0b321674046816f04420da25bac6bd0d6a11145ba4b7f8f1e1df24f3c243040923fe0a8822b236115c63ac856b0ae121166668cdf09de2fd241ac2e70d211fa611d82208e4304540508f788bd31b9c85e45d188763eb2196c04d065a34d2271cb7f0a59133e1bc88350a5d0cb6028804f1abe353c82885cd0b9e1744271832d0e6a1c8439b432d97722ef40278d4f00a2357c82885d109c6173419684cf0bd235941ac8219098e3c942dd864f242917a6267859f009e353c1a78d5300a2357c82885cd1ad216fc02f806300c21c3c2f488450fd20de2267c32d009e353c1a78d5317722ef40288d5f20a2174427185cd1ad23d646a6918d1aca279c38788ff063a34a4267917ea31b013c6a7832d1eb235345dc8bbd00a2357c82885d109c617346b483590d9e131c264918c89c701446af804f1a9e41442e68d690ba20cb45de8bb90d721b941a78f591aa635342718d65098e136c8c6cd5d243e34a2828c32d009e353c0288d5f00aa2ef45dc836106b20d3c6a990510a12145c7f48d650dca3d648c68d4d09c635a2828cd53009e353c0288d5f1ec6357482886e10dca3d646a6918d1ad2138c2d08d6511ee136c3d3518d847e4632828c0511abe3d8c6a9804f1a9e2ef480b8091087210ec8288d6513ce486e7ac92152433193c79249e79ad235746a685bb13cd463621d860489c71b9437089e70e1e357447f84e30f4f0c74694432d809e353c0288d5f177a2ee4374921b0dd2013c6a780511abe2ef45dc918d065a05840b192191aa635942e6870f1ad10cb68c6832d0f4e1ba40278d4f00a2357c02a8bbd06c20d641a790171aa617346b4870f0a8235928c6c94f065b1e9c374830d009e353c0288d5f0012017c5de8bb90e1a0cb469481290f5220dc90e80511abe017c03184e70a1214bc6b2432d8dd248743748517065a3fa23d3c13900a2357c21d8d6908723594186804f1a9e002402f80611a5204a43d387e7069e46346a94fad847e3eb24f3c70f0b42279a910c8031065487e18e85a111ed487602a836106b20d3c39b85cd202d145e28885170d9d486e288851722fd4866047841907ca0d848bf52179ea645fa4a0c8e3116207bc4a0521583be0802909c3030e120d9a515c6db0db228aa744c30904ca0e9268ac5bd048a3c92393cd151ca209c4744471b8e361c9c367521181e6414a907c4b50a9948361e88ef6a35b092c0b591aca3b3476443d50fb897643ea905c6ff06cd40ee37a84b520f53fce81d8ff28d3341bc3ad46978d32187c34b489b8b2a226a904c15f028d481e3a78f671fa548163a79203a09e1c42900c70521fd170e2e1871107fa149428c4c5b8dea316a8ffc77f0ea12d0631a8b40a3fb1bfc87fc74d21fd45ae12c825d22d547ee12082f0a3f3039c16d80b718c61f528fbc10305e147d618183a4a3e717bc32f868e9f4b19847d251f1848a08228f7c44107f547b642088950ea947ae3a58705230d47a61298392a3cf15547de51e58e121b3a840c6cd238242041d551e383fe193c14b484d909a21f28f0c16d23bf04040ec51dd860204bc19d51db8d7e1cea8eccefb0eb5475e36d83b30ea142f632790bca3ab180c0108092a3a7046c08e87298e521c7436751d1855608328e7c31d03e11c863998721069e17528e6c11d02361b3a8e5c66b0599472601680f3043603428e3d1b50ef947160b18509028d470e0848128a3830c2413283aaa37f04a48dec37323771f9c3d351b988420f6c093919507dd46de2e0820ea36b1e3c10691b38542) (ReplayFast.packedGroup 6 0x43929cbc5950caa21822ebc7090bad4e5630d8396a7271c2410f83688c2f185c43a53918dee21d29b4c20b06de0d9212cc2ff04b118663a4883d108621d47e586190735096612c9368a71f19bc1ea8ef6a71b00cc0bf50d9823e05fa373c6e721b14e2e38387a0a713023404382f0a70f03ec0615385830a0a726d3c64910c1355612382f09a7f34fc6d381c91c3934be6aa8db9036e34ba6aac1b3035e3552842c3bb21094e0e1e9938184c20ea288cc3d322314dfe37e851ca6270f3c989537d847a088282bc62f0c6618e482b537b82c6051a8e5c21f23954436384910ca6f30b347dd82d4a6ef00bc0694d158b7a3454100537590b6171a82dcc5b096a159c82d889ca6e7193434a507f84b241fa9afc21f26be0db41b2803326e305840a3536f84c23d529b6c66505ce193434882970bb607a49b5c63f0db21692852c44f214a42229b4c1f703cd4d9e17e9048a6cb193412d8296a20344043179326a6c7199412b82e70c9a0b347ac8296a6a3222c30a9350a6c3095c326863a9e5715bc0bb87610ebe185430986a51e554d7e77c919126bb10ec20a535b9e2a3dc4876535986060eaa820c44f20811f463e88896a0df41bc7b950efa3ae3f1487751e985ea0ec48f452b382a24aca267c15b099d475630091d49e031d1478052eb88564baa14fd225053d4bc60aa92f0a53708ac94d400580a200128dfc153237d462621f9188a0271d34809501780b2405a78dc44f1e353bd63a48ef4a33710948cd40bd885202f297ac22b25e947967c491e49dd31bb477451b1829646c28d4c24b235104460a78110a667054c999532f887a4cba5adc05516b54a860a992a0a55b10b495640bb81c602ea936c22524d94a2e07a928aa6af054409351a3884a468a9aac14f238546de11591b6a39f08bc8e7504b8dde412a856c56121590fd612283f4a687120c80f533988764d0a8a6c24526711f1612287c4826304c48a652c982ba4b22958c44125614a8e38192a2a27b089489e4cc78c42331a93bc62124ed3eb60b18fac9137195444d51f38c9647ca8bbc43722ed44b6384912c81930374064513b848244ea440c6f311011e26379878890e308ec438534f81e24d3a196c04b065949260789248a33f1c048cf50998dce4262834c43520d1076e31181da8b9710d42e54f4b808a3d2a780c5951e023e4a993c3d123e90c0618093269fd705547f550e385ce438a853c56d214d4d4e7e588970ea53e9e37c8fa6a6a33cb41c952ef8c0e18348b24fb59df2087c7da4fdf848e3f7a910c2410401466e0a783db09de0fcc910852e8b771b942dd43f588824bba05ec0e908b60fd48cd80bc822313bc088813ea69f027c8b4867101a14d36817867120a5432e10090cb04054d2e36f85b8a69301c403480bd268f466c1f8534584c60b1c80c53438b9a105a9a0c0f7090640ba99fc6630d264cf63128498a67719c424b53398b5e081299bc64d0d250fbe01f88010c6a00341f7533581ea414a8bdd17b00dd4cce18e812c8f271e4c0eb53318c3e18bc14b532f808e03f4049802907f54cb607e80c29e630924798532b815e02b431d53298dca4c22993c2ff006d4c9601a8202a647120c990c0f709614c7e322844f08b92d6e0af8b5aa5d74bac1f74fa78ee63e9a849c74d21254c768248f49263705f40bd8f7885670acc98cc0f519e94c5e226845ca32f166c2cc86c90d7a146459fc437082d2ce659f8b390ada2d6259fc5730ad22cfa169c08b232d0b2e169862f05954c5644988550b4d4c4e1819042a62303cc8174ee98da61a626b1cd631dd211ac771530f8cbe174a8c5c14923154c3628a8146a617318c97053098c9616e2983c26b040d4c16046808903b14c0e20a92b90831047e090811ea5eb0aac97a5301807e10a47d952ff8872024a97ec43708fe105297dc48d22d145c609391710f3d4be69539168a5ef120c07b80d2a5eb170410952f38e4a1c648e644d781324b8a14fc43902da140c26b4295852a189c14f44d789ae10628a6c02b004a0074018914ca34b04fc8d28406a3cb00c4110830723c94bc62979175105d4bbe2d78604a5db075c8c187baa5d7488429652e988761062973c4470a814866100921904094b96358835306754b8e074845b01714b8604c80b8a5bf1c0c2bc92a4a5bb108c20152db8496024a96cc16d25af03cc0ec52d582da0762969c45b23714b462fc864b0d214b3e8e68146a59b0d5c1af86ce924f1dcc49352cb8f76075a964c113028d0d361a683430d9d4b1e26484db23014b16125838aa587110c2a0519380a2464a960c01d004a024a95fc01b0046024a8c1cc63230546ee8dd812ca57b110c08084b087c30f841fd52bb8496181295cc6690ba94ade117803d02ae03b429840a582a245e2051c0a3014a18ea95ac50725554ace01d81d70f761ef47f286350012049a958c5af07f5485611c92148f1700ec3c552af80760554217878aa55b0f6c2e084048177025c22d80baa557058c88452a98976148a953c47b090a18ea952c66d0ee14a8e2bc90daa03715e480d42bf8912123c31d42b385660afc31d52a182160c74094529f806a103c110529d8876173480345ad8b5a3d623f3c1630a0e051a3c3c7870fce0dca94dc04f084e17043c392998f9608427f5c1271fd614b294bc50f023a051a802c48b20094a562468414a527)) (q (ReplayFast.packedGroup 6 0x520e02a80590a4538862c28e20a9031b8489852ff80b24bfaa3fc233246551f60b09108a72b4e5479b50f58cb6326a452c6f5114942ce068905321651d8e0d48d588737159c25a88a521ea0e6c44e86150ec551ee21b8418a8f31a843a84f6d8dee3db2a3bc6f30ec551d62b6854890cb164c31f886519a5458e2cc85970c093dce42a86429937326c7b986a122c53dce7b9869b193518762c98641089a1872a39c245040551c61848265075951be6dd81af1aad51b67d18efb0a92151c30986a50ec53db632a8f6ca8d71bcc34c47838ca61e0aa34c4b528cf159c37a907aa7eb15bc85b5351814200da847d08f0a914bbe97793f526a21d42765c6e9008a010c19e45598ad6156242bc5891d951dee3d1877b00be04a23e0c22d05b61f5c3e08635001607c23a4c04f10ad15363a4854c8b8b177432a85c4a1bf05dc86f86ad0a8d4da6430936890d70ed443587f19f8a334a2a6c56d02ee11443b787f1107e43a4356854c9f731bc47dc5465876a288aa31c43b082d438e32690e2a8c3187c24941d383a607543c345a38c7e168c84445c38dde170a9c9d39307ad517e07a82b7278951762ee8788a7cf196c9f3545b8cc6124aa2cc27b01ce09daa2bc22f26d55156a2a859101d6039413c545581de03a413c50739f4641caa29cf0b164d103620684929f63055c0eb8fb106e5514629384fa96ff2dfc109544fa322292aa26c56321d9512e1288efea25b4fe4209907d225a05147ca514b8ec21d7c30a914a8edf09543b746198c321532a24c08f03b14cc632693310d2944ae08481492255511e3e187e4905320a427e544582e615329b4c89321113bd67d18f2d1de9171644888531126216c37786d10d721ac42e293690e2522364468752a8871a0431d5441a7fa193417382170d221a542228604a8571144a1546f98dbe1be23ffc5f90d2d1be633086f90b6d17ae3ff85eaa87f124ca1ec439083150ee10d825f84be0b32a1cc6fd0e75441681e8233046a1c4a810c19509c9400632286a50d3640847f34fcd9eea44143af88410d4a4e2a2dbc64b0bf24b4480085b70d1e3f3439b5437911a16424e5c64d1395436699590d8a86b212c7bd915b0ec2210434d860720bd50ce0158146a8630464a17c0a702fd4b6e22292daa85b359c0d78dcea857196482d54298dda1d6aa13c4bb0a6e1472a12c69f0e9d215e1128856a84710fc023805301ea3f7a9fdc15502164feaa10cf151445507e09c941d8dd20cfa9f7cf15076e07bc9f78890a83715a48115419877a505e09c909d8dd24272a0ac4b50aca3f4a7f7d36b1fde4222a06c8db24cd45ae1e081392132503437383f722d5504e084878aa3c7095c17383c123c550462278860a81f0ecc53a50f7a09e334a795c3cb1e5520e63a68838a077155481d45c78de6171a321c64321ed471e02791c6a81b193c1e08139213207fc14e86e707ee02fc18045a58bba1694825540b82a21e2a40ec81d0fe54ed622184b08fa71c049da42ad8fa60ab298bc4a1262d419e2b09066a81321242c653f98e0e4fe2426cacf0aaa2b422d2c84d0b49501e8448aeca80b0f7c1fd50f58fda3dfc87a48358c9a199441a54038cc6125a867c663219d50062aa90cca1eb43d42a653ff8e92196c12a88608b4b1b5432085a49e5720ec7888f2aa7fb095c33282e7059922967e588a50fe6210425a85670ec6184c2a653fba13604a29c5c5551fcd2a3e543938b151d3c2e2af8f0aa7f3104c2914a498cb629229fbc257059d0a2613e82890c75292632c8a48a7eb4bbc83753f39ee242229f8c64d0d214e9e32f93a6a7df1f74191478d8b261e348445375881a0fa2414d3751051422e845887ca74f192c9d353ed888a12c29f5c25723c5369e3a48253089a369a864c7470eb6227c864889ca7d33d2c1b447918e121e429f3c3cd1ee545961e4865b04aa45923f7c875107a151230bc1770e9243a430c87ef0c2e15329d3c5ef0d211dbe22893a68edb1c143b6876f0cda15f29f2c62f05354f8e32d8ee89e4b192c79253e18c9a0a629efc21b06c94f76326829a8b8f194c2e34d47876a094c3238d468fd70ecc3f54efd82ee3cd477e528b84764a2a9edc3c721dd4f6607980d29dfb0f1c77e516d860a45b29b6c25726d94f5e7608ec50e1e3a929eac7030d9d4f4e3308770a7a30114021833e9e03194c7804b4f82ee15bc87885468aeb15d45a750c990ea3dfc86453cf8ace423c43653cd8e121e829e5ce3b1b96069c6fe53c98472088259dd3c90aee15bc59d53c996d615b45a15353877a4c4a3f5d3530fd54f1e6ab81b71c3d20e63328838a6c319949b053c584760bc29e1ce3b278335940d78dcaa77f1c143b653bd9d86355c0e48dbaa0870bf41de9042a77719b490653b984b64c9a821c3d320854ede17d813306fe0cea9dac6670ba5130e0a284c302454ece3848364a763454c0d24f218bde46422dcc64b0d263c842dc50138e16404a823c1611f6d1b8e37e86e305fa404c82347918cd2174a3bbc7770f214eb62ed93aca75f1bfc37183810e754eb61b7873aa3b71adc8ed504785fa411a9d5c6fb0ba54ea635c86c10e754e9e32e8860a74b015c02c85d8a74718e414c53a18122088222fc44f08bd4e7e18183aca73b077c110539b87a24212231c03f0072118a9ccc79524cd4e462ca939080331f2c00c50e58dc6) (ReplayFast.packedGroup 6 0xe841e18ecb067a061c097819d201a52aca2f94ac8743444443494cb0bd60b7493c81930c5218c431986cb0b3216742cd83bd07420eb4438890305e244dc06d80fb0206492c80681070226051443592e9092e160459c8c9518aa2f6461b8cd7199a055c11789db88461e2a481c249034221aa1d0d2790d7a1b2c1d0931b06ca01fc9e2486ba31a29d22f5c19b05ba065435a86cb067217aa29cc3ad07850dd663b8c4504e22e4219ac22f0466310a191c45128e90b760f481930b2e2c1c7f78b12849b1af435a873b0d0e1ce20c9c6bd0d6a176c58983231ffe1c3439d8737296214e43468193049a110c35e86cb0b2e16642ce8b0d0bc20b741018f4b01120cd216ec04524f216642ce826b10d60c340fd890322ce088415091e11852309c1ba8c9f05b9240e221816316b6024c6148c2701b6427c1ba486b88861af436585970b3a08147ac8cc7066b02341b48f6d03b2488a126c6bd0bb61ad439d84430e6e1a3436585970b3216741268205040e3d64111826b06d23db4586895f12b6177c43581572466240a126c1e90d7a176c35a873b0e6e1a3424f86d90c7e1c34365824d06760ebc6698893112a21543c085a7007e10b419a490398fa170462e486b98be170464743358d961ad419d8599161a17841e08aff008a149435e86cb0b2e16741018f4b06d20cd443584c315d215742c6486b92be1f9c0ea8f5715ea155c64a43358d7a1b2c1b492790b3a166ca4f8119006d093622192790d7a1b2c2cb8169066a09347a58a2306ca0da40c483c50d7a1b248998aaf259221ac1da850711a306b4652424d808a18cc310829b03f603f404941938d7a176c19186b51ffe1cec29c84430e6e1a34a58870d24f21b2c2cc89031d96439419e8169032609344ed80930446136492c917f11a248da4edd2790d7a1b2c04480fd01ee3e241b28369022640341d094ae849b1b2c35a833d02d23b2c2219279049a024c7f180fd025e061c80649038bb60c8c35e86b51ffe1cdc29c868d1206093439d844324f2276c4f88cc71951093610b824c93b72c4ca5886bd0d6a176c1918fff0e6e14e43468997120644441e149978c66188414b8a751307259c511490392061af42ed83230d6a3ffc39d8fad23be14e2481c6bd0d6a176c1918fff0e6e14e434694b10e761c342cc84d124b245fc91b823711a3055c46880eb161a257ca5148d19886168463d45eba4c229d229cd4b11ffe1af435a85db06461cec38692790c52188434994cb02c614e47b6885d09a217aa42ec5970b3a0114120885d040517ae31486210bb61a4c93c86310d9616642ce85eb0476088417382eb2956024c99d8ecb1206276c468899703de260c2508c508bd745fc2ed92571f5617aa7b6c5990b36142420c45398d7a176c19186b51ffe1cec31486210d26532c0b194b10e1a2c4c2cc859d0116024420f8539087e10e47b6887103b24a6c2f5917ea537532c36586b522c2529c964833a8bd708dc92c923702ae5344027929b18a2313c07685c10bd54a6e2d081dd197a32ec076929aa9a331042d08c669edb18a431085db0d261af431886cb0b3216741b2820b044252ac99d85992112224c42d8b0d15d23db456d54c7a6360eb27ecc6bd0d960b9c176828b1f12531c1b243238b3252c41918fd892cf0edc4b34323a962176c310862906461a443498b130c6649ec1c0873114ea126c6698f15075e0a5c511449b92c22574a668aff070229d493d863f06de18cc3108893102a0c9c5118cc705320e0c05984ad15b63ca4566432791221f7436c86c90d6a0edc0f7849b064d53362cb859b24390c8e1918fff8b2e2c1c2cc8fd9961a1774588432392c225742cb8b0716261c342ed927b07020e14a6687310d1a0c8c173838114ea29047ff8aaf0c7e4f6a191c36f296218fc36c8a7514460edc0f78f1506463eac611432391221f74449885503de314c62885a706460c9c2c582f91fb1533e98d83aaa99b18a4310868f16ea040c1c154cb8d7a1b2c2cc859d06ce21c48b35237a46e308aa64d25d1855531e319862105320b9c1eb54c58c66188414c82e705da3e22a61c31d237d3ec60758fb0a9832e145f8845b17d952fe0ac8b40a97b0bd41d98322a97352e453a54bb810a01f435e86c90d961b0c35a819503064052a5cc1ef18ad52de62c8c8704e22e8aa5acc5919320c745ee54b3847e3e22a31c5990b36518aa58c597160d527e36586bd06ca0e84053949f07ad52be35e86cb0b32167411094ad87ae0d92a55c6bd0d960aec15b8364a953044c80654a78b2e167414294a58482080a7ffc6290c621b2c310931c8fbf0bd436e825303de3ffc3ef8322a81b30bc5cb8c1101ca0544a0654a38bbe3d82a50cc4f19a2168465d527f823249fa200c5990b3611940638401083a2ecaa4fc6290c66085c16754998b2e5262a4ec44522c5526e22784511579526625d86e522613f8e2218fe28b8f3ef442c85c6a92f00d410e8416a67b187c99e548189765202a4ac5370e69524e2ab85489e4745b47915151896a4542a48c6010c06024aa47cd6108e23b82a46c5db1e49522e7768ee508d6359aa44c07900fa3e9c2a087030976520aa43c55309425026a149408a90b3ef455454299efe1dfc7c68fe68e031964a1446678cce1c049d244798cc6189423c868ea75717cc9d5544b8c8e512a20ac0330829)))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c0cc8c2e87ff084465e823d1f120ffc07780e318f60adc5d84211883e08421ffc3ff069e2fb40a4823d1f120d246579447007618a43198fb30f5e527ca5682d103624b5c61743ff847a3e241a48caf069e2fb41ff87b10fb61eb463d82b728e91eb611e8f890542165c2ce822d189a080c13582e087ff0d24657834f17da08f47c486290c66527c63d82d1039606c40de822d046a33046178c11189a330c079928f008a32ec7a3918f197d0836106834f06922fb465781b1037a30bc151c1831821084e1258733293908462cb8599197a10bc92b8cbf0e664aea106cc670f921af431483ff069608443b88cc50426330c11582a3041a0774626927b0ee90a8e65786bd0c521dc41e681928427330465786bd0c52331463386310d9218cc2cb85990e5e1a1c95d8689197a10ec2238c7b059a32ec2498519197e0a8c2758469148908461a58caf0f921b2436586c30b2e16642cd821100da05440aa8c2f197e0a7c3f38cbb0056084c6618733088e4aea109d2f50b822ec410980f3236508461a58caf0f9200ec2cb859d0f5a452492c8cc31952517c10881dd189a01144f3824304060cc48428c9d23a22ec407080dd2635474602a85990b3649fc608838f1552170465d848d0a2a1072108d1d1042208345d885c10542035c2468cbaa4b31eb41a58caf02c2015402787c904964c7462681dd23a208345d882a10546034463d801b013e4afc5cb841f24b21e1298ec24b0b2e1674022927b0126527420f8cbd0f0a03a4077931b972e44ec63d5149844e08ac63d942119851eb60b0805501161eb41128227189a217463d47ad81b6022c1a58caf009e1f242cb85990f0a32a466192bb24f61ccc6268cbf03ba10bc8e88cbd01ee2ec21ffcc67009e1f243d6803b0d7a1b2c36185990d6a2fb41b68149021204fc27394a318f6089ca548cc1295a4c6c04580db263a405c3c28bb119760a941ff9148a6374c6c0ec8bb1035e30baa56c149021204fc27386bd0d961b0c2cc86b5011e05bc80b8cbf231e32ea98ec6bd0d961b0c2cc86b50116036c07b9017263a1e1298dc1d9185e03ac0d3878518224d0465e928f263552a627385990b3613b42798cbf287a32eaa51d4a3176203d415d90531822069c79c8c2ea94706bc8ac8c2ea93f091c1a48f89069e0adc6578bed28eb071c5d8545f809e08ac3c25447809e0134633834f17d950863448cc4a677082c99d8faaa6d70ddca2381f0a6770dbc0af9166a4b303a406e8cbd1762014c7985045809e313492c81dd20894c7665e931b884632ea654c41f1952109c98acf6d19754a6e36586b5294e0cec8b0528782a60dca91bc41f0936495a911c199172d47561b7820b0276459a8c6c151025144f613a913ca2ff08a410645df9436177c7e14baf81be03ac5d748698c6618844345145927e190c4575133847e52725d3d133034e06a45d35143825a0144213909aa2672f8c0dd8baaa1ef010c2ce859b014e045401b508b8d96165c2ce86b51d960ce419d913b2951413e8a18533105e3f94094928717b53ffe7ec8cc89f5b3eb46184fe1886a0fea219cfe1086610c466a4fe1a28a338a7ecccd90b8231aa7d6cc250b8230ea7abc63f0db24c548444ca9885a10cc65f4c4f997616846274c5d8b42314a5d4ccf3198a168462c4983a46e30ea441c6330d96533a3e6c44709351c86125949c893709248b1433f8b2e1674a52432798a22e2c22d8c4c833b309c1378c2a8327165c2cc819d06de2c1c5898b0d0c7e1b6419383af03262c445d4875083270c9c1d78b130b2e2c1c31f895d12c20cfc0ce81930c5218841c0838529221ccc3978a750e421a54663849b28411c8616b82ef05d6288c52081ef0c8609443e6432792ba2c4c4b08597160e0cfc0ce872124f60e041c2949114ea0c9c1778982864f0674390838114ea0cfc397873324f62c4c2cb8b0706de18a431986210d2a0a5ca668a23064e3c52390cb130b2e2c1c36c863f0b322c340ce836f1622422c825433f9626220c0ce81930b2e2c1c511833f13ce52e219fc599161a165c58388830e4206741b786cb0b3a1ad41c0837d1622080c19f904b075e43da441c6290c621b2c310896112ba4c74390819d06de064c36585970b321ad45838b0d18ba0e04588904b110621f442a877f26d6334c0f483af067d31765578193281e329c62e818f183931760c98aaf281e329c62e819b187531760c9819d0356069c65b834b17f11c860d081930c661b2c653872118ba06141d58c9f9626503c5574c5d832606744f38c57194e18cc3108c5c8e43064c653819d0c6618841998b1318ae1c8462ecba1053a09d4511472192c2010c31986cb0b3a166c39083ab155e0ed4511812f017e00da5f0cb93193a116c6504ba9a09e412a4cbc3850e5e47522f5cb89184e09c461142dd84060cc414d419d85ba06742f586cb0d6a265c0d0833c96b72f845d481af17fd2ce611f8220932f0b740ce85eb0c6618847f08a751626165c58381931446240e321886b900a224478a45eb8d96165c35a8339160e265c589419d85ba49e431986cb0b2e188435a94cb033a0ce45838b1312ba29d493081131ef217ac62381ef144621a605f829c8bd729d44ae86290c621b2c310940f076e2abc98e8a228743308c6148319185506760ce83bf033a0b747ec419d85ba49e435e86cb0d6a) (ReplayFast.packedGroup 6 0x434408840527224b72502c5970b3647ba422c8450021219e1da8750908b18c41fe8629018a127c24b80e30096011c31986cb0b2e18842ce859b033213440c1819b032a02c41d583fb00fa023c0488441297600dc08387e31f560a6a3f1c6cb0b2e1674101915f10ce21146238c530fc64abc930834f123921164228ca3194e08c4957486797062f345e282750fc6289c1d98a0e908b0c843f1ca5d150a0ed450247c984621e2a3d8d4cd008e18a431886c90d96166402c85cb1ec6403424c84df0a2a048a2d1c8670ae113ae36c85a285bf211416f84eb09da2fba16fcccb09e62fca151c15f2211049602a81190f91025621c8f6c80df2c9c0bb8ab0802300445e882df0f62139c0928cbf0546145465d8051084a06240d08195033e304464e8c2f172e056401c80e5012a499c3ca8b4d0c6a14b42c58cbd198a01bc646924f069e1a1c48e47d780aa016428f47b180222f4496482a397da00445e88195054630ba3d6c05321850a8e0088bd1034e06bc60882a31761177e08987e685bf33040088bd10312065460881ad185d0a8e02990f6832f16642cd947a824b004426a8bd0812b09ac13a8273189a0cfc63d40118022065c6468125046608bc63d929b189900460088197191a054c04a8bed02120b7c5cb85df02521eb415145df832e32342cb859d061a0c7418d8c4d193a0a4410342df812a2fb40848011197a065c64681530b2e03a41518129061a0c746268f5922cd0a8e084804d197a065c6468153007616642cd879f0f4a1eac7d9841f084632ec20c84e7027d02560088cbd032e32340a9803b00aa0a8c04a87a50bbe1ec45d8804b0f0a3cf416f8c4d063a4a840948c11020e00540f887c9172e09d465747c98b3a166c020935085bf004465e85df0546065c64681530f622ec404a87a5024a1b2c35a82df061a0cec094810b031e304216fc197024a4a6c63d804b191a054c01d85970b3a3d641038c6704d60b7a3d8c011197a177c04a87a5054601540cb8c8d02a600ec2cb859d0f6231ec3e48c4d008a49fc608810b02520c3418d8f59245a081c64e8c67198609ac148945f172e318c10647c9812a1e943d88c7b002232f42ef82a300aa065c646815300760c7495081291822002400a927f0f0a010479e8b9704e207c23d8c197191a049494d8c4d25423044a5593348bbf065c64680db01de038c07480ed18f62ec45cb8c2f2676027c63382b701a1025600887ad01290ffe11d8373856e3e2204ac03b002232f41518197191a054c7d9804f18ce00240cb8c8d0b2e02547ac8c4d05b70c7447142a3883e10bc2119315197d025618691be80230044608810b032e323404a830d054502560cb80111822042c6468095054701bc8df420d8132039c05b4095802230440cb8c8d00de054c092803b0d7a1b2436586c30b2e16642ce859b0d6a0c7418d8c4d193a011494d8205245a3d941038f59052231ec0488cc304d6319c5cb80e7009e49943ca8635232632a465d9239202900460088183185d004600880e501be2e5c5d8804100a64d0493f8cc103662fb2008c197191a01bc2cb859d00220c3418e831b189a32740228f65040e3d64148826b18ce2e5c10680b7012a3de408c91d517d908363ca87990fb60ffa037c2370466330c3458c7a802308343ca87d705b60a8c0cb81250d961ad419e8c4d191a054c63d8373002206345cb4011807609c405b918311520044037878486e718cc310829903160a5a16dc197024a165c2ce929b18f60dcc1038f5904d6331c63382db05420a948298bb086e7065c0928c8d02a600ec36585970b3a1ad419d8373237e1f94004800f02123ecc0c58bed19522e5c66180b704d651ca106c197041a32321ffc197191a049494d8c7b0466054c01d85970b3216742cd922d040e3d641028cc304d6319c048919305b632ec152841708fe2ec2106c7e3250d065e66283ff0f9230bc0a8820d032e00ec3438cc318f608d407594470c66165c3108599031a063c5cb829b0f62177c50e4caf831e3272522c097016d1f260c1820c87ff0a8c0cb42118576414a106c211041a30440858fe5025508461088c2f061a279c626832103363272151c68d19890846608820d1fca02920cbc03b07fe319c02787ad032e31ec11382a3185e05443e482a1054a2ec49348a4505460ffc633819718f6089c027821100762e5c3d8940c948b065c63d83ff18ce00ec027820d0f5a089c1518c2f02a21f241528bb100a60a847f2859d0b36414c053807f006e041c9ab47c9842240f2151c19718f608343d68c6324461ec493282a28f63165c2ce826b04e245746264197841a3cf41ff8c670f5a318c3d88bb1032e2e5c04b8a45185e02dc135833f0f923132522c7b1176206d465794a324b5065e3d88bb1148a062c6088197035230ba522c59d0b2e44ec626820d1fca3274190818d03323044617810b23191ec610687ad1fca014c7a38c4d148a30bc0a887b10082027c7bc810703463274822c32102511ec601d83ff18ce083479e87ad1e8e31341128211009e29146178151172e1ec464e904504d6063ca065045989a089407a824705e20a848224f4780a6091c1068c630b2e167402289e7040644ec186826b172e460c9328149182249fc5f64a45841a3cf41ff8c67189a06645cb87c9833632743d8c27524d91eb665e80e901da)) (q (ReplayFast.packedGroup 6 0xfec26f808f166a000c54084e309ce10fc9209109178206ac1a58bce887f1ec40ac836f15023d7438687851fca04b4186923c80070044a66843305562cd42cb859b07f601f426f833b087e04340ac80470b3206340d1888325662f045e68b470006274c48c89c7139a0ecc1c785dd209e0d245e74b478f6252fa59ac011299a04342cc80ed01d607c463f83ff1ffe2be2593c7bd03ae0432540c03b007a00e45408b828f63291c1a7923489d3139c086815900225334664805109de2fc40b09109182a2d1426f8bd485570aac008443f8022165c2cd8fe1021a056400894cd249a10fc5d08cd901da10cc668805100721e147f2833b09be138c5ed84e703164d5c0b08107028d10fe6688051021a0044a668cd901da49340ac843309be2f6c01d84e886770044a668433021a165c2cd843f164e1ec419d8ce319b22e8492680ed09be2f6c1fd803b086a334402884e989c61e140c58fe5024a029460e433b80222c9c3d8810d087e533421985970b36137c19d8c9319222e445e5858b01da00ec1fd8435191e0144271878509de3f945f580a5024a302219dc01109be2c9c3d886bd0d6a1cec086843f299a10cc2cb859b07f610d459a833b19aa2f5c5ce80ed031a1e2c0858c1686771b2c2cb86b50e1e2bec2c3858b24862e6c664818d034649f4650833b02160c6c53e8a9915224bc432084e91e352cd600885970b361ad41fd8435299a1af439d810d00a2332c59a8cc8968b042c3c54b358e1e162c57d4b278d7a18cc36585970c4216642ce8223166a08d411b8231045631dc6228c5f040a080ca53929b00ae0ffc5938e2a966b088c2cb859d192e08cc114822f190a31c462b805707fe0814a53929b29962c9e0c4908a8f631ec408680e5002253342198b2709be4acc5ed4b278022533459387b1021a039401c843f08660aac647805116812c9e3d886bd0d6a1cec0088b27166a137c5eb4b278f62043435e86b50e7610fc00894cd08660aac5938b358e1e2bea593cb2719951ec6086843f00225334219859919be493455892430f62324c11b8b2719963d8c28a91b117e52c9e11b810d01ca00e42cb859d00a2464c3c287951fca4d5c0969333001e0c346299307016d1ec60868011299a4934558924319be039401c843f0866011c2c58c910e1e08dc3d88b27199201443c280731fca20dc3148631231614bc5f884e700aa49fc599c4970af92c9e08680110b323d8c28a91b117e11ec60868011299a337c07280b30b3249f45938cc90b9612343d84b27821601443c54ab189be0042542c24d22c52a0e11a822d0466315c9278c96847b18a431985990b3a08f41108f450692040c8354a819716493c5c844a5885e12947ee852c94ff03ac0728b8e948f01440278c6890ef2cc457e47c982ee429221fc15906e7055c649428b84463e2448e41f181da2ed20c5cce3250a33420aac08f25ad043621f8011021a2eac2cb859b23de533426f8c3b186610c45e1818b171203a452e81f102a605546149423186907c61b98c2307fe30940ee804f187608c401e87851fca07c48bc8bfe83e30ffc61280f5014e471a0c5cbc3031605542688c348317014c2cd859d008e027c01b8107178630cc61d8373184608c436587c901de309c1ff8c2503ba49a40c5927f10ee0a2c09487a50f8607c4135915285172f0c611830d064230ac14583c28317308c1ff8c2503ba041c04f80f117861b243658123031646d4615879f20891f2652380530b361674023809f006e041c5e18c3b186610c41b987c91845291e2cb859b00a23f84618437386e6533452e84df25350dce61d94cd186610c42cb859d0b36090c4f3924f04060c341988bc30076134461a815506e644ec1fd8c27086a49c40778235186201449fd4373807609ac21886330c422e2414d80e92306517c1b98c248fc7092c7a7410f8c52188424d8694821b0044086810f087f00442cb859b07f6022ca2442a78782080a087c59908ca172c618846b021d0436008810d054e0aac61842a7802253340088a05032a066406282ab17a618c43148497054e038c02580470b2e166c5cc809707f601f4048843f19960554a5d8183033640346098883020e45e43f187a504d61e5c05b42ab8b2e166c7f042a78b2e166c7f08cc8821b0044086810f032a2814a66863107fa18a406284970c6616645428cb1054e29fc7ff8c6b05aa0aac5234a7f869e071c5f842a799622f5401d8cd9084e18c41fe8629018a125c0258c91046e054c53f8c7f24c60a9c81e4a7f99222f5466c80470d7a1b2c2cb85990d6a4a6c628833d063a2a0453f88eb1fb2177411d8a830e7610fc5944a8597aa18c431480c5092e1b2c2cc859d0d6a29744388fff22b2324494d8c51067a0c745404a5d8c5218843494a278292504a507c10103762e14422c15f03b1043ea668c32821b0ff402580c500221af431486310d92165c2cc849f01c6108c24b884509a230d45028c3b09be04345e18be30a3e055427794131666178459a410d908a004424f863107fa18a40628497140a30ec2688c350d7a165c2cc86b5021a2d147d6834f18521cec3878b46821b004424f863107fa18a40628497108a137c5e184d1140a30ec61a8b7d01c6012c35e85990d6a04345a48fad0bba2d2c1a7873a821b055401d84230db242247ab889104624abc0398017021e) (ReplayFast.packedGroup 6 0x434a407c6cd09c91ece6e991271b511eb61e181a48ef71ba417d93d08cff19fc049854f271e24d42b7895c8cff153c9c78435138a155c4ef44cf80ae015436686bf06d910d62b785631365035606a91a10c9610d433f8dc7009e36c43bd80d50c963d2c6d784cf19f6116c45b897304e216846d986811b9919fe0278db10ef603543258f4b1b5e133c67d91a1086e1a1433f94051b6637346e082710b42231a3bdc64d01a9133e06a864d0096454c69944359b8210ce21a940481ab012c699804f1b6246845fb8bf501aa022c26782c1058e0334219863a899f012c69980d501ee03d4044808b009e36c48d08bf717ea1dec15f94970442173c267477b809634cc06a80f501ee02240278db1234218bc0f28221099f173434940d5809634cc0278db123422fdc5fa84cf01aa123c67a405b80b600340058009000e0174190877b22f9035606a802f005a02a40558f4d2742105a267c04b1a66013c6d891a117ee2fd41609345057e034a219d29d2322401a16ed1cf22e64a820f8ca4102530f2c51640e18992136c367406784663ec200ac125002a019c0cc8be280d71c3c267406988fa10ca033c015033e00540c68197002a0104092806701b6000c1f586c90d96165c2ce812300d201ac5e18bab0212038c0708c33184e110c89d868b1232308c4c18c25034630ac190812922e64a420cbc6c900060fac35a84e480d7066400a4069808216742cd87ac802b049400183eb0d921ad40f880e70f6600548108c26802b532c0f880dd024a036c00a83ff1e722eaa00ad4cb138e1a2c3d982dd032e0494033806b00d2036c00189cd1e7230d46128fad18620f6c2778407234a203c00a9298939b532c09280db1e722f8a16ec6bd0d920b7428f47b38f66271e0f880e9024a30cc06d8f3903e203a407394cb18fd1ece06d92d503e2039c0928c270d1a30f216ec437246107c60928b89032a07c45cc82dd173e2e140928b890f66060c5c347b381b606f40dd8b9517021f2c2468b9b01ae03bc15d8b8e85bb07c45cc81251712036c35e86c90a9e0b7496a851c85bb000c1f586bd0d921b2c36185990d6a405c21c84e483e32e140f88b8302120b744e387b303922e023d9c4f300060f6c033806b01b640bc232840310221ecc09f49c7837e2e1a16ec12517120b745cd80ef171e271c0b594ca938f04945c480db03b10b765cf812517120b745c081f10906000c1f586c90d6a4af427242dd81c62e6c0928b890306283c5c341f1824a06545c4412581ca037c0f89255170204945c282dd034e2e1a16ed34103662e7a092c0e503e2049492a868b1742037c5c083ff171a1f2c5cc85c1138e014c93f82dc938f000c2cb8599008a27842d08b8a85bb03940f88b8703e2039409280df1702495416e81ab17290b7615d9343035a2e7a0f8c12501da036c16e81f1013e063460a833b035632c248cc0571fbe532a16ec12501be0b743468bb88f9711fc21942dd831a0b72274c00307d6313c2e094d085bb027c09282dd1f7510ce2cc859b167d0b7604f81250d16120c16e8433035a3072219c59d024a165c89d809f08ca120c23f82dd01b606b41ff80030d7a18a431986cb0b3230146018c13255a077419d85c1101e1dc41d68c0d15521f2c0c983c9236d0cee15d80d085bb049406d8c190356034415d8cb285570f6c201412581d603b436486cb175e29fc63f8053013e01047bc8125027606340cf8122824b2fa4092922b180e06b46414011844608d411b823105ba31da001c01109a2000a0c5c0e5014a043688e92e080db108c7d94017884e3eca007c12d1fca4b2a001c011140a165c2cc859d0006088c00b8ce3001e08d41158c8118da44ec0c58220802f000c19d8011299a04342cb859d0b36005c11a823100da0fec21a843306920d3c155913b18fe2fa463e858b09de46aa219c5970b3a491c89d891c80db000c00b822b15620cec00894cd021a10cc635858b00d910ce001801704620cec111823505ba0d3c21942dd8c66165c310859d18860b744f344338b3216741108349021a062c155cc4b03622f920c5c5970b3a080ca5390e280db01b49238be7034e30140d781b1175a0844632406d80da01a411185970b3a0d3c5e38b8d123a279c101830d04d64bb200bcab1000601b4034822306760044a66810d0b2e16749268bdb002e279c101830d04d6062c9768ba0842303d4108418b821a0cec0018011299a493400b85970b3a166c89d83fb248e10d48d5834f0315005e086891d06920d3c65b81b117f1003e671823118a5000e00884df00060aac665800f021a0044a668cd501da338c9358bd70076464c593400f80060044a668433021a166466f84e9173a003c7b1851509be2fcc8d89242801f0cec1b784e91502000c5ce8011299a10cc3d88ccb021a0044a668cd501da165c2cd83fb09be023c93592430f0a01cc8d88b4518c620443c58bf324fa003c00b91090172139c25092dc89d3043400894cd00063354076833b0866165c2cd84df24d6490c1fd84350f622d140c6927c8007043400181d5021a000c2c5833b0022533421982ab0f62056448c803b0f0a01cc7f2881109d22d1493e89c7031a2e6a4e3ccc926ae46c400b8bf1080e0d3c7ff4919821a000c00894cd09be490a21fd30b0f09000e19d8011299a10cc15587b1021a05641b785970b36))) (q (q (ReplayFast.packedGroup 6 0x13049ba44c3860e130a4b1c6e9276d2576374909292ab1ba48ee494d8dd247aa19cc6e90671235625d88d481ab013406a47c58dd21f1230bc3c70c2d1e363a1878c928f189c82b493f8e124d7a3f5c6e91e650fbe36d87ea81731c247da401d8aaa41ea009c45b07de1e5405c80070026007249dc5ad0b9a405a496d297242d16b637485ac80db03b403649219242389c71e81cd1a8924864908ed5036a359a490c1b9036e356a48dc77f0fda0bd48eb860d072519be1ea866f21c1245600d936707761ba409c817d1e4e07dc7cd491186da0d9408e9370920f006c31994c691fb3dcc45048f582ee43c47e048e18c3e189424b46b18d621adc28f48d580b2015429b86fd0a3d23360ac81570e2922d66e1846b1b8d22be0da81b11a65225e03c807703b1221e816901d110d21ae0ee82dc89231244245863a867b1ba419e486582c24a5c8c0484f9f1e124498c420f85f6083a418c27304191fc600d92da841f1c2c87d4019809e0064107443f807210fa3c9c3db08420fca3bdc429007e03b40ab87848edb11fc06945bb8eda15fa2a5c6ff0e750ca625d86fd106102c61b190eb06cd020e0538c4881031bf4370949480ff1e4c933404784c6033c05840458fe63f2c42088970a96182c3aa40438036024c7ef82490e6d010600d81031e623f7c39b40218c9617e49a5401f803601547f8401d807e116c214905880370074466801f120e008435385bb0035008600e877b075e25544f386d90c7e1d444488853004200743bd832906de2534021895d12aa279c36c86e91276412c38a89470a4e3cfc25d892c803700743bd83af003e241c00d88d504aa25544f387f1072500864b8801c803f22d400ec8e100862574041808100420e2c4aa89e7003a176c2cf8865120e431c344867d00fe0104022884e803b00740238906803b1c143308081003a007c4a385d307a24834181930d06cd007e00d801f010616fc11086b2808f011c49f88658c7e006c46a90ef0b77006c1e388d4808f011402385ba8d671c141e886b280ff22bc43591448043020403f88650ee60084863864d078607645d248ed93f617cc37f8773124e0d2439b48d39d16344c13a8e4c91930c0c1b648c58dba4372432c04312b911663748f2684f70bd48b24043808625520f9c3b307922442021c9e1119207cc45788c50086011c13d88f51e2a222c77d93e70dda1bd44f2880b134509ee13d83b711c109ee128865b12421d1466988651126113c42a827b08b23c34476427b99a6224c3e7892104a2191413d81ef11c1231600d88d503e624844f088b50c8a196c46988c5123609441da88fc91a707cc49088b5115e234c36c8d4704a2196c3a28865089e2452473c6ed0e2907ce021804503e61ba447383bb1e4d239e0f988d3120e011c84c89210c8a006c49f8d4911a9234e1d7877a83e7248432281f31192234c87788e091a7239c48341f3803607cc1e488d483e7193400d83cd03e6234a34cc6f50ab61a6249ac65f2755244612a90f491fb0f2464d48fb876a326a47ac9e111e9239e32681f29193006c46a48b58dd22cda3a0cf2d1df6158c1e5914a87db35d46ca858b1b31021613083cf2395006e4aa801b07da1d0200dc3ed2112020c040807f010a19fc00d888b1df63ef447e89f111910fb61f680470086202c4b88083010201fc042867f003623f445a8fbd134e23ec37a86db0eb625dc81188e6916b0fb44b8889d0efe22d247ec75707d9239e1f6801b0ca61d5c4dc474187da011c2a187409177013451348b59e2a23823a0c9f111891cfe227905a87db006c0218047010602144f3859f07da1b543a0896b11fa176c30289f1116a25fc9f9870112c622ec8608fef112207bc42988e71f721ba439f48bb8102021445d48fd8e82279c00d808100fe020c042867f232225dc7de93f312fd1cfe39f8964919b0bec7654741926a279c1f687410daa006c040807f01060214466898b13aa409c8a8888b133e3bec7cf89cf0cfe3ef2466cf8313a91d063a0895491773e7c2a048b9a2360c0c7cf821f0e1227223a0c01b0aaa279c1f686d51f06408c7ba8fbd0e8222e44f888c91f3e22ea45cc9f111711d064f3801b0aaa42940b983ed0dda1b547848f83089e1d047e0911b12211d064f3801b0aaa42940b9864107da1bb436a94011eea3ef4811892d0e8223341da8f2a8e830f143a048cd80363ef47cf8aa88e830fb400d8261075a1ae44cd85db21f2251a1f6c9e700362bec4bd89f50db242244458efb07da12844c989bb0aaa408c7de89ab1f3e27b21f6c01b0eb21dd400d89e715f627d44bd908911163e8c44988550db2190402180450e82169c6bd83ed137615548118f7b2812042c97847418036279c57d89f1119a27d44bd9089112a1e044458fa303de23f437489bb0aaa1d049c549e793c224fa4cdc6ed0086011c36990ab1122222c4298fa30e223ee429284e5096612ec9c5899a8e03157c38049e1808a011c37289d38c9616f24e6c59316c924361398e488037006c4ae48b78a4e1bc438a474189661d0200dc0430082007400d89cd121a0ebc0d288b702fd24364aa88b7126a24ec4868177120d24362ab8f35121a210444a910b124124362ab85490c36113c48649cd810201fc0ec461b9f82186c86f49c78c8a410248cc1c3037636aa463cd43037e34b245bc3d30606) (ReplayFast.packedGroup 6 0xc4636d801d15b90bde3628a5310c63fec26284bb097a133435f84b3157242244458efb0b3e1b6c00e878d05ea0bdc56e855b1f7a0c443ad86510cb60be42ea8f590afe0c5418983171b0d0c566bc83151ca10c46844888b1df6156c7de863f0db643343c682f5003a224441383af0336063c34c86510cb60be42e983fd09fa06f40d8857f1ba90be6527911115510bde3c682f905ee422444988550b4e224431f86db0bb63fbc2758643139a0c5c1888a8d0346066c0c785f325d22a546c98cf91aee35c402883db01ca499404c8776952b1cbc3438d731b0a162c6c14a8d9b121cbc6c04a5390c61b141ee84cb097612cc5298afa939b41544e64a5395be294c54694670db2150c54a4a538db6519c57548638d8a0f7426284cb099a1b344318afb275e0e042ed87eb0a862bda431c6c507ba131425d84b310c6294c34d86f30dea2c6c813888b1f464e2c58e8b5296372c6c58ec5f3275d2ae637a8add157e2a4e2aa900094a70f743628863099612ec5298add0a86156c576908911163bec3ad8fbd0cb62bbc3ab8a3494a713342658a5294b30f0481b4a538966007436c855520e6222c52986450eaa29561d7903694a7150c5624a4b8d361bd45aa886d8aaa21b2431c4bb09662bc42aa88630db221b683d903b20022c72431c6b709962c0c79285ef15e22b242aa8f751f7a2c22411d3a513dd1b1625d84b307ba1b1443188231595218e2ad855516ad208e25984bb07ba1b14411884127162bca411c4bb11462b9c37a90711f7a1bd43ad865b10462dc45b7875714a5208e37a875f0eb63ef4431883d104e208c37a875f078a1d6c32d86cd096629648698b4f1575208e32d8b0b0dea1b34259893507fa13f409d83c5221a28fa362cafb16ba2da45968bcf089e2c7c42088a320b63ef432d8b770eae29522dec5ef1e490f7641184b30d9a12ec5258bcf0dda131426584cd0d7e2ae444f889d1146209c4298f7f0f022c7c293858f0b1a13dc27c8bd1093e0ff41ee85bd034e21b22dec6b7167a16f47dc85db0bba3c945b645bd8cc6270425f86c90d8a1adc36a86d716da2a4c32585bd03f2275454089cf0152125a5e8d41528a52f3e2ad856716d10f76376870d163e149c2c684f709f20ff421183dd167a2dbc33485d30bb617bc38886d516d90f7643183dd080a20243ba8fe52316366a58fcb691fce2cb255cc6ed163e2da42b38c5b0ebe196c1e28a5521a62d3c55c4b1f8dda156c3ad875f0cb60f1458f8a5321a60f2c55b4b1f8dda156c3ad86130ebe149c8398545108e20f42c78827036213e2525cb57163e2d749c58841114618545ca83c50cb6292c8698b4f1565208e25d8bcf15ba132c35b88230da6227c44e88530efe42248138b21164652347dc48238da61bb42598aeb0ab6208c3ad888b2281208e41186d30dda149c2ad84f920f21d7c0d8858e979f1b4c8a884bb0dda12cc00e8ade978314dc57d4bb584de0c645004bb18216530a5d7c10924dd2eb606e9264974b00e40738fb297330134088842520692e5e079928e972b1bb42aa875a92370eac8e086cb06162a02466c3b312350d0607687150e2223341a047ef8c26183c3f74b85a5c6116c8ce4b818b2e1b7c3674b638aaa18543af87611082441a52bc23728ad292617d83388fe70f2489446a7886e11fc99046158aaa228c88785551146445c30a889517023e743af87610d36181c32d874f172918562aa88a3112a1854353875f0ec21a6c303874f14911a9e2aa88a3221d18562aa88a30ec2228c44a85550c0e1854881875e8c2b1554451875f0aaa228c52b8615222e1fcc3538889170a2d8a524c65b0be6513c7e4875714912e565a58b7a96c72e04554875715752d2e5b18a591f3e2d2a5c2d11114ad2e0632994769563056c3c345f784724e7222ac0a30185086610c85f7279908763848669274a3e4420990f9043a1b9c36289ed08aa41f424e80a9235d1b9e87c8f91047e087420987090cd24e94558851927f205140b189d5166e12721ddc3bb26ce096c17e86e70c9e07fc9c24b7d8e8e50425b2c5f90d1d169e01e803f0c7e169a5a6ce611cb217047224b498ca6316a5a3c5f90bd1226e3a986a11c61216644d88591eed118601c803f0c8a11822d3c6d90b4d2cfe54e83b314c50836073822711b6083211ed26d06421f0c3d289708037006c11e4b3780363f8a441c01b11052cd600d94909653006c97f4b2780363c8a558c01b22591be600d86f88b6f006c2db4a85803645aa540c01b219d29fe00d916c944f006c80946e380361b8a180c01b0601283e00d8fde940b006c79849f58036420a4f8c01b210127b600d901093cf006c80a49e5803640321f3c01b07cd0e0e00d838293c3006c594486f803621ba4eac01b1f29273e00d8f9a9377006c7bc49b980363d1201bc01b006d024e00d80929357345c1388e52934f1d2c9ea49a38036420c3669081074a05cc1e290b6933f3f5c0e381b51b5901b6028806c80ff039403f440189ce10024cdc74328950e6e37a839a8e9300f43a449938aaa3f323b7c7470edd262e36d93ee8f1b1b643c649478c6e251a094c3cd025125fe2228a848fbf0ec43ef497b8db652f2433c64710cd25de0798f3892e305248e1496b821649ba3b6c0f70ed90aae21082aa808f1154023433b81ea0cea45cc3cf1171016e13a805a92cb)) (q (ReplayFast.packedGroup 6 0x327607180ef1aa1326e6d68e3d03923512649cda503663802648d46f1c3d323e21983e1092d193e372864f21b132366da81b11d1d321e06f80e519ed28064ff8a21141a43bc5004441888238da5d3c6b50d961b244f34b5b974e2d6a642c3b51551320650c83b714d5185e25a861698ff0aec7c7404381f6010a63ecc7b1bae36b40de8e2698f731ec6f881b11b4931ee0d5906498db01f403c854098cb06a46ad4b239646319469e81af1b4931a643c885e98cf09148364c658352069c69a4be781ea010a19bc48d056e1762197c32f20d90c0601d8b4085ff428c17f833682471b2c3648122851b0c048514075851a01d25ebcbd717ce391c1188e8498b702448cc4c4f9c5230a45288bc29173489445c4c4d82ae3d7a14ec6210c660a72625c281051e18ea624c6210c660a6a621c625215130c630f93e497571b6c53842938872106a141c283052502ee0018fad175630cc61880bb171130be96092bf02fd30961db8a1098230f448924c098c4a4e8a603c037139e0fa25a2c1511689300e8b08241050a41b43674bf3805a2fca5f1d219230a2f8a5ebcbe717ad115e5fb845697f306c46c54bf7805e4e322f5c9830bd6286a5c7c003052a2e3c63c8c850ca2310a53bc43920151ece53b87b297e700c40bf4123824626ea5f7c1b71a55294e24a845308311ece3d98a531a6e071c6cf4bed80f629fa5f5c1a7036206cc6f74be98182024a5f3c235045a08cc5458e4e97af2a2c5eb4be5a65600da5f1c59d0d9d2a2e111921b15152f5e11782371c952f4608491b8979f015c11d8092972b46ac5a04b859bc638440d38db496ef35446da81bb1bc5267e2c4858b1d391a664cf8d5b1c4e06bc6df45718ae21a625b7c02f23dd2db607480dd1ac12dae01d925096d3322464386ce96b32d647344a459a4229146b04b1987822c625aed273016e025c6ae473f80a61cfa061d2bf01852d66218945e96af07748bf4a7794a629dc0da81b11a552d565aa8eef084e3b825aac43108463b9a591cdd71a8a06ec6d645f19c2235440d78db4888335840d78dc8882f10f407e8b22820b11041ef84330be2105a066c0cd02090dee119837a96a70bec19e437b82a646ec1bd4b5184c640641674b37807608d4075815122852c9602b8b24827f042409f4b2d884e22ea592c301006e077ca0e4b23a57e4cb258fc5a104e2286a00bc051002d003e0a8800e963b4bcc0a34b1b98c6001c05b477b9fca1dea58cc2fb21a92ae60af92d6956b1c1417d83649537054c8de812c9533058c2a04a958aa6157c57a4a9388520f6c5c24a918ed21dd2546c287270d2a2e5458a8d046a089c7364a8d9516398c1158e84951708a411b82331ccd2a2673782271d0d2a1e8ca879294fb10dc2e94a278606289a383c7070a3d29ee2aa8f7d172929de6d08dd3035e34e2529ca53038206ac0de8d2c94a71ecc0d481a71a611e9e46387a7034e06b469942c38586421a463ca530f4e231a529cd371b3e07246ea4a5182a61e2a527cd2508b63b6a526cd5108d63a52525d48b08da11a46af4a2b845e08cc72640138852004a469c8d3135734344d549cd8c8e09443a184510cba2734430883f11263f4c34f90c0939b1aa434e920687270ed4129864728f20e4a2dbc6df0b6d23d62ab844f11e91be63b986f893471ba42cc8709230d24660b581010fe1151e25a85690a8d243612b85970c9e18ea47dc25311f523e60298b3691c3078410048b98c6218a424b427f84fe0a3415f487580560342436cd0504e2380a056c0a7015a0b42408c03b24a51e6e2d793252561129e0799295091a4dda202c431094d02ee21083db08d602ec20282b990221e6a144c1df057211042d78f4b07c20a22431c4ef02124bc23d3c1a912311e366f28d6f063a37623bbc58b1bf11cfe07a80928aeb169c2ba8b5f0ad22daa393cd971aee162c6cd46c580aa015c1b145758ade15d235bc7270d6e09bc13a8d108d6f243468546999de23bb2328c2750b42286a307c6fd284d169e2b1855d0aae2d622d1c1cb1b4915c62c485871dd515ae2b1857089fb15ac27e45599b4606bc69d44fd8b4615645b544cd8586402431d44cb8c161a7c2a243dd8796158c0bb943485ff0bfc10143178f4e353218ac23316810c4e1e8892685ab19ac13083cf043e446c45c9379014e0b52188cd091c5a116c71b424b848a092c19e42f991c21a5217bc64523da40b200ec01d15fe007417c82f715990be600e8af485ef007458982f7205a210444a801d0c8a42ac85f8b11003a13343aa83af206e29d217bc4bb15d2007625d86c510c6294c17b801d0dea29dc5498a86803b0bdc4318a690d6e12cc25d84cb07ba1b144318a5305ee0be400e86d906260c442a18a888627132c2a18a7a862312cc3628a530aaa41cc445801d0db21adc25d84cb07ba218c17b82f90c8a1cfc7ba87550cb61d7c1d783c50a8623e451589a326c62cc217cca8b152229f4436873f0db2194c54c85bd15350bde3628a5307ba3fec25d86cd09661b6c17b8a4b10da2d54592855b0c8a409c866889111160f1477d875b0c1e196c43a8a5105ea434c55a42f78d8a294c7fd84cb097612cc17b82f90dea0c442aa90010a862c62188c54316a10be636d801d0622156c18990271122222c77d8fbd0eb6183c32d887505ea0be42a185f323222932189c5431645) (ReplayFast.packedGroup 6 0x1f403d91629e8f08fc1b44f458e421a5279fd1f31e6121860b192c310c13cce9aa91952345393e69f94028567122c331848305661a5233bc677288538de3258f4a9533141c54c435d87ae0d749fb4a899c6e2a226cbcd97036a06ac69e4a999a422a621b3ce4f06cd37f61b1921304411dde3bb8dfc84bb00b4011802b04ba2a02058d2b501613cc634b91a70d29332e210842b19953c9e8f292169e470c743e04f1b8d2a1a5c32f86049e33198433185809e231c2c1b4490d921a4852779c4bb25522ca428e4cbb997620e2082c80b020a0ca2778c22b002d398611782371cc1363e01d803f1b1d26fe31389be9db7198c99e86949c1b1bf429b8eda9417173459c44a588b6129228fc4bb0a3d28262c28e0c843b166410e4a07941628242aa8a0687df0fbc51a4ee78e8a196c1288f8696cb192c5b24ddf87063efc7f680929bbb0f9420e4cff99fe377422d8dde96fb165432b8b7c9dcb00d420c4edb8dc21cea765c6471f153a163228a109cdf1b844e791fc90e716544394e6d8dd239b2205c5f508151c4636987109cdb0e1c39c4e679ee24482731c6e51e49396636087389ca31b6c4e34e4fa6fa0db2276cec11b7613b4761439b85ea0e6a725c65f0e1217d499b8437261d1e466698fdb0ea1102e2058790816302c41108f6905f60db2724c6d324064482430d2e70d1d1fce33282e726e509963f98f1110c1079e132830903cd18b6312862d0d1d391e4ea8c069b2b11e4a01472b9b2a1cac7124d9f9b56374c0e58d9e9c8b025c15287da998b1b146624e398076426c4b54e37845208cc7344e31990e03746a24daf807208cc1398dae9c5b1b848fe830313ea0eb2715c243040138a6365833f2839380e9c090b28f6b42745fb828c8ae315c43da4df79bee35640de8d328eef1ddc6eb490d921a095c85e4daf81de3f0a3edc23323f115c62b88dae8f6b15c471d47998d6a1af439d42e181ce20c413987990fb60b820bcc10b12d60e3c3cf87b502f117f62fe85fb012507860f094a4857b0af471e4a5394a6380233dd0090d0a19ec1594df99c7206ac7674a5394a63a826fbc1c11ab1294e6938d9d1d863ad44b5911d106115ce5298573267d3736312862d0d25294e3318499267e17cc5294dc9813e49a410d80369b8f040479c4dc38dc240826cac72b1b2935666ac8def037636f26e0c2fb2145312e3b6802f25f91d8e62581ab0ec5312e6f781b51a751cae6258beb1b4606e46d0471f8e561c7c3674db398624cda6d8c6270c5e1a4a6d7ce3d0b0a38da6d5c1bf038a36a26d2ca8d050e00b49104d979bae35140e08e26989706ac0d38dbc88ab03ec625845496bf3b540d88dce968735646de81af1c4915ce21d84948ad715ac5af8573168536566ea81bd1b551b1e35d86c706cd2e0625684af1e9d21861e48fa8880b116c20247238e461c5c367409d8dfe2e0204dc09d013621826c9c6e9230d363618283689b0f10f421b83e8971b191c5c64d858da643f26c1c6ed23b21c4a6c0c6d50e2535ee8f7921d0d2535e6534902d14c50e4e17d838121ca1bfc9f443898fda1dfc1c9438787120e1a6bbc08f22dd35ce7c0903a9ae329a41db8a169adf40b442086149adb2bf455283b314d535ae6c58ea7063a39526adcd43038e36aa6a4c0f72769351e3268f969a7f189431686948e03000c1f58c5918e652d45d492908abf157c78c870094070c741388a02821f18a4310810f0d1d232618188c906cd34be3309372937305bc7db48c982de48fc91e89b9119134967728ef30b823a0a5f2cbf317ee04645f24d21888e110c349449da2a612725fccbf91ad51276331849c9a37110c9914cd1800610b42108cd09833000c5cf8c3717b2306466b818b88b6062a688cbe711f21a52175c05300b21252174c2e905d6024a686cf7116c5342e17682ef012534261e58aac89971d54265875290e71d1437988731f790e1e1c380929a0b194ca354cfd82e6446a5c8c63f03e52e3631f8a1a911b15545c6888d108e1a7c34d9072911b22345c6c5550b19006648e8003007e30546648c6b173631447ff809907b6077400c486b97222e1c5c18b8b10d62e325f3c05317cd0af60d58ed485630ac415e863a99f7070c6a04cf98f962e9a61cd0910ea92fbe5f78c2d985a06f40e08d34985b34f40e38da497df356c6df81bb1be1231e1ed8421080d0cbe1228291065d15663d388c70ab206cc5f74c019e960f047ac4adb95b630e460081c51859326e6578c9a99c7340c67e81bd1a35337e6c68d71037a35b2657ccaf2859331653f8366998737dc0d58ecc802703a400949118d9a2442660cd2f1a7d2fb617d8bec8f4f05cc3d348b991722a5209fc149027d30463828c108f3709143cd49078d96241a607c15f1f55259622989648083110c02047c1807a1f025ebc665288110fe072843e8c37155c30d4b3b845e4daa56dcadb035a06e46074adb996a06ac60d484d909a2cea0f8c1f102520f1c5574215842a0b3254ac6310c521262545ca8b17ad213654a884d15b532fe3708736821b03a40864c09997e3024a304bed97da41b265fcc09053218bc2494cbd8b3616643188629287d32ee30f8627059932de90a906d06c932ce17f82089927324c6eb8dad037e38f2658c0f720a5324e64981a7035a373a657c1b7036634d2654c18d1645292e525948f2915))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eac42ec0150332065431986cb0b2e18842ce829b10ba428c103915510152176319862105361cc43998cd50fbd202e36590a324ee000c1f58c79179a311c5c98be11406322a328c2331561166e00a800307d61b2435a9020887f000c2cb8ceb173e194462a401b8336005600d9279002906760018c470b42329a00ac19d09aa0052124c249046e08ac62f4249992e08a463841938006329c5c98c0b085a10fa00ac24903261a340ce82490e5a000c1f592570036064c00a880b0a7a14fc44185990b3650f4025929b24c21b2c19e8d0b05d245546158bcd051604942f58b6a8493005400d86cb0492230c8514249833a13540c991610d7a1ad400d87370d16067412480531172005493088eb11e623a40c986bd0d6a006c39b868b0942336a124c1930d7a1ad400d8737033a111c00a82490d96428c19c816910b90dee0c681228493067429f819322c21af435a801b0e6e0924345819d088e00543108629166a344468582e901b622e4a59946324960dec26a9261110645546158bcd1916311c2f584e9845e2daa1d0c88322a9010e927819f00830a743ef401b8702064c0ce816f0e621af42cb86b5008614f45f383a10206006c27480408fbf000c2cb8cab19e62e8c3288c5889d3091c1b782d705e2250c47288b3117a1f7c4854043833a064c123816f002a458414e80fb16521b2c3108f050d6a1cc439986bd0b2e166429e8043179e250c4a58bb309d2329a198d1551955064e0ce83310e5a16642cd800307d61354405943d19a21ad439880150d96428c54585970b3a223410382051eca08e41358c49148e1dcc0c988cf017e00dc083925f11e3000c01f812511e1233e5398a6d14ce1b64a348a68911b06741988731002a1b2c26a90a3119e127c29286330c42498414b8773032622b453988e511062cc44468a6892cf2e3c8aa8b1e91e3502c2f592331791233e0ce83310e5a2972198c331118713540ce48ad8b2e29ac57e8af712ce2862198c3310c4218a4348426f84de09cc5c54331802a06743658733214648b419848a98c52188434a437b800610842148cc8849b05440a58bbe802b068435e86b5002a0dec126868b0d1a1cda126c8a90ee622b42cc859b033a14dca1e88a90e5a00542cb859d049a30049238a471186081c186857519d630dc6418ccd166e2f62461ccd104d615d445fc003007e30dc64185eb24650a9e00183eb0d7a1b2436185970b3a1ad41538be2849b06744568537002a15d43868c55190632541268bd8915b22a40ce85370ee615fa454c6bd0d6a005439b8b2b06610dee00a86bd0d6a0dec39b8773033a14dc0c781a30afe32f427e8c188ef7000c1f5810b168a313a2f5c15102ae2f2a1bdc015033a1cb42f5818f06f517ae314862125361a521bdc015033a1cb41bd85990b3614dca1e804b000630f466d8c5917ba307c64c822f0ef64a821bdc015033a1cb4198c70d0d7a1b2436586b516d22f7464c94b506f500560c7819d0e660cc40b787310d7a16642cd86b50742110c00d8537123a50f43d88cd1034617ac0208055002a135e26b8c3c8bd7247400183eb0c66165c3108f79053217ac26bcbdd168a307a1d0c19d0e661cc41bac6290c421a3a0cec19703120672126c31d06f50676467824d0339012e02583ff148d06760ce88cf0f321ad435e86890e710c9e09c9276833b2c5c31986cb18a60eac46783730f32165c310859d19960c9ca648f7d05363d7ca398339066a0dd46198c290742308c0ce8c27115236ba1bacb17000600fc93e8c51013209d405b87950c6a22fc0bb88ac864f233c6298ccb162e065c1b9879900060fac31986cb0b2e18842ce819f053651cc19c833509ae230c4b688f106ea0c9c18c8be0919f065c0c488ce96eb308c4c1819d1435233e1c08197119e067c92781a1053a2dd439785970d1a2e3c58f86330d960eac8aa4b75832e233c0cf924f03420a7431986cb0756059c35e86b50e6a2dd4345801b041a3e04630812f22a93e0602a805316b5328e5528a19076a2bf2630c7f101ee2792106c003007e328c6058c351726311c63c8c61085609c4027820c919f065c0c48f7d032e493c00185971f021cbc4678f5f0342532414e8f6d249a194462848cf832e493c7be8f810e5e06844678f6d853a000c2cb8f6c919f3df40cb81a1249e0a7438681390c661b2c1d5800307d621dc6518be1119e32827c0cf7d243e314c31986cb0756065c927829d027221dc6554c538342065a628cc530b1631427bec19f032d0cc600183eb0d7a1b2436185970d6a090c1988be2963f000c2cb8b93188e2c7c6534f79824a309c0738b889ee7465c27e4c15800649949398c149ebf4a0c5c44cd580060fac310859d0486432a665c125186603bc6134c779996000a26bc003007e1e145a08c6318662ffc26b8b88988b31641128c72986b30ac0ac8ca28e9331643a48c729767242c47283b312b10cd663b8335045a31121b9cf5f06e630d2025c05100962eca595c5970b3a48b41e09472962f000c214842b19a92c5635e86c300ae0ffc1a78ba6948749ac93a44018b322c5458b8b2b0802290a7b8c24506713db66118c2b1712194461d4f5f82b605646144c77866a31da7aec28723f53d5e4a189510bba252a7a7cf5114920d8c38493c88f8309c43e04a998c52188454c4f458c5218847a286909e9b) (ReplayFast.packedGroup 6 0x2f0c6148fad06362a5c2ab8a8e825f043c06086cb0096428c3198621052e4984441859714da45540ce40c18096043c3148621031a04bc1098243017e030409181971a42007a097c6330c42012c14b8629021e1a4c8a986cb283a063400c80150c6248f4828849d032e02c604a8b5a8097012c0b3812f03463de40c786210c52043c34980150b2e167460082a7040e491c0488089061a065c62d84b109ce119411f8cd1148e02c42f5818a847f1af4361823e8163000c01f8cd1148e1df45b5880705562f4a025c04b002a1dd40b3812f003218a4365833d0161059e09781a31ef2063c36486210c52043c349801500060fac35e86330d86165c35a826b07820a645f18f59198e2a2c048819718b612c4273846502ce08fe04a8cf882cf3344523837b02ce062e5ff877b1785059e001803f0bd618d43be8795100e499c1558c12825f006402580150d7a1dd49e9834b031e068c3108629021e006434980150d7a1b243618ba70f96148c0cb84432099043e00a85970b32043c1228605088e065a087c10f0d9650743198621052e0064441804b0d0e45544568c2b194a1624650410f8096166400c800307d618cc36586210d6a068c5958299032e46a419e80150c521dd4058d20d078501a60018c33178630a40a98012809718a431088a900961a4431086b5002a1af436486330d961c84a4e90a3048a0a5c62c8b6919562ed464c404b8032063c61e8cef035a307a021c6330c420a6431486bd0ed633bca5a94b7140d00660978019008606540cd81990d1a456494d829d0d161f7a021c043025e006434586cb0d1a02c426a819f03420624917888300960cfc19c833080971a2c0348cd1009649dc186895513ca0ffc1248003007e30f464c8125189902c6021812f0c420064345806919a2012c00a8629299602c4283886081634a6c9178373000600fc1f58c3d193233cc5d481251cc217b2021c12f00321a2c087868d008604bc0588018821f006409781a1016308fc0cb40198032066c0cc8195025e456494d888301fe0764087868906e90066058801911060054097800307d648dc365816706ca067c0c5837580060fac365859706720a748aa819d17c22b121b2c01500060fac36585970b324a6c851926111c629c45398a6f14da260c2ee8fef024a17ac64b84e917b5059e00a86cb0f9a1a240b3818ba1aa45820b3d21f0d960ce46b68caa816304bc00c818b0162067c0c484d502cd02c600a818b06ea2a4412386bd0b2e16642ce833522760cfc0d290e30162065a19ac0150d965074169c9b9032d062e00a87cd0936005400183eb0d9242d491e4019825e00640d094a70346063c00d86cb067a005435e8375087e2a44a6283648257236c398401b802a1f340cb4019831e068c09794a70342005400183eb246e1af43658b15066a0c341e0838700362474629922500960db428382d30316355415087e70afa041c23280190256207c1bd80e908090dee5c48b87170604945a2412b80061fec3d1812b17a64ab45e3401b962a529c00a87cd0d12290c00d4335962a005435e86290d96188491d904706da2a44347423f8206110c507418b80062f6c61d818b19b104be11f8195047e135411f819f1ef20dec31986210536062444185970b3a112452e806918ee1e641b98335040e080c09780912646279219ac6330c420a6c001803f07d6165c5c78335163e09bc50d8fc300a252823ccc23f06f6067c4418189089229740348c771ef218cc310829b000600fc2cb924f0f6214e45c78a83163e09bc1728fc30faa05646318c1710622e72224c6330c42067c14d8189002a1b2c2cb859d28e611243909133067208368aa820c889318cc310819f053616742cb94730d961e6419c915508911e6600a8139247514e63198621052e000c1f5859716e91126615925d11590dee0d0823f832e005435e86c90d961b0c35a823f0306066454c92d913cd08fe0cb8015089208fc54c85390426312405f837a84271b2c2cb859d0426081a29cc197002a2a643108629047e1a4c22488830c661b2c2cb941d052e259c0c68d1b16b508fe0cb80150b2e1664223916325762a6411f9166889311240c781a3032e005435e86290d921b2c36186210d6a1a4c54c8d1b13cd112600a81970d7a18a436486cb0d86165c31085990d6a111c8b192bb153209140d1818f13ce346c34a86330d96188414c833d087f005431986cb152214e20c9c8d11815059e00a800307d61af4365924f02ce091c7db829d1eda04bc4f283ff226e1cfc48e836d08924c340c9843f035a06e460641939eda000c1f5859717c230d40ce897303251cc660a886a8b37013c0058c5f18822f1c16e8c04870f091c35e86c90d961b0c35a834b226e279a0c5cba103163072109ccd52145043e00a808f021d006e0018cdb1746311400940158b360e1c00a873124f100561c39279003600540cc87990b36084c42e8015070e01e47d5485d8c420e1c03d86330b2e167414d82030fbd1e6600d859b0c661b2c00a8183075621741c3890b0332065400183eb0f32428c94d927724c223a448088ab076a2f823ccd15900290e1e00a888d23c20e1c00a888d0f3225fc04691de870f00544468101003618cc310816b0b36110c3988093070e21bc1218883117122f621f8ca491730a5c198488d8036220c00a859b02da)) (q (ReplayFast.packedGroup 6 0x1d8e2fb83688e9342345644731876629a2394c2b10d291c8e32682e4881b275420680368e43115c8048fd48e3f0f2451a471ba7b629a2380c3bd21391bde1e68a348d9f0f2c2b78b4f02ee113c352908e8d970f3451746c98466427c1bc42c9a03e0b2426646c39962326a35ec0f7205d0ace0bb8f368007000c15946b5800632ea12ec00304b91a4600191ae8cef000c33b468d80063c9a33dc0031cdd115600184548c9f000c716463b80061c7a31ac0030cf518ce00187228c63000c6a346298006364a310c0030e3518460018be48563000c15845ed80064b3a03ac00300e917ae001864e8507000c14145a180062c722cec00316a1133600184cc84ff000c13f428980060a222cdc0031259166600188648b2f000c427420f8006083a248c003092114e600191808a47000c4d340e18006038228bc003258d13fe0018b2689d3000c86c44d780062a02263c00310711276001932a8937000c98c445780064d82224c003268910fe001895c8147000c051440780064a9a08fc003023d0afe00182be880b000c97c434d80060d32200c0030a2d0ffe00190fa8743000c8e643878006485a1bdc00321fd0dde001894c86eb000c8fe43738006474a1b2c0030e510cfe00184c68673000c8984337800633d219ac0031eb50cc60018f42864f000c27f42e580063d2216fc0030c750b4e00186ce854f1bf4736429d8006520214cc25520510a5e1ed84068517000c90042598006198c313863904b109f6313862f0d1d09be1fb820284b30acc24b424d8c961a4a124c3cd1479090e113822d1c8102be326825b015d05c617d8368826f04dc0b8423f8db61b645364213959a4294583420d964a0962060c72b0182367c5f58da083c32fe46ba419d8dda1c4a0cbc1b91b3d064e0c98197038a06e40e68d36832f064c3b18dd50382350a0c9c193032e33ec6e94197835a06dc69c41938ec638920c5c493181219a42fb416780064b32097c6b91cb104ae1e28d96824b365424a412380a63722087c1731bed03060d68daa817f02cc7184019829a006205dc6bf122102c613e81e0812b025486440af8e9a246a04ac6110fdd01a60a78b9880b71bdc414404b887624ea021c669066d010605784568037191c47d401984520dda00ac42510c500461178bb08007000c44b80030022006435e86cb002a1da44db4015802a000c3ba801980aa014c61e8bfb035e2ee2008c0151e9a016402b80550d7a1b242cb8599290631b416f89ad134226944d485dd25023eb2001c019002206540d0819f0006010426a868d0d16005435e86290ed6006c3458247249e2e0414e8f731179010600881950342067c1938042803748bc02d8afa800700440ca80410022006c319862103420a6c26a86cb0032165c2ce800322be081a001c6330c420a6c2cb8539171e22f458f826f1436000c50c4041803618cc310801103420a6c02186870081010e00c80110312068444184d50272491443b81931855010600d86330c4200440d0829b0b3a165ca3980151106062431486cb1e8a1a5419c913309aa0832001c0032502161c62e401b833e004600d80110082010c0cd888322b24a6c05d80948087006c008801500060fac36486b50f9a408200dc01b0c661b2c2cb862100820a6c0218213171e50741d08b1e8087006c319862100820a6c00886cb0b2e1674a39941d00861a1c8d683a11015010e00d86cb0c661884020829b0b3a165ca39941d002a00647a2804280830664008401b8336004602580690032004400d8883008202c494d80bb8d1a0dd2058c0190022012c034859d034a010400d801500060fac35e8599048e1a3491b877527a6065c438834b042205bc7b48e2907aa09ac1778ef3165202ec12680bf0162162466c8c6b17aa2e6c47f8bf08163000c5ec8ccd17ea02c45e840bf952a000c1f58401298206cc058c00319ae116c5cf40418036025400d8003007e33bc61e8bdd19e62e8c0928151085a01048b0833f061a09ac8c1945f036631cc1a78bfa812b4a6c020406980320044a5386cb012a0cf4034801b002a18a42cc859d0786241c43880b1241a1dd2058c003007e30f46798c730e0204942f5842d1e7a517a04ac0690022529c00c804b0036063c1c38b15123a1af43148771002a000c3ba8c3d19e631cc092842d009e135a034c011294e012c001826b012a006c034868d298a30f467994b5024a17ac216874880d3004402594a7012a063c00d826b002a000c01f83eb246e0b9ca62828b10d6166c03481250bd604aa04ac011002a0f04169405b99de30f42c38ce68097004400c863101f60634025805b22a6065c9da80b10939016e00885970b3a44ec0d1801b031a012c00a800307d648dc02d88830d9650748aa92610d9650742cb8c2b188e2f34605819d1916049411788f71689016e00881a30b2e167489d833480971b2c0c680110b2e167489d81a30036507400a88690246065c04a8cd113720d92008c003007e18cc2cb8621021e012c05f829b1ef2084c29c8b8f163e09bc50d805b085a00442d08b8b178a0b940a887d5163648ca02dc26f18ae2f6c5d09139045a016c0a8917b102102fe025810f0032005400183eb0d7a1b2436586c30b2e166435a80c121462a2c097821317c63d64135818d017e26ec0918197020e025462d8cd1148e139c45f88f11856) (ReplayFast.packedGroup 6 0x2db464e828719ed0c7e02c8d5f07b600fc21186cd0d72015c6a7822900aa34d40a6807b177a0cb46ab831f1a9a4614601832f0b3e327467b878508b6418218fc0551a6a01646af84ef1aca0c7426a8d2884d3015469a80591abe13bc6b2836f00ae1bfc1b4830312161ae439b82fb05e60d8c1e284f31ace13c427a814d1a9e01dc0118027177a2edc5dd88510d161a4433a92d1049e3d946a681dd06f21e3c5ab82a104d209ac59d831f06323cba1bcc229029a1f841bc436ba25604fa1abc4e709de359439992c2868f167c3c94321864225c208ec68b1ac1044627081a4812f0d1c08e8e110222025c5bb80f302ca0762088c11d1c22066c6bf811d1c22025c1a38b771b6a25dc7438e8b175e1e7c3d5813f09ce047470880971b6a0d1c6f181bf1d422ddc07992d903b23a7c0478111094e3a521a3c11d030638420c2c0f925a905a60b4905d06ae03820b7c4e10b31036e21d8a0b0b9a3b92064d1751011025e04b81831bc5025e0af8ab9068e211404591df1d360dac0ca8d7f19124c141a58e8702a6354407c8d13012e036c01d810b03863a8494b818501920a840b7879525c62eb4748826b03363a2c469926f0f3613747f28ea30d1a2d620b7c1951afe05bc1a34185832a35fc1a3879d02df1e8c0c2816e86d73544232846d149a3a84986851508290d1e55c8d5103063a3c0e08de286031ef41b884aa830b25ac1a58e8682df066c745416188fa41a208ec1d1023a2e141a3811d1b6a07445c285f103663a840c48d7f021232340c293411d360584053886f009a05bc7518301281505be08e81d1170a06246bf818503a204742f88b851b6a06cc75093411d36029c43785170212462c7f287bb03ae162c74f816f0e6629dc2688e9525a63a42180c22b069239a20c2ce8703a204745c285f1030a36d40d98ea126823a6c0b080a710de014c026851710c6344c0c4818f1afe1ed47458baf0f4a1e5c1b58fb31c9a2a2411b81df242a3a8c8a6826b24e63a420c2c03b007235fc0c28d1282c310bc21184291d3e3a54748848d0a0641a208ec865023a3a840d681b91bc63a3c0c4834b1d3e3a842c3816106020d1e0c68d12860335fc072800e82c335fc2618e86823b05844328e9f0602145474a842500a2145c3c38de3031235fc08e858b1d364d046a881b51d1e0d2c0c78e871d160c6c2488b6a823b219474f83010a2a3a543c38de3031235fc01d8161084a014428b811d1681058607680e501be3a6c689922b1aa10476180850f023a32240b08e87151208dc5158ea30b5a050c1c341618602143c64481610b320d3c1a386e91cd208ac751863b25891e1e43283010a2a3a5428784e7191206ac747834b09221e1c6bf84e102cd1e1e74f842500a21e1c0ea8b448f0f3a7c212853182163faa248c35b15110c0608e8147011e0c0474d932310ca3a7c1808e9b09224b2408e814702c23a1c6bf803b0a2e0cb46a880df035206d46f18e8f06b62a243c384c38636063c7454491885610947488e9507be45da180d2c9023a051c0b088651d3e145c2c5842f098600bc248832d1aa206d4747835b15120c02248ce9f085e162c07681611d0e4b246bf803b010e02340478517191203440698465091a3a5477c80510a620b041b08491060208dc5158ea30b5a16ac40886048a633a545448530898704740a3808700aa130c74781ab036a378c6a880a7269a414ca1d80368987219474f842f0b1604740a381612592145c1ad8e691512013c180c0ed060235fa08ec8651d3e145c01581191bc606a40d58d511d1e21bc2618483091a3a6c74a842f00a20d2c1af8e87022635fc08e8107006232241d086290dca1e2c11182051455130e08c8de303523544089802b01b2130c43b486590ca21a44358e8f1d0e4ad43f385071bc600ac083811306b606a46bf8e6915123544027886f10e2036443bc8790b0521c6241848d1d363a542118a5090df036c07680d309063a6a435c8651d1e058c6448ea1035a378c884850109a6059a434c86506963a3a432c1ab0372378c95a8ea08a2f32240ac81570296054474f8e871b6a145c6bf44db86a60d1c26d850105a5218e4328ea1035a218a432d16903a2120c2468e9b1d2a0144211818d033e068c6f18b851afe3a2c0d58e8f06960d6c7438a891c71218e0c68de284bb193412e486196da29145b68b5c90bb1cf47b58afa909f1b8437f8d4b1bbd20e645a8d329063162c758482b8b12161c756482983a211042c593c08f9311444728f8314ea29ac2a987c902e642942a48a6d10821be444a90ab14e11f265358553285220647c18a7511ca42b4514882914e21be43b98c7514da1f2452d482994d6154ca148819215a28a4855888b1f46434488d8a5a8a3b0d1c28e40fb81f63d72335c6710cd6172a40fc1731645185e2b4861690233f1c2f647d18e863b2a13bc64720721f4413b480b80aa3fe23fdc30320911fbe3e985f68f4317bc3d0921526111f7e2b183cb07661d04466888b113a3c4a3eac6fd0dc212ec169434590821e0441592290b1e069c7d7429b868a1882122cd0b0c9a096c1df9365053609145f447cd8da648123e5caa31542409454e47b195460ed450b47998c8e3a123bdd465155d0b3e4df82ce8ed74b240d242bd857a3802395c663093108c676a8e27036636fa0cbc2311ca5030639581970181))) (q (q (ReplayFast.packedGroup 6 0xd5e3ac8356865f1a9425a875f1eea2afa012cfbd1f3a2642011c32f004600921bcc303136d0d5e46a857a804b0d5c3ba4023865e1d9c3b4837900f201dc0ec805900a6015446a857d092e1ecc31c8025004605fc0c791f486f30cbc3b287690e961b1403c807b0716133c314436395f625bc81289b286af23542bf4347990a232a19fc025004605fa061c8d5135e276481689c08053016402b80230052015449886b11e221b34061432f80a6016424a892b12720cbc2a9893c865f0cbc02c8053067e52246b1433f865e0cfc02c80550a4a146c498433f927a199c02c80530ee652246b1852713de221c4be432f865e0cfc1a3835706c635cc49e436380a6016402a8565107212d44ef8317107e210440a889521122614322902509424c5ca43919b1dbd0d5e19f8347065e0d5c4ef89b110161494a43898486af0cfc1a3832f06c60d5c0e8880b0a4a3e0c46a896f0abe25f21b1cf83157d0d5e19f832f068e3e0c02980550cb2114446a896f12fa1e9c53d4347865e0d5c1a389ae86af50ac4fe433f867e0d1e46a8774867f26cc197805300b2125402a89c509fa26744b488391eee12844518edf0f0213bc785432f80a6016424a892a82e30e040b8432b8b023e442bf432180b2015c32f9146863f014c02a87b3164615643b98a9086333fdc3aa43178aa63f4a14bd3c71d850a467138df1035a3b5213acaa515461f2c2a88aa084d31624504423d8bba412c1b787ea8457158c7de42258ee621e20eec34d0e71067e52d8a73033e29946b681dd07ba299c53a901b0ee629c43698b3f214243420cfc19f14e507d62ab8ef483bb35b4539855103ba29b436c902314c507768aa8a730aa2296c59f8d79089e408c812883f0d3a29c440a81dd263e0fac2a141dd8c8a239424f86630df217e4a07933727fe0b9c514419f8f92298a09fc15701d60c5208ece191bce06b475a40c38e161f5c27f40bf9c4e31946f840699f9e4342032c0f903b100f61d0850126f500662008520802f005c6ab818f002e355c0cd8d3d00aa34d40d38d44802f00646a28199003235140ca8cf700b2357c02b8d4f00aa34d40138d2900ca353400b803d229a35a42e085d7129500f6014807d07f634a402a8d35061a25c43d2882100ae353c0328d4d00b2357c2cf85af1ad208ac2e084270bcd005e02a8d3500ae353c67b80651a9a00646a280591abe009c03d8d5d08420f6c01e830d0dd225c400b87a504d609cc4018203012e167c1f8845b023a3c9201ec0551a6a015c6a780651a9a00f47b2401780b2357c6ae842100aa34d40a48cf7002e25c43cf87a50f52201c3cb8803106e21840348d6509de3ccc29782970b4a1e4a034c0591abe0f6c21080551a6a005c6a980571a9e01e495e846508064ab41ab8d6880cb09d411e403d9aba015469a8149021201646af859f150e049a00cc0591abe015c6a7802700f6006401e8d4d04023d94135859f027e33dc64380651a5201a46ae83db017e08ac11393491ad2025c22d811c817f01646af8d5d084201548d88d3480d3015c6a785af1ad208ac03440659eca167c03d8027040209ac02a8d350296019426f8d5c80cb01646af80bf00720cb43c987c710021e143ca8065018504fe02a81d1195101a602c8d5f00aa34d42d78b2d1ad100f602a8d35029601646af80571a9e01e403d803d044a01a46ae813f033e34a411e832104d61e9420b806d1ac104fe0348d5d00ae353c02a8d3519ee09d411e84df1a5101a602b8d4f044a00f402a8d35029601646af832d084201a467b8c8704ea1e1411e8c631a52499c061c1891a7901a6034819f1a5101a602b8d4f00aa34d403c807700f601f4061401980ae353c02a8d3500f201dc03d807d027234a400c8c8701d6025c0348d4d018708f413580c280d3008c5464019861a015469a81391a5225c43d288030f2e3f9401d814b002e354c02c8d5f00ae353c014832d1de235a400c8d4d065601a43c292b11aba0d1c02b8d4f044e025c013807b040644ec1358cf70d162182034c0591abe01e403d8bbd084210946ae8d650b5e462419f4019861a015469a81391a5225c43d287c30076052c02c8d5f00ae353c03c807b065a08940ee913d03ea01b47d98cf70b3e3584210932f1ab9005e02a8d350032005c034836b1a5102fe21084251aba13646b240698272239400bc019004e01ec18682691a9a3d94100801705220c5c6ab401780f60c3401382691a9a080400c805700aa353c1148d35029a01646af832d19ee00e40348d29027e0c6c3d78d57050a025c0738ba5002e10846b4914d1ab901a667b803900ae01546a7822900b2357c69a84d5032a06246b280bf00d234f218bcbb3293224c2134c31d063234a40d08d56803309a400c830d00aa34d402c8d5f09de3594273836f004e31b438686ff197e0c7c6ae84d9229a0c5a134c0551a6a01646af84ef1aca139c03c82688033015469a80591abe13bc6b284e700f209a402a8d3500b2357c2778d6509ce01e403e8d6100321502134d2c30e1a09a200cc0591abe015402b836f1a6a353c114814d0e1a1bfc00c83690fca0bec453832e863f358402a80571a6a01646af8d4f0452053401f831f00321f94197c06d112e351218fc03f00b2357c6b0842300aa34d41b7805706d20bec6a78229029a008c014832d063e0c646a68f6117da) (ReplayFast.packedGroup 6 0x3afc7458d5722a60a04147840485133a946568229046608dc7398e8b05123b1215ac051065a4a3475e428d832a3622143c1831bd9045e212842b1d7a0f7c75d40bd8b5a32b408b80bd1d4a0d2475c8351023e0e846f681bd1b75045e2d68241195a044c08a811723ca0adc15a8bee817b0dbc015803304820a3490a8287017a1a2c75f40bd9a2e077c102859f242a09ac05e410d821a45e22b2c27100fd024e120809284df00d4137455f887a040c00f454da29a00d4958454986b20d840704541856e4cd2290c0332529146e6ac85178a2e070c0df8d308a2f34e40e48da08a071b842cc8fe889ff2bfc1e683cb146e446c55244fd8e120c1c16944f587a206bc8fa44f38a161bfc96144f1878e11442b681770a9a1aa434e86a30d56186200dc3cb00351366173825727c10c2e25f830b05a50ea6133817d0751133e2fc824c84eb2ab4552938f10f2133c13a85790a9e42ac449888b112a206c7d18781153e2a8c22684a1064616440d48ff508ea19541fe8ef9155109d613a8aa089af15e49c7427584ea21e4267c773155509d627382748987131487344ab896a159c439449582ca3eaa248c0e31b0d11be6bb91de88db0bec37492c925ca17b2235c3d71e9d015e02b8e151c26161470b446786fa07ec52444418e1618a221ac15f23bd105e6869088882b2d3c35683cb216109de1da825304ed1036317862701ee0cda1fdc1630b410fc62c9863f26d1005e00b884e87cf005c2064245802e0912057c017015d0a9e00b82a687b7005c48c4391802e19ea1c3c0171c8d0e0e00b864e86f3005c2fe4363802e1842174c01705d10d5e00b8d0a851b005c1464347802e301a19fc0170b6d0cae00b89148643005c3f8431f802e1f8a17cc017132d0bc600b8b3485d7005c27f42cf802e1be2158c01709ad0aa600b8a7e84f7005c513426d802e1b8a134c0171509071e00b8a04835f005c4fa4171802e27c20a6c0171f09038e00b89ec818f005c1f340c3802e0e0a049c01713c101f600b89d480f7005c4e74037802e00da03cc017012501de4cf8e9680b3267c74c4057905620c4757405580aa3b3c2c58ecc80ab161c42b40539c1e09a47054049838e368a014c1b31a81008e33082de802f256401488e5002e008c024893d12160c0c88d904911b222cc2b1935a802f005c02a894b004600a447282f50db60e345d9807900ee015c029807b00fa194c379827b25de23641e282cb0cfe0b9c78b88b280ab016449a4017802e0124011875900a900a601180490eb2005c01480558eea01e4029805523be2c8a024c0c302e601e403b807b00fa30bc02480230eb2015c1958023127a24e44a586f322b62562024c02322220122061c173004601e403b807b00fa063c61780c326260122061c05500460164063851b1262030c49c40c7804610d42928023002e127c49e858d108e51b449c40c38dea4f3a011c961004601e403b81d900f601f4617831e80531bfc01440238e0a0f441bc40178046005c02980550d32060c5f74049879a2362014c05700aa05c2012c25116f9005e011801700b2014c2a78a4b092a263401289871f4a26642aa8988804b15444c44017804a008c495807900ee076400b40278cca0b3a00bc05300b238cc00b8055088206bc2358dc4804b0094011807900b2014c02a807d05d6198ca0182f90896256401380290af23eac2a089310bfe20a41b1402980f2014c02a89f9130a27143698fab204e222c7d1881f0a91009e011802512b2014c02c81250bf2009c4c289c513d6235436c90231361009e02980590046198c17c80791f56008c18f90c7067d0096011805300b20094013866328060be4225802913ee1bb44e083c500f2014c02a8fab103e423a014c3c50cc600a41e29117124a3dd449c4029937a25f47ba8fbd0ebe1bac4114027804a008c0298017078a01ec03e892b1f3a228444e885b00520ac4061802713d20c84302835713e5009e3bf885500460f1403d807d004e0124190860480931dfc32c874500a6005c02c805716aa175c4a289e30b26334c31f8a57075e01247708e7f08de3bfc15488df26da0f3c1a3404980a6005c02c805700920154071846b08ce371473d8eff029a0aa45bf40278da6216c3a2802300a6005c02c805700f601f42df860506ae0bc41c38ee108ce031c0138790818f008c02980170fe6031c46e402780b2015c013807b171a080c50d939704da2d321c3c46b0b8239fa178c2f1227d0d5e2ee945d05e311ac77742b1878a3e7444f88530cb2254402c80570dda0ac43698d830bb6175c7ab42b180b2015c4f48d812096176c2eb89f28053256401191f3129600940148950818700944a840298c960f147ce889f10a6008c36980c3005219646c185db056100a6011836f078a1bcc3258053002e0ac42ed8859227e00a438842b180ee016402b807b0d2e1efc31682b105e1030e01187f311b2014c0638016805311ac2928cdd005100961e2802300b2015c029893501861254525802513222274692877f0bf2263c84489948187016449a83c5004601e403b805300f601f41ab8125280617e4225863911aa0e1c1c8889d1efe1dfc0618f75211226d21c8cfbd0ebe1bd44d44387930225e44b48975157e1bcc3298fbd0db218fc25a889d20de21cc7808f7f075e0bcc1c8920f222a243a061c0c31301)) (q (ReplayFast.packedGroup 6 0x6e40b7800e820f001475e80df8d4e04fa002c0351c3e019c76080131d86161c1fe800506522bea002c1071d7e139c0338ec1084a00fc01a8e1f02b2004c76185870a5a20b4403840307b20aac75d84091066042c06f80048217088c2f1808d0abe3b1404b92b1045a394a083c4e7007e019c7608425006a387c0ac80131d86161c2968833101a03b42544067806a387c03381510215019e01a8e1f00263b0c0838ebf0b1203b403385350a123af40288163195a04fc0968097037206b475c8ded02d20d2c6c48ea500760c5209fc03500260a5a096c0351c3e004c76185891d7a00fc39f824704823a9495b8e52820f00d470f810701be019c2848ebd00a2140428584e7007e32b426a84d109a6362475d8d8f05a60aac40488071fca1f1c3be812d0f26088c0f6830d0b3e461472940678a123af42108066823703941408d16820f00d470f8cad02ae054475284db1b1100fe083803f08ca00d470f80131d86046c2c485871d7e3b0422190512556069208dc03500263b0c2b58c69278d041e23280351c3e004c76181071d82161c9e381ad0aee37b481f902b15fd041e23280131d86142475e846908e23afc6a48d5681bf039406f8d17051e355a01fc0351c3e004c761803f0b0e1354760403f88ca00d4009803f1d7e0a5c01a8e1f00263b0c35e81ad1bd900fe96484e7006a387c0098ec301da11a475e85091d8205642178b66806b065401f8435002600d41438ec11b12139c75f842f1d86161429840bd88fe3af2039c2271ce500fe0c2803f030637b468b8099006a142475e84e700263b0c23484d11d760aac15c92e280cf134475d403fa3c23afa01ac15f028e0a8c6f680131d8600d4079887510f215d201ac1c31aad004e656801302be4a5c01f8ea5006a177c3f38d890066041c08d8153053e3af402880671d7e108c05e8073030a345a05ecea5045208cc11b822f011a39cc7458ec51ca602f475d407381d21e2a033c507258613cc1b98cbe806b004c01a80671a2e03a421a8ebe806b00d468b80678332004a01ac03f1d4a3b040ad80671bda004c0af80351d7a1454039930d259200cc0838d8922ee3afc086845b1d760ad4046878a806b00fc7528ec102b6109401c8051006a3ecc3d280671bda004c8bc828c806b019c6f68099007e3a94009815f046608dc0468e8b1d8a00d40e38ebe807f0d2c75c803f1aae019c0e08dec80cf060c009403f9572004a01aca931d75004e01f801300ce403c01a947d069637b475c813f24561daa09fc1c11aad00d60098067201e00fc656813f031a4d0468b85bb0afa15fc01a835b09021acc3428362827f00fc9648e1f0026019c8078ded0352355c91581a480cf00fc95a80670bbe069493488790afd019e95a8ded00ce387a085c4d51b11019e0d48d568027387c01f82a500ce3af401f8e1f029e3a940ab813f1d8201cc144848d251a312c8b492c91d763afc68b810b00c2004a144c0671d7a04fc76080731c3e00fc0a7832d2592042a09fc0671d7a4ad46f68439007e387c0d487e70a42355a033ce1f195a01441808163256a37b41d08d8900760a2475281a903561f9c94b8d571d7200c4015811b06be0b4c19d8097027e019c21388c10f8a3b12144c301256a37b41448e1e874300fc9644301807e4b2476084251c3e014401f814f02160a96a3e8ded051306ac0b7410b9b12003c760408d9d4a08bc144400f9c3e00ec0ac8b411d4a387c0ac81d70602003a01fce1f029e139c28385151d823af40ac8051084a00fc6c4803b011a042c68b82a517290a261448e52854b3b0421280511c3e056480782a51c3e3b048078ea51b12056404b803504662e949a087a522f237b2152cea51b1200ec760868b1d8a4f5c11b9112821700fc28385151d7a387c085900f2456355c0c681a91bd9042e6c48ec1084a139c7f5810b0741023604683a1054a00fc6c485071d82145475e842509ce14c2152c08d0a0e387c807922b1aae06d40b7c34b1d71023670f803f195a166435c81a5069604640468eb9036a355a046d42f014e0e9498980d101b2189c2cb8f0e807f387c0a78cad007e05bc046403f807e137c75d414f81da039406f8ebf1a2e48ac6ab408d9d4a141c76085151d7a10940288e1f02b2143c2738cad011a138c807814f09c2059c75c414f9c3e3a940358ec5036a111408bd3231aad02360ae8113195a08a411b822f1ce63b1472985ad0b3501ce217811722ee3afa01acd57065a387c7528097195a02cc0da8eb90352324414b8ded02321f9c76080731ce6391413588d306be053c75e930d0a2a02340ae8cb3006a023c2438dc108324c0c47085c90b560b7a01ac03507ca18a4100414f854a00e4119815701d6109481e40739c3e06d41ad8eb8802b053c2778ebb1d8a109c01c804d08563a2c00a879323361ff43fc8807118e0aac2df85c10bc6119473985a100e500560268ec51d7613bc0a7842b1d16109c01c85a5100e20b429785e50efa039470f8195002916962158e8b084e00e446382ab0b7e17042ee85e108ca39cc88985a1a51603746ab442b884e00e407382350f0a1df488987c7100e1e4c2ee88c6802b36248ac852527ae00521a8c483037e3b0a147c0f1013e03441a8828e880b06b41d0c18d1bd90d463269152851f454c12b8cad080e20d407893ec850332b407680eb01be) (ReplayFast.packedGroup 6 0x34ea0aed26905ce454a09bc5010881016602c8e0e812b1aa43558094826319940b0412583be08e42fb93a7040500d629b803481f71b8431086ff0c661cea058ccc31c6902863248f028123065c0928091010e023c05889bf02ba04ac09b409185fa065c05886970122049407d816905fa065c4df83ab0d2e34fc1dd864d26e64cc4618907f0cbe0fd40508605026210ec1a34169832e049486382fd01621a5c3748139283a1e6c00e84e48123024404481690495049609c812482d301e418f8f70824b065c05889bf03da3d5207dc0b121ce065c4df8f5505fa0eac34b86010ffe1d34399909d026609140b48392816304e486382fd283a02c41d5826101f60692058c2fd283a065c3748125210a3d549b793890c5e09f40588b650b5e09ec97381a7803a42d2092c2fd283a428c0cb86e90e9a08441a581b30446069c19885811e32125c092822f08a64ac435f90b4845f1d3437482fd0662147a0d3c2fd034e428a111c1b30e9a1ba417e90a304220c9c1a58c9a83db1d3426280da83670bf4851857f034f0d2c1088c9a832f06cc11181a703da0bf43a6931312c611b43618196836704048ef8f390365088e0f682230afd08b63a6900901ee131c06441a7834e088e382874d0dd20bf427a82d283db1d3410741a7834e1dd20f2c7750d3105767aa834b02ba42720e3c74d0562070e1338036836704cc84e41a78702505a0cbc3ab16460984054412b86fa0dfc03c40bf825602fa0c2c4bb0a4505fe2bc93ba82df224444f907682c3098c2ce844905a1056e18293de82b3092458841558a2e072c0e681c51a55054e366851c829f0b2c9a782cc8293007431d413f84b64f72084c109027d008e3a5802280ab01547118e211c4904fe3fb83b8825f0d5c9f8412d912a1544093c6f10a4e0d1208fc253076a155c0bb8f350c360e6442086a1112a219a08bc1770aae4484086cf3511163e8c30d410b96c622743f6861510821052083c6f5096a41cc44587550c0e182c82d40ef859e29c2076c3c322aa0012074c5d926ba175206fc08b0112040407f8f1a81b71ba41a68dc08193035c3318336817b03f419040a98c6e1032049c74d061502362678f3e80e714f429f807880e33a249898dfc80cf3aa4768870f1dad00ee35c880e806b1d2c3ea8773124e0d0c0974015856e3e3a009c485099a1034203400f83ca282a002c013001e004c0028dbb002a355c06e81bb01be345a00ac199002632b468b80e901ce3afc31a8e8a8027004c6ab80051b7603b46484013806a00ec76080151d86161475f8013083e109405e9320802700ec7608035002a3b0c2c28ebf0b0e387c00284ed1b76019c232847f1d7a004c20182ab07b23aec90e83510c9604b46f64013800a36ec0098d89021205240644067800a36ec9888092802b00ec7608015083e10bc9918ebe802b00d401d80671d7a005475f900f030603cc6f681991a2e055403880131b1200146dd88bb044602340b58078802b00ec76080051b76120c8b493231a2e10f4222801480cf00d401d848d00e6019c8074073891a03cc97d8b9727b2401468b912f1bda02a40398437264501ce0028dbb002636240848149009a32b475f80710cd60b7c21985a90b66041c3c54071800a36ec0098d8902923aec22d810c80cf03dc0334035806a00146dd80131b1204240a49170806b00ec76080051b76004c6c481090292013427384ed09de3af409387a500e24abc94480351d7d01c60028dbb002636240848149024e1ea441b803b1d8213bc75e84ed09ce32b4038853300e6387c0778ea527ae08cc114843b1d1639cc24380db055e19da077c0ef1d8a08d48ac8e8a81df00146dd843b094e355c076c1bb050d01ce0e8803b1d8200146dd84ef1d7a13b464881a7036212346f68eb900e640fa049c1bf1bd900ee01d8ec3000a36ec08592d9007600149de403b81da060c0768093022e3afc0028dbb0026362408481490076387c64881b1266a40fc75c8097091a049c75e87a500da089c1198e7306923a92076c0051b7637b407681a71c3d03b66f68093022e3afc0b680051b76004c6c48109029201340dd8d5724d244bc7d589771a2e123404b8ea501d23af411989da8127045c75f80051b76004c6c4810902920134076816d023e37b40dd81bd1aae3ae47d58977058a025c7528a8901de1e2c0938a9b083e024c3d2411f830603b608b8ebf000a32440028dbb0026362470f80ed054204240a481270f4a06c43ec8eb905760b1404b8e73044e0b8a08dc11f02fd024e18680051b76004c6c481490076013475288c10126025c07782331f664c042188ebb0a9a3b1208bc443023637b40028dbb037e06ec08b8ec2825b00146dd8cad26824c4490884851d8613340e58eb88237046c8f09341000a324208dcec3000a36ec0c1810b8366387a083c1971d8901ce63f82c500e6025a009c1950025037e0c08dec80cf10dc258403582c23aea009ce1f000a36ec0c481a71bd9001601a8013052e004c76180351c3e06b46f68005286244042ba403fa626414a007c11b1c3d00160098ec3006a387c20280131d8600d470f80671d82161c0ac84e7001e3aec0028ebd007e345c07284a501be3afa007c0351c3e019c760815900263b0c2c384e7020e3afc217852d105e3f9421780351c3e03b40098ec30b0e137c6c493570012)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c0e14123823251c408881230316282c126847f1c6a383c244848f0e461a4c32588b122a6248c2198f4b1a0e116c436424d82320444a3881230316282c23f848f01aa3c1c85c9215069e238c12681ab03421e32126ce55049a25020c5c74d01ea09fc9e24123823201446fa8ec90246062c11ac1ab1c5d062e0798947273d048e08c830301520eb2088c119022211fc0918051009e39e41ad80d4822304640c5874d01aa013c02880bb223649a40d281112592059c1ad85111cf1062e08c80f3223608d208cc0c502e604641e2804d126e073c3db8f7f1fa2248a08cc33101aa50c40c5848f031e00fe05381191d120f9c8848087007d062e06a81192862013c0288e79069e062c03e8e8903be395c0c380511d56364438082da831701440278e790a823a4c19884930ce219a49a785f70316347472b827111610cc606a94310e9a0024030804f00a211fc242847b196239e415b82c103120b141a790d71b223aac48694c31cad0ca648483cb12bd0c9e00480611b163a9c6b591be864327444ee8d0513ad0c7e02e805f00c6341c7078f6f0f8238120f2c1e501ea26fa18aca73144207bc582430b9c0206f46e7414f829e32d210ac6270c3e085213dc27b23e90406080830a81cf1c242e9400181ce09cc01c8000861703fc0798eda80770f4c869803b034206249c142ef835e435a118ca1d14de0edc58541b3836608c2106c645187101663b98058817b0bbc4e540018f0a02f479e8000835b04e425e84bf041a01ea077c1ad0da603ba180cf7f0efe509418b42e58ea61d5434d907485c728845088a17214a286a113c19f14d101b6113806c859f35942c58d608477005407a82b70476087494942cda866034a165c27105b90b2601680ab0506080215ed11b1465041e2b3810685771a7430442a7811e021c29d82a685730bec3a586e927a62ad42cc836c856b09d454e42b1919a22741d9914b1f8a3c4a157c1ef100a1f743218f0d118a0c9411b842d14a101a60348888855b113ca4942918dd21662130c2550792196c3ae425f8e0a436a12bc6e50f4107fe7bf877f099507ee6408afc83ef09444cd82ac83cb26fc7cc827c81230ef404841c98aae3f9a0ddc6270c4a188c8c88677239506b636d86d914bd065e37282ea832342b4087415d8dbe17e42a54145806600ac0a28cc4829f0f1436341419c02373c0dd8d6682470c0c1d340fd8eea0012078cb3f1595030e37f80c28053072401440e988221c1a06dc6790d06115205ec0e71e8102ee06d80bd01be03040d292c90176064c3ba80e9070604e419491551ada1a9c87181f100a903a629b92c881bf0a4415e81b9038a375a06dc19301b6030456d80e901bd027e934821701e201e410d9169269e027c0a3812300fa12441f340e9a69e027c934896308da051422084c101c6048c12f40df81b6064c934938101e245a49a780bb15b603048aa8257029e086c326872126c61a4c158814106f1036e0ae8192817b198477b40bb817602f40dc81c51ba102f670d81ad1bd102ee75b8deb03563872051c1ff0556193405183c1017618ac2bf80bd1b820dfc3ba846d01b6037c79c40db8eea199406d83d703e208c205ec1f701761994051862f07820aac19992c91e9e02f41eb80db8eea024205ec16503223eac9ee40bb8782028c0fb82ab0c9a0bec05d874d04b642540cb83ab05ca1dd40638d3f0122125406d40bb8782028c0fb81ff0556193417d877501d202ec6e092c908d62f5c17388350fe602f42228260817b1aec009835c817703a405182ab0eea0f040fb864d06fe02f41eb81f1017632e41a980fd26e6456424d81e481fb371c713869918f64d0411840bda1c620d405e87f281770bec37483d703e24df41b38cb9017614e2074c0a305561dd41e0864d0e1203a41bf80fd06ae17d453e868e81fb03a41bf870905561dd432686e90d2a392c6e3812b1e3a03f407b858321c62cbc1eb85ed0d3103a638482fb1b824b249c98f5081470f041bb80e901761c1415593d3273619843a581f70dd2258c2f68f510666028c32686e9055e07fc8ef8fab03b203cc6d98c430ba22cca074c66106ee1c140fb81ff03f60aac1e0896301460ad48ef8fab03b203cc6978db3032a310c0458a911b82181439580e8856b07dc382837727361d2c33083c1014619343748139055f13a40d240a38cc21d2c32680a300f50aae1c08b18854b19e4341849c85471bfc7f682f101850a7e3bd8b128483086c6c640778dfe130c314405990f20902029c05300b2161c03b42978c922aa4012810e851f1924012401380260b22061ccbf1e76030a146c6ff102109260b182488513188485141c3a8e2070c1d6428796120b3c58042418e0a1fd43a586e906ee0bec1c090e711da0904264876306790a062ab856315e9099e38f8aa2845f0bd41d88253045e47a2122c5db0bba0912130d2bb1e8e1812074c34901d20f942ec424b8cca1ca2124c6ff0bd904c631a901f02624bda00cc2fb13463be410f8019017509168c88aee84831bfc1a5881110fe059a11ac74d06060eac313862f0c720cdc24c41dd8dfe0772119c3cb02ee0e6a117c1bd0731088e37886d705ea185a108c241196d06ce0d981ed96be38f20d9c1cb037236b2022c7530eaa1a7c350860d008a0e620b4c445020201e2087c27514590126087851b0092) (ReplayFast.packedGroup 6 0x2bd401b8547081e20fc5868025159900be1e68a3f1466454437b402d93fe0f3451140159a3238947468dbd02a209cc084400180160c3405d941d0d6e04544ff8a23006e0f9c1e6929f07be285468c8e8d1d9a36f472a8ec7027a090c2148000801b02ec0538e8907220e2a004c0bb001200b400a800c805b40fc0f8802b8cda3bda00ad0530112022c99a8cb1014e49a47468d191d9a00e4a178e251b7a052c374830d0066045409084fd05d607848f2841912e239d4764806d0f490036004800b20a6021c0449269266a029c8aa822717ee50bc5f98c31052a0aa408a81211dee08140f081f106363a9c04e838a801736e475b81b11c390026a1880ba800f0354005804d000e40fc897835b15b602ec02680d50016001c1ad80d9005a035c0448221233e0d64843903f075a217c02880090a2207c47644009809a0354005800706b6036401680d7011208848cf903f06b2421c1d6836110be012c01e8525002a45a44d185191416173c1648110800f012c01e8525009a002c00a916901aa0a8416082c7058a0d8410f938f0436001c0a2800901a64f64071803701ee14641f1800d00561d349898339087e0b7c1d781870da2243431e831f0642015c29280530b160fb468f807f1cb500ae027938f06510036003803d0a4a0354026836104360024071851900960b140a2803707be002c06980f727b2139c027938f043e45a4006805f223602c40158031079605dc4e1402b9a0237cc6ea845b0b164baa004c04b009a0b1406a8361000e0514273804f271e087c1ac803d0016018c030802f014e070c004933900620f2c4e181771bca01ac6ff400980a203446fa4007809a087c10b80d506c20b14150804b001600548b48009000e018402892c900aa00bc053841d1d26364468e8eab0fb646fc015826b061a32da02ac0d5009e013410f800b00a2034c9ec808b010e106c88482351be9013e026821f058a002c0288ec9009e106c20e808b26ed013e026821f001601441628ec90b9632d406a82c7009600f4292801522d2139c2888441009e00bc0559339121a0382027cec7001645a468c80511d9200f4292800d00be4f643b68ecd00aa116c975404b8096013201ec04d00160354028805b06b60d641a78361009e027c01e8509052624fc42f403d81aa01446678d911d56017401e82d280bb014400591691a3a03540b1804d001a0024003805d00c601848df831d1cae08e490a8f5911f209ac2cf85b51dbe02dc76c845b268d027e0898549238a333a027c0d5009a0d640288ee3013e4b24270804e813f013406a834f1d62002c8b48d23002a3a741ad805b0012001c0308d99237e0c7472e921504d647e4150903f225e37e46fd407f80ba017c03182711e45016e374804d00160354028835b06b20d3c1b0805b009e217c10f8ddd05263384314405b8dd2333c7718335026e4dea027c50919c21002026c00b009a44bc02780d50016013481f8ddb203e217c0278e0901aa014473c85091d0239f42c5804f1c12002c02692491a1e03140d5804f18de017c46b8957125201fc49b865d08a207da026c04f001601349888ddb22360342026c04f1c12016c73a804d009e002c8b48d0f0542001c03090311cca47e4139818f1ce1016e1e7804f01aa50c40688dda809b06ac6ed400b809e002c08c81231bb5002e06a835b0015012e1a780d4805737d47558d910022395a005c02b02320354005834f06c24a9404f92c900962d4c026821f0196056c13581f11bde3a9c72a82dd1b15013606a92c9009a270c4828147123d0136026804f00a2062c5548913122e194c25a805a83170f2c6f78d6b02ee23ba0adc0d5013e4b241a7804b16a600ac08c815b24d21eb20adc02b01aa027c964834f00962d4c1b092a50232087c01883270796270c482814782ee1e32091c02b01a1012e015804b01a324240bb8936819703cc43a92088097035404f8361254a0d64015811900a237bc6fa8c1b091e11fc02580cb056e07c2065c693266e38da04fc11901aa087411d80cb091e122428880d11836110404f890d0bed027e08c823b01a2378406a834f06c205140a1809f1a0237641388def254a00ac003806103e20a848fc40d181aa032c284847f091e0d3c1b081450286027c11d821d254a00ac06883e7019e17dc59c811183e2038602e805f1d1a3a9c7678d191caa3b4c138870f0d91034606a80cb0a1211fc1a78361028a050c04f823b254a00ac02f91c903be056c0f88e8d00aa389472a85651a31032e08c80511bea3b2406591c90469032e02880d5069e0d840a28ec9023237d411d92a5005601f406580e3019e07c2065c05101aa0d3c7558ccf043a0d841ac8519088203846c880111cae17dc338890c8063013c0288aa90b8e247a015c1192236044406a812306b6066c06a812324d204441cf874d0232013c0288e791bb6343c247847f09120afc0158089010e03d40658e650696013c6ed80511cf20e7406a800b1cd6034401881131afa051c1658e42828f1d341418701040103463a68f53028e0f9c288840103ce10fc2d887fb041100ae0278e7d1c1203549348d0f00a239e4003805d00be0344015834b238a3a042c5818b1cca075c03f87bb04e2318c72192e31cee16cc219418b8d021a0c42e41238232013c0c581231cea376c0d58e08831703cc068802f0056)) (q (ReplayFast.packedGroup 6 0xa7c89a8a22821b0a04086811d0eae046208ecf7500590436557811f144605dc0228c9f168e084a022c177021a011208cc3dd2909045604a83c5022a446c0b98f7b1082225417283af2625045644e884b03fe05cc1d79380812b264c016401b8ee62bd457980951546006c08a40958ee62bd45758119113a1dfc08e8a690e9a0ef417e81390129047657986db204e00b208cc5631f7a04563ab8aee8037194c57583cb00361f7c7c98a1714d222745a3877f280d044e57e8b0b23ce2bca034c255078e01a2088c1a702724ebc1c0879b16a503c60d59096815f2b9c8168af2815311342278b3c805b00b4565405f846e074a016c05f153a2b0c5608557023e28440168a2f1dfa07d4078888b211209a4562402d805a2b340548225159102a60168acd1582017c54e8ac30e96047c508845708963f04420889505ce045c84483af01e24fac562405f805a0e340548acd1582410c4478773158602bc564805f111604b47d18abf00aa2af467e832281532b0c5608a2f005a02a45668a11077e4ee2054c5570c8e2734054410b8e9a0bf41ff40a9805a2b3455e93bb062615e45648abf0da6049c82f402d959602a43a6802d02161b2c5618a11145e158c9ad8a63077a083c09c8ac1065e40dc3a4410b821602a488d875702e600b45658ac30f322b0456385630f05042e054802d26a60b54088888b1df62b0c1158ac6805b02a41df931301522b2c3fd817315862b040168a2e80bf042c02f4111959601b402fcacb00be40e4508410b8db6298a054ca9d079602a455f8111022a042c1c0853702b9042e5658a9d0216044a08acacb15862b1420b8ac082270ac4531411182220bec5658a9d02160ac40548abf0eb2083c09c8ac90eea445c65c8bdf113a1dfc1b58bfd069643541d7912082232b2c54e810b056229c45658a9d222e22743bf87ed01e2226a085c563158502a605485670ab62c82054ca9d15961bd43af889d071202a408582ab1421042e5658a9d05621bd43af889d0efe1fb453c819f113502a65658a9d05622b0c054806d207629e2054cacb153a1bd43af889d07122b0c44f885302722b2436988b720760dbc6e083c11449017e5318c2515950136007877503f6017c8aa9269015205cc81f93351962025c14086630d2a013432589ab05c502a63ba93590152079202fd31322a9013634a86970c9647c2007d155223e044c088915502fa05ec0858e89006e1c143308771001e15f42608e890e0a19843b88303264e09ec02686390a2a13741f4400f822645540be817b02163a2401b87050cc21dc48ab92df06064c9c4e4800f00f6017c1c3400f88fa003c20787e91b61044e8889154822345540bd810b0cc21c143b887e71191042e1e89154821316ec1e8857e81f70dd41eb40f59b9a1cb469f40ef8eea1a3a026c70b009a0d9a050cffd014103a612882d904f1038e99a802881c30bbc1bb40db88ae122c7ea40a385f6028c1e0941e81b350bc9d840d7a59206240ca8558802f193478e801681ab429c40e90e8819301b43a9406f82ee09d403740c18766089a056c2e727ed00160cd800480eb403c1e1807526e500a601480ac811f01b43a740498092030406a877501b203cc06a92d503b23ce404780d70d1217e42f986730cfa0074079937f0aea053c064816127b2370c7b183e10925035e0798f3925aa035a06cc0f301aa4b5479c87750d0e035e9d4920a81ab03546f88dbf037e3b5206ac30b038a168c6f840d38eea324a068d0091a7d02ae1e191551d6d00a605580291a6206dc6d4404982aa012205dc5750afe02b2039c3bf00e502b605d8b4280e7096c05682ed019e096c05e807301a20c0c06787730e9a007431040d18e9a033c34491db275203ea067c0af04b60efc7aa86e90e9a0cac1a69418815f096c1df9327019e02bc06886ed077e096c18191f520920f140b993f515822bac32285631b09034606780af0dda0efc181904902e6096c8fa83c515e6034456540af961e033c1df806d15922bc47c1902715ae222c0578fa302e615bc7e840d1889e15bc84740cf962601b4566902711162bfc7d18303209205cc57a82811fa1032e51f90f3161d02ee4578d5a81731b4c36b8a60816313441a340ad831a4f72055c0290372073469640a196f2155c5b9409f9daa07046b3409d8ade271a04ac773003a0a2203fc21f03763be48c880b908221a2435c859d05d5011e10d804700f60a940564047897e086c03d807d04c6011c06780db05a101c615781ef28b101b63698baa80d71b6c077406385e61ae44c593ad120501862a983011f41017e26e82d2809705dc025405d8d46025202dc3cb021500a60e5802880af0f040d64055a5460ad200cc6e90031014e3608152809f1c2c0a2404d898203a2025cf35072e18349ca403f889e196c3b0889d1efe151435486a5014100f632282b28067055ca3f40318f9229ca017c63704b100b62b7884b289900ae649834b0239009637e843f04da12cca2240159fa2489c55f400da29e2c3a004c2cf1a89001e5798ad9155a13c451f400180021d343a581f11969000693480092166022404380f701ea02ec81f800123ea01c4317803e800300ac05d80a702e604fc744838d000e003418686e91eaa0bf43178639007e124c00580010666078400a838104f60564016802f14822c4c574864702f6) (ReplayFast.packedGroup 6 0x1e044458f2d11221f7425086d3126624dc02284bb0e96419c2b085250a52164485a80e5018229a417a80f1142e193426c82e708ae07a4020897b064a0dc40198b450cde0f549c7813119fd0146016864500622b3c01a8af12156224c40a931707d6206c36990ad20ce28d4292803a806300b4322804509761c0c01a80b10f9e026c0188ad712522b4c36990ab1122222c7d1805100e610fc509800f14ca072415686ad097205cc88d82af146202d40744051805a00d40188ad72156222c7d180b8806300b4058881508c2206ca4d8645008a12ec01a80230aa6128498b8f2907d6031c36990ab290e018490388911116149425c84b70fba3e8c85a8fd100620144868819080a3026407284a100e6003c0d48ff508ea195402888c71012318c7f28779016e02940f540c7805a02c440a86451e52154c04d949b008a12ec3818035129e2c0c2c986d9018e2aac039843f143e29c400787d1016a3c544e38a3d112205cc0ba911905e60aba063c0350162026c58186d90b2600b440a86451e5202cc2a9876f147a05dc08f89c7143e0ebc87140b1805a00d441f889321562b5c7c683168137011437281850c96167ca4d802d0c8a1d0c25d8703006a205440d80b115ae154c25093171e520fac2de89d3050e078c2ca865508e6026c23b879301ba20043ca80b704d6369c68a843f155502c602286e5030a00b432284bb2156222c7d180c70942521c03085290a4a02c2063c02d2156222c7d18045005a526405cd0d1153d02c6372864b0b3e19142c58587263e117c7f38fd107d612dc85a903313a60fcc633880104d64e62022c661007a15f477b4035806a0112023cb0315da03245534023805a139c0228047161e2bc48168841112a008c8448b028047011c273804515e240b44208895161e19143258755011e0ebc09c8269001a1c1421f8459035e05c40fc80c70045011e023802c814719143e640478162028c02385270de21c3427386610e962bcc57680af0da61914855864b1c9222442ed88531cc64ca445b83f906de1c1401e855d0632083424f81d10d2636941088357050a033c2f58135034902c605180470a4e1bc427386610dd200b401e8af315da3bdc07082690f3242ac2a78aa3142e1ec43e6889304a60c642ed87cf093e16e2051c6d5008e149c37884e70cc22bcc31f802d21561f3444885db0bba209c4298aef116e1f4c1b783fd007a3bdc2a784f709f612cc05140af95e6055439880cf1545028e09d804715e618fc293870d09ce09141bb8c11146a1c6c05c4047808e1544071405f8bde16f4834930e808f139c05784e70a4e028c5108661007a3bdc2be93bf0e0a1544378870d0e9620f4421882710a63f2c7d7813b01622ab4117805f14e60f1c1bb82b9008e28fa058c0e1182229cc1b780b080bf2884330803d1dee15f49df87050e960e341178a7306ee0ae4023805e8147198401e8ef70afa1c343a580a3019e036c07a80b8825b3e9c2bc804480970304025411782122a8a007c3af001d030e3a183f0817700a4955819281631b5c38a406b87ae0f0c120820316a50166311862b0d1d011601e8926805700ac06f403d878a0f441ea80451f4e01642a7857d005a00f47d3854f00b21dcc5568aa3154201ac7f9801722a900f6016810902ee00544218fcb007a29cc14c8a3e807b113c060803c808b0f541e883c50176011405880c3017203d4084caf307de29a207ac0c915ce29cc1118a3e8193030408b40b9a0062ab45518a5b154202e42ab812d096a1bc409380c905762214357830f0e29030e1e883d5008a02c405d83c50146017c5568aa3141a2a8436985572182049c44a405f8272011406180f515ce28fc02f86a100d200b202fc95312ae0c3437885571dea211c43d858d0b1e1c547dc843100bd03d62ab811f142a038e812802c81871c143a5862909660bec5798a1715ba1b4c2ae86f10712209443e84f709f21c547dc83fd02760dbc2ed833d0fde0da205dc0c3008b2c3c5788aab15f6047c2ab8a1f01760112061c0b10a4e2a8456e8ae7023e045c50a80bb81460302058caa515d62bf451b8adf028e088c53580a319463bf201bc6e106ea0c4c00e400180e61d340618109124e1b8429f853d049215fc2ba804902f605f40a980bb00160004658822d11f21a9c80482150161002e17480e28003454c0be817b124e198c26780f528b60ff40c7800b1d12000401b91230d6a103c103820b04621adc2e38a2282ab35c4579413d95ce35bc579410981861d3408487730e321c941fd857f027a05b40a9d1e11f564b642b9413d80e61d3409e83a3003a0b4a09ec57f0ab2454c3a6801d09aa054a084c1091f4e04f20a9c1a5073a0b4a061c57d01863e9c1e781518dc2007407d414f9f4e14f429f86e1003a0d9407d82e90d2d030e2be8fa70e9a1b8412480490186060c01440c38e9a1b84124857d1f4e012406193110365030e39287190ee600741bd40bd9dba349c22d8eec80e7096c1df80bd019e1934181904900e60a8c17c80c28233155c08c944d08263be4516414b805a05dc568856d1ca229aa078c0f123d1051e2b4855715bd0516557861b15fd04fe44e8f7f015f02bc016409f9572027a09ec6e1003a0dd209bcaaf193e2c1c669888b1f463cb430d41238ee6043400d4121a1122c1c2fc81210bd2327c8578a748243))) (q (q (ReplayFast.packedGroup 6 0x2de0038af4816b001c14f40b3800e07c2058c007050102b600381a68153001c2d340a7800e327a00ec007003902960038774813f001c586409b800e257a047c00712b501fe00383d680df001c5884069800e15fa032c0070b0101860038aae80bf001c5744055800e2c4a029c00714e901460038a22808f001c5b04029800e2c1a013cdc105f62d4c60083688017001c005818300a221340a080070016066c0ca818303320144024884d18fe25dc529400b800e00c4023857100a2004c0ed801d0dc214fc26884d50a7a00dc2a1800b029e03ec360834306aa1fcc1748fbf060e009c03580d88017001c018857103b600a4024800b014e1a5c38e811a80a3011c00981db00a2065460786970dc204141464051808e004c0ed80310ae21b8429b8248808f004c02385370026011c0ed8051000e1bf439c873500a60522028c6e10025011e0038051008e004c0ed86e1003a11bc0ee80290d7a0122028c01303b61b8414640478026076c02386e10491011e8f0801308864c8405d80d720a2011c660800702a200dc871903722a9012e003857a8027001c3ba8581109a0144030801300be07b481886bd286226fc0254013800e01848b48051109a1dd42c0803100261af402a4061800e1dd4426858100a224840098e3d195e0d2c75a8189031e367407e831b06b63a0c1148a9a80a3001c426858100a2060c02f4051800e21343ba858119e211bc0288061225e31fc068824a80c3001c3ba80610336060c0ca81410696303c5294061800e1dd4032818102be0502028c00708de21342c087750c9601440cc80070eea00b467880bd003a060c26e816702810146016916918fe4f6405e8b6f0d2d004e0038775109a16047008cf10062034c71e81a91ace45a463f82c301a200b4028901f1aee1a4400986a701ee19941628d250c7a0b3485d8b0b161a2b5478f8aee80bf001c3ba804901be027c7004057800e04340184055805a01462b884d10179012e18190c4808f066c0c78558808b001c5204041800e02840bb8264807b19940564031800e00c45758aff0ade2bf401e8afb023a445a01ec00715fe00f41e58aa4807b001c1e28aeb15fe2bf401e8073224607ec2b78a6b09fe05cc728802c807b001c57e8aeb15fe28dc2b7811d21d900d632686631e3a352c178812e80631c3457d8031006e00d45758aa5079605dc56f8233114a29ac41d82ab194500d60038afe8063001c57d8bc1006a00c457f4035800e04e452c811080630a746b6829d15d63cac552400f804217e47159438800f001c007803515f5003e0038afd0da6003c025941b0059003e018800f000e1d2c1078a6a8063001c56f400f800e2b7c01e800f0dae0ecc186800715d605dc0188395078a4b7c0a5400f8e1a001c0238041061a1c340078045097600f436b80070cc21d2c50c9039146e01541e9825f111e2b4403f828b29322be42e28af68097001c5754045800e01145754047819e2a92022c007008a01040bf8ad0808b00f40038aa5000e01cc50c856d139901060038aa4807b001c57e403ba2163d9c7f340318c8a00b2011c6e500bd0056a1b90aa800f008c003812d006200b400a82a1007601cc9519043001e2b740a3806d138e05cc15e403b800e00540168031025a008c13a803b25be2b7457290d11ece42aa01dc3d5002b001c09680230076033c01e801515ba2a8c96f83c5021100f63a5825d00ae0dda00ac007025a00ec0678015006200b43228023007a1afc25d93d3078a28cc55090ef14cd00f6018802d0c8a001c096803b019e023c4458fa31122214c449885b00da113c3a5825d002a19843828ef7007a3f043738aab021e2aa432b8b7d0b86093c2ee8631008e114c0cb403b802a00c40168645000e04b401d84bb25be1b9c1e2804106ee023c08b8a011126155c02582968083001c00a93ba8077001c00a803100462b7450a811f27762a8200ac031005a1914003812d0046153c2bc892f15ba2b9451986d3215650a44498891111621243e78fa31dea00540e48aa102ea12cc35680730e0a10fc50a8a67001e0944147945515c60abc12b8ae0806300b40188a3f000e008c573812d15e600ec324864114422c1406786e5155a0614179806880772bcc227800700462b9c2bc84bb0dce2c2c0188a3f025a00ec41f93bb1f822ab201dc28f16fa288412a80cf155900c6003802309ae2b9a003c02d00622bcc56c8553000e01cc510864900760fac98b88131f46205c7e890ad02e628fc1819118807700b4018800700e628843248af30e8e02a456c8041007628fc12890ad10323dfc77f86a9062d00ee02287030976001c21f803507a6097c01d850711910106003803115b2195432e803396160b5451f4007805a00c456c84a115e6154c0548045097619843a58aad000e01bc7e8883f1082205440d8051262e0fac0198655161621e41ea807f271d00ce40d8477018a010412980331441010657987470c3a4e5c582804116150146303864908ee2884062803385ce19ba003c031155a2b6401684a1000e28fc57986490c822884582826914e60bd406a4007800e00c601a802d0e8619140188af1159e42ac2268893102a4c5c1f58051154600cc51a865d04aa030c9cb8aed15de010637285bc806700c40288aa3005a2b3c322803515e242ac44988151e5202cc98b83eb112a) (ReplayFast.packedGroup 6 0x4c2b1802d0c8a36141e286d3204e222c77d8fbd079a1bb40b7882720f23c2433180030a4a028c2c785db035606c405d801f1fa200fa001c031000a1c340018563005a19146c283c50da6409c4458efb1f7a0f2c3768f09000e15c400880bf001205cc0da8fd1003a01a461f8441015d004600986630916123401780110e9a188c35d80b31552010c34a4011878a0ebc0098631009a024400c80b2800700c42b1802d000a1b4c0189027112a1e044458efb1f4619140e886ed002a36143ad858f085e128c32d852700963f4401881831842380444a878103a2163c00880390a561bb44458efb0eb6196c1e28fbd1122214c00383af0e1a004c02780f31c06000c01f80b2809f060c00286ed0da60cb46169105181e025a025c0110306001c17080970096303c616404b800e00441708097157203fc003838f002202641e28195030600141d7870d002600c48ac8e03037a337c550811902f236da008c3c50332060c68181c119c62ae467b40078062158c3768005000e181c733875a800f1c3405c819b000e001401886d30ea2222c77d9117078a22444298ee90ca64f8c38680b9002601642ed8fb9002228ec51985ef147200b451a84eb013a04a41f581730606259402781c28033006455440118dda1b4c3a8889110a6176c0ce888b1df6445c44988151dd2194c9f18741005a176c388852500961fcc0c781a103461ddc39381ab00220c443cd8e068097176c388852b0a521b4c24f868b002a118c04b81d5220a012c4844059800e001401886d30ea2222c77d9117078a22444138ee90ca64f8c38680b90dda004c02c813b003e016c2928e3f1ed606d40d5818f20c6120c3bb405b800a1b4c018875111163bec3868013005a445c1e28ee90ca6198c10683190356127c4e380bb007f06ec577401f8cc628ec87c80e714660ff4a2840078e1a02e40cd8031000a1b4c3a8889110a60dbc473852b0a52149400385db0dda222c77d911711262054774865327c61c3405c8013007e00b41e286d30e1a007c04b8697093e005423180eb220a242446b804b810a252200fc2470096040c256801f00b3063c63e404b80b215c40c78c7d0522411a01fc7410061001e369819d1b0621f430391fe800b2bcc0258031000a2c3c0038a730dae0154376854f00b60174016803f1559012e002808080170124025400580620124034800b014200142928007003a1b840ed8055002e07741ba8d0901550016003805500622bcc5398005003a1b840248ae704660dd45564005800a020657980a100aa2c3c67686ed00ce00b401fc073089e28848888649007d00160038af3014201540188069000a14142838537005a23d40408aad29322c12040c59300aa2c3c3768af311ea113c3208aad00e6232451083cf007f3b9c51f400580d22bcc00580a1000e001478e8a21095e0224539866308ca020477580ed1c7600fc37e833f062a082472f403f92a6255c02a8b0f0dda1b5c88880cb147e227c1e68853007e0d02002c06915e6028402a800519d23394033802d00e6113c51086490a062c3c3768ee7222228fa002c0051b9638ec9e193cb00ce06c482983cf1da10016003800514e50206331808b095e03fc07980f91dd602346478a4f0059001679c81d91d6605946cd831b000901267f480490101001e003809100cf01540188af300cb016c556400780aa0194050802d018a04cc0b5816d0e02001c39e8f6b16e21b3c55d400780aa0194062813302d61c0468480a103a200c403482a70182228c3c08007093e1642003c06900ca0314153800b08f20154099816b0e0234240af816d0cc64c1413e8059017618c43258b0f05fe019c3858006818b477c7d5869680cb2bcc02a8031260a03141e28615108201940b483db005a04cc38090d11559031657980c500aa34241e69123147d03160c190b9018a37c2032c00b00ca07647d5810101e63c3c72780690c46144c286862880cb066c4b1400b80ca002a019c0550ace1d6c5a4865b006503160bb8aac818301547de875f21da445c7ce8b7b0dea2d2a020c01d09c900f6018803d016e01542fc872d0bb600a427583eb015a014c481805100e6031a01ec03d05f61cbc30185f90e5a1a24339867d027202b486a833d078209bc6bd80ac807b1c5c2f985f90e5a176c06c80310aaa035c03980c1160a29cc5858113155a1b7445088a305ea216c3dc84ab0f12220457383fd0416147c09d8041147e00f49fe80c5078a05dc0e740418de60102060c0730062155409180db1f7a22743bf81ff2112030455340db960229bc5548b911475035e018855501ae2e3411f874f11163bec7de8b0114de240c50e40d980362bcc5768a69146a18fc0f98aa300e6240c50b40d7960a288453988fd0225035629b804b0a7e00d2025c04b0015034e3258663095a17ec05d40d184323c849d391f723e501d603a80b513261ec2041c6450062264c6c28aa30f622bc4155873080fb2b744c9805e80eb04f402a40498e5e076c1c282f10c0217e42f9873307021bfc370801d03ba18ec1ba8539060a0c1c02480650b763c642578f1d00fa147c8aa80750866370a024c1db0dc2183c00580490cc6020c08d406b84ce02da003c00700d5012600380488193001c0a240c7800e04da061c007024102f6003810c8177001c07740a1800e028205cc00701f9)) (q (ReplayFast.packedGroup 5 0x285c37a865b0eb622743bf8f15275e29a2004c031005a001c0028003014a02a456e801b0012020c0064009803601aa003c02d000a00c42aa90011eea1d6c32d89931f7a001c00481151475002600180a5006200144c9800700021d341e2855520021b8401e86fb13f6002439d800b09660a6a005c03b20f60ebc1d48e8900f610fc11f40098df61b8404989fb0c96150c010802307ee077c0e340078166000c05280570035001602a8003014a00c405b80b1000a00243a6807300a2001c029802d2046017c37085370dfa1f541848063001e00a2003c0070059002601880b700aa000c05280bd00c2030c02281f51115001e00180a5016e00c4058800500aa409c22790231116017c7d1802521a20182002c0550d3e1b6c0298139005a295401d40038062000c00580030062012400180050062001c0168009016601f4006801700e9003688582f7111602dc55182611469002601b8002800f000c0048037000d002633180030dc2076c326803501aa115c1738d4b026a010496883e0800f03b400181db00ed000e00180050062004c578806f0aaa00b47ba899320023ef41e2875b1612196c51e8f9f15ca40ec08386d900da0ebc581936f23c60032001c0030e1a001c0678051000a1b4c01880b721822254004805f0152049a004c0030e1a001c0678051000a1b4c01890c111163e8c44987cf112202dc323809b0e16155c016810b1fa23f9c029817302ea1ab41db911b29320114014825100e1001e0018005000e1b4c016902711163cb47d180a7019202da003c70d0026001c0cd818f034600440048089010e00541b7801905d21cfc03f80be803312bc04380890dd2198c0668f0f1e6201fc3118709134600ac63e850f0bd900563868013001212bc0448011000e068c0d0819b07820bec331833d03d200540668f3100fe04949d94015800a001c1e080030da60b5c030827700a1002600880050062001c1d791211122214c44987cf03420f0417d830d00061c3400986d302560cf40f4801500f20064047809b00c2014404f800904a609dc32386ef0c96516416b8899005a176c05187130a52194200cc2fb067a0f04369870901a2009c60081432572176c7dc87eb008d005600381a105f60cf400283af224222444298003043207f40044011800a001c1d791211122214c0d082fb00061c3400980d308160026014823d013d001e001870d0026198c05c8963016a193478e846700f212b405d814d088e02b2001c005000e1bb438686d30062158c0168645204e3c2483c8d851126222c40a8efb0eb6184c001849f002a163422e81ab0a4a0fac7e880ad015d000e01880050e1a) (q (ReplayFast.packedGroup 2 0x160028007154500160338007006200142b183cb056229a2003c003014a00c4002800700ae02cc04a4007806201940024001805a000400380051a1200c400488f500022bca004cab71ade2aca003c001000a00c45738af30dea04fc01940018006029401e80050062001c0048073000202a456e801b146a) (ReplayFast.packedGroup 0 0x180a500020a740028001000602941c0803d1c19)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29808 : (runProg 6 (evenMask 217) (s29808,get4 s29808 0) p29808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h106 h110 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,(R (R Z5075 u32 32) u96 96),Z911,Z911⟩,⟨Z1782,Z6236,Z1782,Z1782⟩,⟨(R u120 Z2709 120),(R Z7396 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u68 Z165 68),Z3861,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,Z5368,Z1105,Z1105⟩,⟨Z2011,Z6474,Z2011,Z2011⟩,⟨(R u120 Z2898 120),Z7624,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4308 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R (R Z5638 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6776,Z2219,Z2219⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z680 78),(R (R Z4508 u102 102) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1424 91),Z5954,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z7118,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R (R (R Z5125 u32 32) u96 96) u126 126),Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z6292 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z7455,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3884,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R (R Z5512 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2032,Z6546,Z2032,Z2032⟩,⟨(R u57 Z2918 57),(R Z7686 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1305,Z1305⟩,⟨Z2240,(R Z6873 u64 64),Z2240,Z2240⟩,Z3088⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4596 u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1476,Z6022,Z1476,Z1476⟩,⟨Z2576,Z7179,Z2576,Z2576⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z6350,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z7492,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4162 u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1167,(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z6618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z7762 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4447 u32 32) u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1340,(R Z5732 u112 112),Z1340,Z1340⟩,⟨(R Z2293 u112 112),Z6937,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3105⟩,⟨⟨(R u15 Z719 15),(R (R Z4644 u109 109) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u78 Z1543 78),Z6106,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2623,Z7269,Z2623,Z2623⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3799,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R Z5338 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),Z6410,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7566 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4262 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5619 u32 32) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6680,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7822 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4468 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1387 91),Z5806,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u15 Z2410 15),(R Z7026 u64 64),(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6170,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z7340,Z2670,Z2670⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R Z5081 u112 112),Z916,Z916⟩,⟨Z1790,Z6250,Z1790,Z1790⟩,⟨(R u53 Z2722 53),Z7420,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,Z5384,Z1115,Z1115⟩,⟨Z2016,(R Z6492 u64 64),Z2016,Z2016⟩,⟨(R u120 Z2903 120),Z7649,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4371 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5644 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z6792 u64 64),Z2224,Z2224⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4524 u109 109),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1436,Z5970,Z1436,Z1436⟩,⟨Z2463,(R Z7136 u64 64),Z2463,Z2463⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R (R Z5195 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z6306,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z7461,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4127,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1141,(R (R Z5516 u32 32) u96 96),Z1141,Z1141⟩,⟨(R Z2055 u56 56),Z6564,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2926 57),(R Z7704 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4427 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1315,(R (R Z5687 u102 102) u112 112),Z1315,Z1315⟩,⟨Z2259,(R Z6900 u64 64),Z2259,Z2259⟩,Z3092⟩,⟨⟨(R u15 Z707 15),Z4604,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1497,Z6038,Z1497,Z1497⟩,⟨Z2598,Z7193,Z2598,Z2598⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u68 Z1015 68),(R Z5266 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,Z6364,Z1865,Z1865⟩,⟨(R u53 Z2763 53),Z7509,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,Z4170,Z304,Z304⟩,⟨Z1175,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1175,Z1175⟩,⟨(R u106 Z2166 106),Z6630,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2942 121),Z7779,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4451 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1372 91),(R Z5745 u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2319 u46 46),Z6952,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z723 15),(R Z4650 u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1568,Z6122,Z1568,Z1568⟩,⟨Z2645,(R Z7282 u64 64),Z2645,Z2645⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1070,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1070,Z1070⟩,⟨Z1982,Z6422,Z1982,Z1982⟩,⟨(R u117 Z2844 117),(R Z7577 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4268 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1215 120),(R (R Z5624 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2191,(R Z6688 u64 64),Z2191,Z2191⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7834,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4484 u102 102) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1391 91),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u15 Z2414 15),(R Z7036 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3247⟩,⟨⟨Z864,(R Z4688 u126 126),Z864,Z864⟩,⟨Z1706,Z6186,Z1706,Z1706⟩,⟨Z2690,Z7353,Z2690,Z2690⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u27 27),(R (R (R Z5115 u32 32) u96 96) u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,Z6262,Z1805,Z1805⟩,⟨(R u53 Z2727 53),(R Z7433 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R Z5394 u109 109),Z1119,Z1119⟩,⟨Z2023,Z6510,Z2023,Z2023⟩,⟨(R u120 Z2907 120),(R Z7666 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4378,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1290,(R (R Z5651 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2230,Z6826,Z2230,Z2230⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z689 78),Z4536,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1452,Z5986,Z1452,Z1452⟩,⟨(R (R Z2478 u46 46) u64 64),Z7155,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R (R Z5236 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z6322,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z7472,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,(R (R Z4139 u32 32) u96 96),Z225,Z225⟩,⟨Z1157,(R (R Z5530 u102 102) u126 126),Z1157,Z1157⟩,⟨(R (R Z2078 u102 102) u112 112),Z6578,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2930 121),Z7724,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4436 u32 32) u96 96),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1325,(R Z5718 u112 112),Z1325,Z1325⟩,⟨Z2267,Z6908,Z2267,Z2267⟩,Z3097⟩,⟨⟨(R u15 Z711 15),Z4620,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1505,Z6070,Z1505,Z1505⟩,⟨Z2604,Z7224,Z2604,Z2604⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5289 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z6378,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z7528,Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),Z4186,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1179,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1179,Z1179⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6646,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z2946,(R Z7790 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4460 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1376 91),(R Z5790 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2402,(R Z6981 u64 64),Z2402,Z2402⟩,(R Z3180 u64 64)⟩,⟨⟨Z758,(R Z4655 u112 112),Z758,Z758⟩,⟨(R u91 Z1592 91),Z6138,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2659,Z7297,Z2659,Z2659⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R (R Z5349 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1995,Z6442,Z1995,Z1995⟩,⟨(R u117 Z2848 117),Z7594,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4287 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2204,(R Z6708 u64 64),Z2204,Z2204⟩,⟨(R u57 Z3002 57),(R Z7847 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,(R Z4490 u102 102),Z595,Z595⟩,⟨Z1409,(R (R Z5835 u109 109) u126 126),Z1409,Z1409⟩,⟨Z2418,(R Z7067 u64 64),Z2418,Z2418⟩,Z3263⟩,⟨⟨Z885,(R Z4702 u126 126),Z885,Z885⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨Z2694,(R Z7369 u64 64),Z2694,Z2694⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z952 91),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1815,Z6282,Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z7443 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,Z5405,Z1125,Z1125⟩,⟨Z2027,(R Z6530 u64 64),Z2027,Z2027⟩,⟨(R u120 Z2911 120),Z7675,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4393 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R Z5674 u102 102),Z1299,Z1299⟩,⟨Z2236,Z6853,Z2236,Z2236⟩,Z3084⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4552,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1472,Z6002,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7164,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5241 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z6340,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z7480,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4146,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1162,(R (R Z5570 u112 112) u126 126),Z1162,Z1162⟩,⟨(R u57 Z2102 57),(R Z6600 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2934 121),(R Z7740 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1336,Z5724,Z1336,Z1336⟩,⟨Z2276,Z6923,Z2276,Z2276⟩,Z3101⟩,⟨⟨(R u15 Z715 15),(R Z4630 u109 109),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6098 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2608,Z7254,Z2608,Z2608⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5310 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,(R Z6398 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2820 53),(R Z7551 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4204 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1185,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1185,Z1185⟩,⟨(R u106 Z2177 106),Z6666,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),Z7800,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1381 91),(R Z5795 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,Z7006,Z2406,Z2406⟩,Z3211⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4668 u112 112) u126 126),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1659,Z6158,Z1659,Z1659⟩,⟨Z2665,Z7317,Z2665,Z2665⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R (R Z5355 u102 102) u109 109),Z1100,Z1100⟩,⟨Z2005,Z6454,Z2005,Z2005⟩,⟨(R u120 Z2894 120),Z7615,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4292,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,(R Z6747 u64 64),Z2212,Z2212⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z624 u14 14),(R Z4496 u102 102),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5852 u112 112) u126 126),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2444,Z7092,Z2444,Z2444⟩,Z3319⟩,⟨⟨Z899,Z4728,Z899,Z899⟩,⟨(R u106 Z1752 106),Z6226,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2703 120),(R Z7387 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,(R Z5076 u102 102),Z913,Z913⟩,⟨Z1787,Z6238,Z1787,Z1787⟩,⟨(R u120 Z2710 120),Z7403,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z166 68),Z3862,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1107,Z5370,Z1107,Z1107⟩,⟨Z2012,Z6482,Z2012,Z2012⟩,⟨(R u120 Z2900 120),(R Z7631 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4310,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5640 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2220,(R Z6778 u64 64),Z2220,Z2220⟩,(R u121 Z3037 121)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4510 u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1429 91),Z5958,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7122,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5126 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1825 4),Z6294,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z7456,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3885,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1134,Z1134⟩,⟨Z2045,Z6550,Z2045,Z2045⟩,⟨(R u57 Z2920 57),(R Z7687 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z436,(R (R (R Z4423 u32 32) u96 96) u102 102),Z436,Z436⟩,⟨Z1310,(R (R Z5681 u102 102) u109 109),Z1310,Z1310⟩,⟨Z2241,Z6875,Z2241,Z2241⟩,Z3089⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4598,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1485,(R Z6026 u64 64),Z1485,Z1485⟩,⟨Z2581,Z7185,Z2581,Z2581⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5251 u102 102) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z6354,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),Z7498,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4163 u112 112),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1169,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6622,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R Z7767 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4448 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1368 91),(R Z5737 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2306,Z6943,Z2306,Z2306⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z720 15),(R Z4647 u109 109),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6110,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2634,Z7275,Z2634,Z2634⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3800,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1950 u46 46),Z6412,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7567,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4263 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5620 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2182 106),Z6682,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2976 121),Z7824,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4470 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1388 91),(R Z5814 u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u15 Z2411 15),Z7028,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3237⟩,⟨⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z6174,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,(R Z7342 u64 64),Z2675,Z2675⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,Z5087,Z917,Z917⟩,⟨Z1797,Z6254,Z1797,Z1797⟩,⟨(R u53 Z2724 53),Z7428,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,Z5387,Z1116,Z1116⟩,⟨Z2018,Z6494,Z2018,Z2018⟩,⟨(R u120 Z2904 120),(R Z7651 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4372 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6803,Z2225,Z2225⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z686 78),(R Z4526 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1446 u96 96),Z5974,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2472,Z7142,Z2472,Z2472⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z5202,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6310,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z7466,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4128,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z5518 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2056 u56 56),(R Z6566 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2927 57),Z7715,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4428 u32 32) u96 96),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1316,(R (R Z5688 u102 102) u112 112),Z1316,Z1316⟩,⟨Z2261,Z6901,Z2261,Z2261⟩,Z3093⟩,⟨⟨(R u15 Z708 15),Z4610,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1498,Z6042,Z1498,Z1498⟩,⟨Z2599,Z7199,Z2599,Z2599⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5283 u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7510,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z311,Z4172,Z311,Z311⟩,⟨Z1176,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1176,Z1176⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6634,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z2943 121),Z7782,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4452 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1373 91),(R Z5750 u126 126),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2320 u46 46),Z6957,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z724 15),(R Z4652 u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1569 15),Z6126,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2646,(R Z7286 u64 64),Z2646,Z2646⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3808,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1076,Z1076⟩,⟨Z1984,Z6426,Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z7585,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4272,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1218 120),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2194,Z6702,Z2194,Z2194⟩,⟨Z2999,(R Z7836 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4486 u102 102) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1392 91),(R (R Z5822 u109 109) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,Z7050,Z2415,Z2415⟩,Z3258⟩,⟨⟨Z869,Z4692,Z869,Z869⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨(R Z2691 u56 56),Z7359,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R (R Z5116 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1808,Z6266,Z1808,Z1808⟩,⟨(R u53 Z2728 53),Z7438,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1120,(R (R Z5395 u109 109) u126 126),Z1120,Z1120⟩,⟨Z2024,Z6514,Z2024,Z2024⟩,⟨(R u120 Z2908 120),Z7670,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4387,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1293,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1293,Z1293⟩,⟨Z2232,(R Z6828 u64 64),Z2232,Z2232⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z690 78),Z4542,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1469,Z5990,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R (R Z5238 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z6326,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z7473 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,(R (R Z4140 u32 32) u96 96),Z228,Z228⟩,⟨Z1158,(R Z5557 u126 126),Z1158,Z1158⟩,⟨Z2083,Z6590,Z2083,Z2083⟩,⟨(R u121 Z2931 121),(R Z7726 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,Z5719,Z1328,Z1328⟩,⟨(R Z2268 u42 42),Z6914,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3098⟩,⟨⟨(R u15 Z712 15),(R (R Z4624 u109 109) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1507,Z6074,Z1507,Z1507⟩,⟨Z2605,Z7235,Z2605,Z2605⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5290 u109 109) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z6382,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R Z7530 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4198,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1180,(R (R Z5602 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z6652 u64 64),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u57 Z2947 57),Z7794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1377 91),(R Z5791 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2403,(R Z6991 u64 64),Z2403,Z2403⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u15 Z765 15),(R (R Z4665 u112 112) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1594,Z6142,Z1594,Z1594⟩,⟨Z2660,Z7298,Z2660,Z2660⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1090,Z1090⟩,⟨Z1998,(R Z6446 u64 64),Z1998,Z1998⟩,⟨(R u120 Z2890 120),(R Z7596 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4288 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z1235,Z1235⟩,⟨Z2207,(R Z6710 u64 64),Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R Z7852 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R Z4491 u102 102),Z599,Z599⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5837 u109 109) u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u15 Z2419 15),Z7071,(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R u120 Z3295 120)⟩,⟨⟨Z887,(R Z4704 u126 126),Z887,Z887⟩,⟨(R Z1736 u42 42),Z6214,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2697 120),Z7374,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R Z5121 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1816,Z6284,Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z7444,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3881,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1126,Z5409,Z1126,Z1126⟩,⟨Z2028,(R Z6532 u64 64),Z2028,Z2028⟩,⟨(R u57 Z2914 57),(R Z7677 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R Z5675 u102 102),Z1300,Z1300⟩,⟨Z2237,(R Z6855 u64 64),Z2237,Z2237⟩,Z3085⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4590 u109 109),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1473,Z6006,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7166 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z6342,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z7482 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,Z4154,Z251,Z251⟩,⟨Z1163,(R Z5584 u126 126),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6602,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),(R Z7747 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z493,(R (R (R Z4442 u32 32) u96 96) u112 112),Z493,Z493⟩,⟨Z1337,(R (R Z5725 u109 109) u112 112),Z1337,Z1337⟩,⟨Z2278,Z6929,Z2278,Z2278⟩,Z3102⟩,⟨⟨(R u15 Z716 15),(R Z4638 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1531,(R Z6099 u64 64),Z1531,Z1531⟩,⟨Z2610,(R Z7256 u64 64),Z2610,Z2610⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3789,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1058 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z6400 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z7554,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨(R Z1203 u32 32),(R (R Z5607 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2178 106),(R Z6670 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2953 57),(R Z7811 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4465 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1384 91),(R Z5796 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2407,(R Z7008 u64 64),Z2407,Z2407⟩,(R Z3232 u64 64)⟩,⟨⟨Z811,(R Z4670 u112 112),Z811,Z811⟩,⟨(R u1 Z1663 1),Z6162,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z7329,Z2666,Z2666⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R Z5357 u102 102),Z1101,Z1101⟩,⟨Z2007,Z6462,Z2007,Z2007⟩,⟨(R u120 Z2895 120),(R Z7617 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4294,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2214,Z6761,Z2214,Z2214⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z631 78),(R Z4502 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1420 u32 32),(R Z5866 u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7094 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3321⟩,⟨⟨Z901,(R Z4730 u126 126),Z901,Z901⟩,⟨(R Z1761 u102 102),(R Z6230 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2704 120),Z7389,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,Z5077,Z914,Z914⟩,⟨Z1788,Z6242,Z1788,Z1788⟩,⟨Z2716,Z7408,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z167 68),Z3863,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1113,(R Z5371 u126 126),Z1113,Z1113⟩,⟨Z2013,Z6486,Z2013,Z2013⟩,⟨(R u120 Z2901 120),Z7641,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z384,Z4311,Z384,Z384⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2221,Z6785,Z2221,Z2221⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z683 78),(R Z4512 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1430 91),Z5962,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2459,Z7123,Z2459,Z2459⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z5130 u102 102) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6298,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z7458,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3886,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨Z2052,Z6558,Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R Z7696 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,(R (R (R Z4424 u32 32) u96 96) u102 102),Z440,Z440⟩,⟨Z1313,(R (R Z5684 u102 102) u109 109),Z1313,Z1313⟩,⟨Z2242,(R Z6877 u64 64),Z2242,Z2242⟩,Z3090⟩,⟨⟨(R u78 Z699 78),Z4600,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1495,(R Z6028 u64 64),Z1495,Z1495⟩,⟨Z2582,(R Z7187 u64 64),Z2582,Z2582⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z5259,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z6358,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R Z7500 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z4166,Z281,Z281⟩,⟨Z1172,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1172,Z1172⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6626 u64 64),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 Z2940 121),(R Z7768 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4449 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1369 91),Z5738,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2316 u46 46),(R Z6945 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z721 15),(R Z4648 u109 109),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨Z2635,(R Z7277 u64 64),Z2635,Z2635⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3801,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R (R Z5341 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6414,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7575,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4264 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5622 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2186 106),(R Z6685 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7831 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4478 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1389 91),(R Z5816 u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2412,(R Z7030 u64 64),Z2412,Z2412⟩,Z3243⟩,⟨⟨(R u65 Z849 65),Z4682,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,Z7350,Z2681,Z2681⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),(R (R Z5102 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z6258,Z1802,Z1802⟩,⟨(R u53 Z2725 53),Z7429,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1117,(R (R Z5390 u109 109) u112 112),Z1117,Z1117⟩,⟨Z2021,Z6502,Z2021,Z2021⟩,⟨(R u120 Z2905 120),Z7657,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4374 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1288,(R (R Z5646 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2226,(R Z6805 u64 64),Z2226,Z2226⟩,Z3052⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4528 u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7144 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R Z5222 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6316,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z7467 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4135,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1155,Z1155⟩,⟨(R u120 Z2062 120),(R Z6568 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2928 57),Z7718,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4434 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1317,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1317,Z1317⟩,⟨(R Z2264 u42 42),Z6902,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3095⟩,⟨⟨(R u15 Z709 15),Z4612,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1499,Z6050,Z1499,Z1499⟩,⟨Z2601,(R Z7201 u64 64),Z2601,Z2601⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R Z5286 u109 109),Z1018,Z1018⟩,⟨(R u53 Z1874 53),Z6370,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7511 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z317,Z4178,Z317,Z317⟩,⟨Z1177,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1177,Z1177⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6642,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u121 Z2944 121),Z7784,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4458 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1374 91),(R Z5752 u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2321,(R Z6958 u64 64),Z2321,Z2321⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z725 15),(R Z4653 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1573 15),Z6130,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2649,Z7290,Z2649,Z2649⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1081,(R (R Z5346 u32 32) u96 96),Z1081,Z1081⟩,⟨Z1986,Z6430,Z1986,Z1986⟩,⟨(R u117 Z2846 117),Z7586,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4282 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1221 120),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2196,(R Z6705 u64 64),Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R Z7841 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4487 u102 102) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1393 91),(R (R Z5826 u109 109) u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u15 Z2416 15),(R Z7052 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3259⟩,⟨⟨Z879,Z4698,Z879,Z879⟩,⟨Z1724,Z6202,Z1724,Z1724⟩,⟨(R Z2692 u56 56),(R Z7361 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z944,(R (R Z5118 u32 32) u96 96),Z944,Z944⟩,⟨Z1813,Z6270,Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z7439,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,Z3878,Z175,Z175⟩,⟨Z1123,(R Z5397 u112 112),Z1123,Z1123⟩,⟨Z2025,Z6522,Z2025,Z2025⟩,⟨(R u120 Z2909 120),(R Z7672 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4390 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,(R (R Z5656 u102 102) u112 112),Z1294,Z1294⟩,⟨Z2233,Z6845,Z2233,Z2233⟩,(R Z3075 u64 64)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4548 u126 126),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1470,Z5994,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7160,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6330,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z7476,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z244,(R Z4142 u102 102),Z244,Z244⟩,⟨Z1160,(R Z5563 u109 109),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z6592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R Z7731 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1331,Z5720,Z1331,Z1331⟩,⟨(R u106 Z2270 106),(R Z6916 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3099⟩,⟨⟨(R u15 Z713 15),(R Z4626 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1509,Z6078,Z1509,Z1509⟩,⟨Z2606,(R Z7237 u64 64),Z2606,Z2606⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5296 u112 112) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),Z6390,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z7536,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z330,(R (R Z4202 u32 32) u96 96),Z330,Z330⟩,⟨Z1181,(R (R Z5603 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6654,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u57 Z2948 57),(R Z7795 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1378 91),(R Z5793 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,Z6998,Z2404,Z2404⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u15 Z767 15),(R (R Z4666 u112 112) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u91 Z1597 91),Z6146,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,Z7304,Z2661,Z2661⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3837,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1093,(R (R Z5351 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1999,(R Z6448 u64 64),Z1999,Z1999⟩,⟨(R u120 Z2891 120),Z7602,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4290,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,(R Z6712 u64 64),Z2209,Z2209⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z612 15),(R Z4492 u102 102),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5842 u112 112),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u15 Z2420 15),Z7079,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z888,(R Z4722 u126 126),Z888,Z888⟩,⟨(R Z1738 u42 42),Z6222,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2698 120),Z7380,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R Z5122 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1817,Z6286,Z1817,Z1817⟩,⟨(R u53 Z2736 53),Z7450,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3882,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1127,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1127,Z1127⟩,⟨Z2029,Z6538,Z2029,Z2029⟩,⟨(R u57 Z2916 57),Z7679,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4414 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5677 u102 102),Z1302,Z1302⟩,⟨Z2238,Z6866,Z2238,Z2238⟩,Z3086⟩,⟨⟨(R u78 Z695 78),(R Z4592 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1474,Z6010,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7171 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R Z6346 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R Z7487 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z254 u14 14),(R Z4158 u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1164,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1164,Z1164⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6606,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2936 121),(R Z7753 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1338,(R (R Z5730 u109 109) u126 126),Z1338,Z1338⟩,⟨(R u106 Z2282 106),(R Z6931 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3103⟩,⟨⟨(R u15 Z717 15),(R Z4640 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1532 78),(R Z6100 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2611,Z7262,Z2611,Z2611⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3794,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),Z5329,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6402,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),Z7558,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4232,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6672 u64 64),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u57 Z2955 57),(R Z7816 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4466 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1385 91),(R (R Z5800 u112 112) u126 126),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u15 Z2408 15),(R Z7015 u64 64),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z4671 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z6166 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z7335,Z2668,Z2668⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R Z5360 u102 102),Z1103,Z1103⟩,⟨Z2008,Z6466,Z2008,Z2008⟩,⟨(R u120 Z2896 120),Z7620,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4302,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,(R Z6763 u64 64),Z2215,Z2215⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z633 78),(R Z4504 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1422 91),Z5895,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z7104,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3325⟩,⟨⟨Z905,(R Z4732 u126 126),Z905,Z905⟩,⟨Z1765,(R Z6232 u64 64),Z1765,Z1765⟩,⟨(R u120 Z2705 120),(R Z7391 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z915,(R Z5080 u109 109),Z915,Z915⟩,⟨Z1789,Z6246,Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z7410 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R Z5382 u109 109),Z1114,Z1114⟩,⟨Z2014,(R Z6490 u64 64),Z2014,Z2014⟩,⟨(R u120 Z2902 120),(R Z7642 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z387,(R (R Z4370 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5642 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,Z6790,Z2222,Z2222⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z684 78),Z4520,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1435,Z5966,Z1435,Z1435⟩,⟨Z2461,Z7134,Z2461,Z2461⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R Z5146 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6302,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R Z7460 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3910,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R Z5515 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2053 u56 56),Z6562,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2922 57),Z7702,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4426 u32 32) u96 96),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1314,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1314,Z1314⟩,⟨Z2248,(R Z6882 u64 64),Z2248,Z2248⟩,Z3091⟩,⟨⟨(R u15 Z706 15),Z4602,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1496,Z6034,Z1496,Z1496⟩,⟨Z2585,Z7192,Z2585,Z2585⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3758,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),Z5263,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z6362,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z7501,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4167,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1174,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1174,Z1174⟩,⟨(R u106 Z2164 106),(R Z6628 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),Z7773,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4450 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1370 91),Z5740,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2318 u46 46),Z6946,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z722 15),(R Z4649 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),Z6118,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2639,Z7280,Z2639,Z2639⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z6418,Z1981,Z1981⟩,⟨(R u117 Z2843 117),Z7576,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4266 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1212 120),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2189,(R Z6686 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R Z7832 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4482 u102 102) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1390 91),(R (R Z5817 u109 109) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2413,(R Z7035 u64 64),Z2413,Z2413⟩,Z3245⟩,⟨⟨Z859,Z4683,Z859,Z859⟩,⟨(R u65 Z1703 65),Z6182,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2689 u56 56),(R Z7352 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5104,Z940,Z940⟩,⟨Z1803,Z6260,Z1803,Z1803⟩,⟨(R u53 Z2726 53),Z7431,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,(R Z5392 u109 109),Z1118,Z1118⟩,⟨Z2022,Z6506,Z2022,Z2022⟩,⟨(R u120 Z2906 120),(R Z7659 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4376 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1289,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1289,Z1289⟩,⟨Z2228,Z6815,Z2228,Z2228⟩,Z3072⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4532,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1450,Z5982,Z1450,Z1450⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7151 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6318,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z7471,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4138 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,(R (R Z5520 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u120 Z2066 120),Z6570,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2929 57),Z7720,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4435 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1319,(R Z5717 u109 109),Z1319,Z1319⟩,⟨(R Z2266 u42 42),Z6907,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3096⟩,⟨⟨(R u15 Z710 15),(R Z4616 u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨Z2602,Z7212,Z2602,Z2602⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5287 u109 109),Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z6374,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),Z7520,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z323,(R Z4182 u126 126),Z323,Z323⟩,⟨Z1178,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1178,Z1178⟩,⟨(R u106 Z2171 106),Z6644,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2945 121),Z7788,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4459 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1375 91),(R (R Z5789 u109 109) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2401,(R Z6970 u64 64),Z2401,Z2401⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u15 Z731 15),(R Z4654 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u91 Z1590 91),Z6134,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,(R Z7291 u64 64),Z2658,Z2658⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,(R (R Z5347 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1990,Z6437,Z1990,Z1990⟩,⟨(R u117 Z2847 117),(R Z7587 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4283 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1224 120),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,(R Z6706 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R Z7842 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4488 u102 102) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,(R (R Z5830 u109 109) u126 126),Z1394,Z1394⟩,⟨(R u15 Z2417 15),Z7065,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3260⟩,⟨⟨Z882,Z4700,Z882,Z882⟩,⟨(R Z1734 u42 42),Z6206,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2693 120),Z7367,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z948 91),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1814,Z6274,Z1814,Z1814⟩,⟨(R u53 Z2731 53),Z7441,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,(R Z5398 u112 112),Z1124,Z1124⟩,⟨Z2026,Z6526,Z2026,Z2026⟩,⟨(R u120 Z2910 120),Z7673,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4391 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R (R Z5673 u102 102) u112 112),Z1296,Z1296⟩,⟨Z2235,(R Z6847 u64 64),Z2235,Z2235⟩,Z3083⟩,⟨⟨(R u78 Z692 78),Z4550,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1471,Z5998,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z6338,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),(R Z7478 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4143 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,(R (R Z5564 u109 109) u126 126),Z1161,Z1161⟩,⟨(R u57 Z2100 57),Z6594,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2933 121),Z7738,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1335,(R Z5723 u126 126),Z1335,Z1335⟩,⟨(R u106 Z2271 106),Z6917,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3100⟩,⟨⟨(R u15 Z714 15),(R Z4628 u109 109),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1518,(R Z6097 u64 64),Z1518,Z1518⟩,⟨Z2607,(R Z7247 u64 64),Z2607,Z2607⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5305 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6394,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2819 53),Z7549,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4203 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1182,(R (R Z5605 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u106 Z2176 106),Z6662,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2950 57),(R Z7796 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4463 u32 32) u96 96) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1379 91),(R (R Z5794 u109 109) u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u15 Z2405 15),(R Z7000 u64 64),(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4667 u112 112) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6150,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2663,(R Z7306 u64 64),Z2663,Z2663⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R Z5354 u102 102),Z1098,Z1098⟩,⟨Z2001,Z6450,Z2001,Z2001⟩,⟨(R u120 Z2892 120),Z7609,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4291,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z6730 u64 64),Z2210,Z2210⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z615 15),(R Z4494 u102 102),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1418 u27 27),(R (R Z5845 u112 112) u126 126),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u15 Z2421 15),(R Z7081 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3317⟩,⟨⟨Z895,(R Z4724 u126 126),Z895,Z895⟩,⟨(R u106 Z1746 106),Z6224,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2699 120),Z7385,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R Z5124 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,(R Z6290 u64 64),Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R Z7452 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3883,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R (R Z5510 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2030,Z6544,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7681 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4419,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1303,(R (R Z5678 u102 102) u126 126),Z1303,Z1303⟩,⟨Z2239,Z6871,Z2239,Z2239⟩,Z3087⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4594 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1475,Z6018,Z1475,Z1475⟩,⟨Z2560,Z7173,Z2560,Z2560⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z6348 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z7488 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4159 u109 109),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1165,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6610,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2937 121),(R Z7758 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4446 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1339,(R Z5731 u109 109),Z1339,Z1339⟩,⟨(R u106 Z2284 106),Z6936,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3104⟩,⟨⟨(R u15 Z718 15),(R (R Z4642 u109 109) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u78 Z1534 78),Z6102,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2613,(R Z7264 u64 64),Z2613,Z2613⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3797,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z5334,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),Z6406,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7560 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4236,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1205 u56 56),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6678,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u121 Z2974 121),Z7820,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4467 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1386 91),(R Z5801 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2409,(R Z7021 u64 64),Z2409,Z2409⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z840 65),(R Z4672 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z6168 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z7337,Z2669,Z2669⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1104,Z5367,Z1104,Z1104⟩,⟨Z2010,Z6470,Z2010,Z2010⟩,⟨(R u120 Z2897 120),(R Z7622 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4303,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6767,Z2216,Z2216⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4506 u102 102) u126 126),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u91 Z1423 91),(R Z5950 u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z7117 u64 64),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3331⟩,⟨⟨Z908,(R (R Z5060 u32 32) u96 96),Z908,Z908⟩,⟨Z1773,Z6234,Z1773,Z1773⟩,⟨Z2706,Z7395,Z2706,Z2706⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29808 ok29808)

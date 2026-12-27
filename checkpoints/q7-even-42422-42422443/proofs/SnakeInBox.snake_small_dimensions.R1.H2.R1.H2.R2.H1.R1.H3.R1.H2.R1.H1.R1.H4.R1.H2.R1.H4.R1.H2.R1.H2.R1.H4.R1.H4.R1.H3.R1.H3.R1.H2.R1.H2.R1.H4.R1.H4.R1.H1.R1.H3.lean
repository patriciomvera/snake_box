import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s38869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 90117) (lf 90117)) (node (lf 105014032031895) (lf 1117018060839911524) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 9372081016405773746266) (lf 105015911243935) (lf 105015911243935)) (node (lf 122610245099679) (lf 720660612841160726) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1384581) (lf 3244369) (lf 1384581) (lf 1384581)) (node (lf 12416524453) (lf 9298140884738121613342) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 124809469149206) (lf 7047094345) (lf 7047094345)) (node (lf 15638241449) (lf 140749300826160) (lf 15638241449) (lf 15638241449))) (node (node (lf 1204243) (lf 138547391594503) (lf 1204243) (lf 1204243)) (node (lf 11879702673) (lf 9150422829054728552500) (lf 11879702673) (lf 11879702673)) (node (lf 53331750395921) (lf 1022424880303865918) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389599349) (lf 999903582692556848) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707979) (lf 981886982408585274) (lf 50031738707979) (lf 50031738707979)) (node (lf 1107986675349635222) (lf 9298185936127558189114) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653068487) (lf 999881590177972238) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 999920078051573848) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1144050653854679160) (lf 1335331) (lf 1335331)) (node (lf 175925887434800) (lf 9298276032309361573990) (lf 175925887434800) (lf 175925887434800)) (node (lf 827491) (lf 1153012774138593302) (lf 827491) (lf 827491))) (node (node (lf 11476770955) (lf 3244381) (lf 11476770955) (lf 11476770955)) (node (lf 12550758563) (lf 8043591159733843034158) (lf 12550758563) (lf 12550758563)) (node (lf 1679563) (lf 124808529707088) (lf 1679563) (lf 1679563)) (node (lf 109412288176133264657432618) (lf 936853186835775550) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220629) (lf 1134993975837704199) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 9371909858729212428340) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 1022431477910601798) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 1153029269094957112) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 112159112298572) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280857) (lf 8412697194487219961932) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691792317210438467608) (lf 1153011674090078222) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304224522429))) (node (node (node (lf 565253) (lf 3457327) (lf 565253) (lf 565253)) (node (lf 15369412773) (lf 810734800788160542) (lf 15369412773) (lf 15369412773)) (node (lf 13758931139) (lf 1022431474018287628) (lf 13758931139) (lf 13758931139)) (node (lf 1099005867797004452) (lf 140752387751958) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1187981) (lf 3391851) (lf 1187981) (lf 1187981)) (node (lf 103365905514636) (lf 918829987938271278) (lf 103365905514636) (lf 103365905514636)) (node (lf 44535388872717) (lf 140752723410980) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248690353) (lf 122060555944028) (lf 17248690353) (lf 17248690353))) (node (node (lf 84023517438318590189256710) (lf 1026916381478387758) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593222676) (lf 9371981916323250487348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832836757) (lf 140754334580840) (lf 14832836757) (lf 14832836757)) (node (lf 2023639) (lf 1153030368875036732) (lf 2023639) (lf 2023639))) (node (node (lf 12684894349) (lf 981902375571374166) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 9372062994310682837068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 140752387686414) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1153061709118619838))) (node (node (node (lf 335879) (lf 3506497) (lf 335879) (lf 335879)) (node (lf 1384489) (lf 918821191845249054) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 140752723230734) (lf 14430052551) (lf 14430052551)) (node (lf 1108012517094375590) (lf 999903581216161818) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1140973581) (lf 3219847) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 1116988373153349678) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415751) (lf 1022420481854636088) (lf 14027415751) (lf 14027415751)) (node (lf 2056437) (lf 8560118003799113007142) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 5972893717) (lf 5972893717)) (node (lf 12819308711) (lf 9150548933142830039098) (lf 12819308711) (lf 12819308711)) (node (lf 48934106587159) (lf 7674692288364302270476) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283577) (lf 1153040264614051902) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 34636696870927) (lf 1135026961925505114) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091061) (lf 9298194958719975735382) (lf 16980091061) (lf 16980091061)) (node (lf 53332555817037) (lf 7231970434992514236436) (lf 53332555817037) (lf 53332555817037)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3195157) (lf 155655) (lf 155655)) (node (lf 105014031999119) (lf 1135032459483644004) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325167) (lf 1144039658134208608) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 747685509140365334) (lf 17114587351) (lf 17114587351))) (node (node (lf 1646737) (lf 3490135) (lf 1646737) (lf 1646737)) (node (lf 15637881001) (lf 1116979577060327454) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 1022424877887946778) (lf 14564270279) (lf 14564270279)) (node (lf 16712016041) (lf 972878685319921720) (lf 16712016041) (lf 16712016041))) (node (node (lf 1812127763) (lf 810734803405406238) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 8043699249423435006004) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 1044959920871243838) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566517) (lf 1153035865627951152) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671579275) (lf 1035930177802911802) (lf 10671579275) (lf 10671579275)) (node (lf 3825639465) (lf 9371981919621785370682) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 1153006176531857422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 140752388325468) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3490079) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 6862972508620426952734) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 138004279394403) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 999902481436082198) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 11879669901) (lf 9297969756748374245422) (lf 11879669901) (lf 11879669901)) (node (lf 1663171) (lf 16846143648) (lf 1663171) (lf 1663171)) (node (lf 2056363) (lf 140750240350270) (lf 2056363) (lf 2056363))) (node (node (lf 1243022085866012676) (lf 810743599364210734) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 33538661834789) (lf 9150566944242804670516) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134467) (lf 140754334302278) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 999920075904090168) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797005) (lf 1035940073407561804) (lf 10805797005) (lf 10805797005)) (node (lf 33539064487979) (lf 1026932871938179148) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885015) (lf 7010609502809062080526) (lf 16711885015) (lf 16711885015)) (lf 1139548161054572732))) (node (node (node (lf 1613957) (lf 3277113) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 9371756724247253647390) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840344261) (lf 140752723214348) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 855771900465889306) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 8043744282121173909550) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 1130506871703568422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17181573296) (lf 140753058922600) (lf 17181573296) (lf 17181573296))) (node (node (lf 10671562903) (lf 1116988373152940039) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447573) (lf 7896125300132025040954) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482309) (lf 792721504743063564) (lf 16443482309) (lf 16443482309)) (node (lf 13872496543863466164312) (lf 999920076172525628) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832279693) (lf 1035945571099918422) (lf 14832279693) (lf 14832279693)) (node (lf 1548349) (lf 8486484176279750525014) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 1153006176934510612) (lf 121510733439179) (lf 121510733439179)) (lf 17249067261))) (node (node (node (lf 335889) (lf 3195205) (lf 335889) (lf 335889)) (node (lf 7046766631) (lf 9371864810638310735902) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 1022418280415428628) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196222757367775272) (lf 1153040262198132762) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 855780697969082534) (lf 9298185929530488422446) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027382927) (lf 1044959920468590648) (lf 14027382927) (lf 14027382927)) (node (lf 2056439) (lf 1153025969352065062) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 1116991672560844852) (lf 12416393367) (lf 12416393367)) (node (lf 16577405095) (lf 8412697184591615311930) (lf 16577405095) (lf 16577405095)) (node (lf 12618104419557713788950) (lf 999903580276637708) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956185305) (lf 1153049060707205182) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1288063580368977934) (lf 1144034161180262490) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228341791) (lf 1026940568519573594) (lf 4228341791) (lf 4228341791)) (node (lf 1567320846489067596) (lf 1153024868632461332) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3227913)))) (node (node (node (node (lf 548875) (lf 3326229) (lf 548875) (lf 548875)) (node (lf 7010483411371519295630) (lf 1135033558861054054) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228358193) (lf 1135043453861691488) (lf 4228358193) (lf 4228358193)) (node (lf 1144036915530088606) (lf 855771900197453846) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 7379454317793767374980) (lf 3277145) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 9298185920734395400222) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 124805711134758) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 140749837697080) (lf 893003) (lf 893003))) (node (node (lf 10403094675) (lf 981871589245796382) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 9150503893848021368884) (lf 3959840787) (lf 3959840787)) (node (lf 14027432137) (lf 1022425980218163268) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 7010609525898806263864) (lf 2040053) (lf 2040053))) (node (node (lf 14698111123) (lf 1135009369605242938) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 8043744298613848326220) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 855771899660582926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 10773132748219717271556) (lf 783713203023888414) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8338874188302428700867) (lf 124805308317708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162274341) (lf 8117423158830949711894) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 12685025445) (lf 837765194645454894) (lf 12685025445) (lf 12685025445)) (node (lf 14698504331) (lf 1022408385884373028) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 140750643003460) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220755) (lf 918829990421299246) (lf 1220755) (lf 1220755)) (node (lf 33538930286613) (lf 1116991671688233012) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836819) (lf 1044959922616074328) (lf 14832836819) (lf 14832836819)) (node (lf 16712130791) (lf 7674701321951836094524) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684845205) (lf 1135019264605519877) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124557991190806554) (lf 1144026463994642508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 999903580410855438) (lf 16711885001) (lf 16711885001)) (lf 1720444884832141374))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 10847144907794660253702) (lf 837756398552432670) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 124805308334094) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1044923084815794202) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961448981879698046982) (lf 3506547) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122169894) (lf 9371909855430677545006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 1044959919260631078) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 8560118002699601379364) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 1144009971924451374) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 8486421110491804434490) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 990879888347725836) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13872496542763149099064) (lf 1153029269497610302) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 990879889287708812) (lf 1144031962022789206) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8389107765) (lf 1026938369496318038) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 122056529313812) (lf 122610245001371) (lf 122610245001371)) (lf 3162371))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 8486466131094915432478) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1022431474555158548) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 828752502127525924) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 855780147877691534) (lf 9372062977818008420398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966939791) (lf 1022424880169648188) (lf 14966939791) (lf 14966939791)) (node (lf 2056419) (lf 1153042462026727462) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 1135006071204577332) (lf 14563877013) (lf 14563877013)) (node (lf 12013854871) (lf 9371927876426256826426) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881991) (lf 999913475881435148) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445854497302812360920) (lf 1153042464039993412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 122606352326811) (lf 136348368306272) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341855) (lf 8486529214475047567450) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 7969876226739257507860) (lf 14832853197) (lf 14832853197)) (lf 3178765)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1135043454465704056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441185969646010416) (lf 9298194966416557129828) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 193520556802128) (lf 990879889018814486) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1812062219) (lf 3440987) (lf 1812062219) (lf 1812062219)) (node (lf 1400971) (lf 9372062969021915398174) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 124807321747518) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 990895282852692028) (lf 909355) (lf 909355))) (node (node (lf 14161207443) (lf 1035914784640122910) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 963869282746941492) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 124809469526084) (lf 5839151171) (lf 5839151171)) (node (lf 16980549813) (lf 7231979461982978293816) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 963882479369502796) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 9150548943038434689100) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348761) (lf 990879888481943566) (lf 53332287348761) (lf 53332287348761)) (lf 14020088513050675347516))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 6862999530218191224862) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 1022418279878557708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 1153035863883120662) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1207006482650996740) (lf 3424615) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 103365905563812) (lf 9297996778346138517550) (lf 103365905563812) (lf 103365905563812)) (node (lf 44535388921869) (lf 1022421580024102948) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 122059750637648) (lf 8523735087) (lf 8523735087))) (node (node (lf 1482901) (lf 981880385204600878) (lf 1482901) (lf 1482901)) (node (lf 93089501971846011145191444) (lf 9298185932829023305780) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832787605) (lf 1044959922884509788) (lf 14832787605) (lf 14832787605)) (node (lf 17114783959) (lf 1153025970828460092) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832607387) (lf 1144026463994478597) (lf 14832607387) (lf 14832607387)) (node (lf 105015911276715) (lf 9150621000632472748108) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388745191374922) (lf 1153035863346249742) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 141304358953151))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 9297996769550045495326) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 1022425976594284558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108013067185963206) (lf 1153022670011826202) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 10671480971) (lf 3408249) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155307) (lf 9150566940944269787182) (lf 105015240155307) (lf 105015240155307)) (node (lf 936861435992506508) (lf 1022424879364341808) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 1153025969217847332) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 918833289090400308) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 8043744288718243676218) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 1153018271025725452) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905775456473) (lf 999913479236878398) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990895282853150860) (lf 1026940570868416602) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16980091067) (lf 1144031961552781398) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 999889287162134548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443))) (node (node (node (lf 1384583) (lf 3375437) (lf 1384583) (lf 1384583)) (node (lf 11879653543) (lf 981871586628550686) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 124805308399638) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 828759099197292592) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227842846736) (lf 8043618184630142189620) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122059750981774) (lf 1044959920737026108) (lf 122059750981774) (lf 122059750981774)) (node (lf 1859763) (lf 1153022671488221232) (lf 1859763) (lf 1859763))) (node (node (lf 7969822190145161576596) (lf 918836587625283642) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577257623) (lf 1135009369001033786) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415255) (lf 140752387670028) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302006923448) (lf 1153049061244076102) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 105014166282383) (lf 139646903238752) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216607263) (lf 9298194960918998990938) (lf 69823216607263) (lf 69823216607263)) (node (lf 2072797) (lf 999920073488171028) (lf 2072797) (lf 2072797)) (lf 3326221))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 122606218076311) (lf 1117018059967332359) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551866543) (lf 1035953265466703968) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587355) (lf 999883789738131478) (lf 17114587355) (lf 17114587355))) (node (node (lf 1646725) (lf 3260753) (lf 1646725) (lf 1646725)) (node (lf 15637749925) (lf 9371927861033094037534) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1044959918186889238) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 855785095008075832) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 139647037456389) (lf 1543675923) (lf 1543675923)) (node (lf 1450153) (lf 9297996781644673400884) (lf 1450153) (lf 1450153)) (node (lf 12396644407632368042000) (lf 990896378270679102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121131109) (lf 1153025970023153712) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224882845061103626) (lf 102263641866298) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107989974287171734) (lf 9371972912422530613306) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976533143) (lf 1153003977508569102) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 1153042465382170712) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1138823) (lf 3244315) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9372063008604333998182) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 1153018271696814102) (lf 843875) (lf 843875))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 810743596881182766) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 124809066578008) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 972881983854805054) (lf 1859787) (lf 1859787))) (node (node (lf 10182836929063844724740) (lf 1134993976576671774) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 981883681256456244) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1022435875957178438) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 999913478834225208) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868947) (lf 112159246516300) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424494424216) (lf 9150566957436944203852) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900403601495359512) (lf 1153012773601722382) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1153060609606975708))) (node (node (node (lf 1155205) (lf 3309873) (lf 1155205) (lf 1155205)) (node (lf 8412526037914533249156) (lf 8412526032412612132894) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 1022435872064864268) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044961022799544484) (lf 1153049058022850582) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13758505101) (lf 3457387) (lf 13758505101) (lf 13758505101)) (node (lf 1433647) (lf 9150503890549486485550) (lf 1433647) (lf 1433647)) (node (lf 59929625501773) (lf 140754334023716) (lf 59929625501773) (lf 59929625501773)) (node (lf 17181769936) (lf 140752253616220) (lf 17181769936) (lf 17181769936))) (node (node (lf 10256777027746147745798) (lf 1026916381612605486) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 9298276004821570879540) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449541) (lf 720654015100207116) (lf 16443449541) (lf 16443449541)) (node (lf 2039929) (lf 1153035866433257532) (lf 2039929) (lf 2039929))) (node (node (lf 14832377997) (lf 117656804655190) (lf 14832377997) (lf 14832377997)) (node (lf 9224227824150619963546) (lf 9372081008709192351820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350227) (lf 1153049057485979662) (lf 122610379350227) (lf 122610379350227)) (lf 9445881521099733975230))) (node (node (node (lf 598023) (lf 3522881) (lf 598023) (lf 598023)) (node (lf 2751782949) (lf 8412634118803669221406) (lf 2751782949) (lf 2751782949)) (node (lf 15503794375) (lf 140754333843470) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1153025968546758682) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3375485) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904807) (lf 1135002771931267118) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966989003) (lf 1022424879901212728) (lf 14966989003) (lf 14966989003)) (node (lf 2007267) (lf 1153022670817132582) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 1026919677798285319) (lf 5973155865) (lf 5973155865)) (node (lf 12819308695) (lf 9298122885732774887482) (lf 12819308695) (lf 12819308695)) (node (lf 48934106488855) (lf 999902480764993548) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238745) (lf 999920076306743358) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696838159) (lf 1144034160575987717) (lf 34636696838159) (lf 34636696838159)) (node (lf 2072765) (lf 9298276023513268551766) (lf 2072765) (lf 2072765)) (node (lf 68725987057755) (lf 7969840197942238478356) (lf 68725987057755) (lf 68725987057755)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3227925) (lf 548871) (lf 548871)) (node (lf 122606218043535) (lf 1144039658604183652) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 1117019159478976608) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 792721505414152214) (lf 14967038111) (lf 14967038111))) (node (node (lf 1384601) (lf 3178841) (lf 1384601) (lf 1384601)) (node (lf 1400875) (lf 1134993975838244894) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1022425977399590938) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 990893083829436472) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422740499) (lf 837756401169678366) (lf 3422740499) (lf 3422740499)) (node (lf 3557187619) (lf 918833286473154612) (lf 3557187619) (lf 3557187619)) (node (lf 1712333) (lf 140750239850558) (lf 1712333) (lf 1712333)) (node (lf 7852564533) (lf 1153040263674527792) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550660251) (lf 1035930177937129530) (lf 12550660251) (lf 12550660251)) (node (lf 3825639449) (lf 9298276008120105762874) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 747685508603494414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 1153049062720471132) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 7527055295275178770462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1022398488668962828) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1153024868766679062) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 12684976293) (lf 7527109347266800336942) (lf 12684976293) (lf 12684976293)) (node (lf 1794251) (lf 127558583844968) (lf 1794251) (lf 1794251)) (node (lf 1663147) (lf 891820489096872004) (lf 1663147) (lf 1663147))) (node (node (lf 1243022086067363844) (lf 810743599498428462) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 33538661834773) (lf 9298140896832749518900) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134419) (lf 1044959922079203408) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 1153042463234687032) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894363) (lf 1035940073541779532) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550665770) (lf 1035940071327137868) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 999902480899211278) (lf 14564384921) (lf 14564384921)) (lf 2089087))) (node (node (node (lf 1105927) (lf 3309881) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 7527109338470707314718) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369576645) (lf 140754333827084) (lf 15369576645) (lf 15369576645)) (node (lf 57731273252903) (lf 891800697484918810) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9961376916589078724614) (lf 3359091) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 25841409253391) (lf 963865984212058158) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 1022424878693253158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753059315888) (lf 6789194542823244169252) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 14429659287) (lf 1135002772535476270) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 8043699252721969889338) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832672917) (lf 828750301762093068) (lf 14832672917) (lf 14832672917)) (node (lf 13872496543863466164280) (lf 1153042463503122492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832607381) (lf 1117010364392734806) (lf 14832607381) (lf 14832607381)) (node (lf 4094124085) (lf 9150566962934502342742) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 828750302298963988) (lf 121510733439131) (lf 121510733439131)) (lf 17249067257))) (node (node (node (lf 598033) (lf 3227973) (lf 598033) (lf 598033)) (node (lf 3288670245) (lf 8043744273325080887326) (lf 3288670245) (lf 3288670245)) (node (lf 15503909063) (lf 1022420479438716948) (lf 15503909063) (lf 15503909063)) (node (lf 13282196222757233557544) (lf 999920073890824218) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 792729753094504590) (lf 9371972905825460846638) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14966988943) (lf 140752723574840) (lf 14966988943) (lf 14966988943)) (node (lf 2023651) (lf 1153029267886997542) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 1116991671687872519) (lf 14563877015) (lf 14563877015)) (node (lf 16577405079) (lf 8486484160886587736122) (lf 16577405079) (lf 16577405079)) (node (lf 12618104419007622332438) (lf 1153025967607234572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956185273) (lf 999913479639531588) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615255) (lf 125353251864672) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 1117012562409160794) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 7231979442191768993812) (lf 14832853197) (lf 14832853197)) (lf 3260681)))) (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (node (lf 8191075032088930599054) (lf 1135033558995271782) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228325425) (lf 1144050653250650208) (lf 4228325425) (lf 4228325425)) (node (lf 53332555800657) (lf 882793497961725974) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1138699) (lf 3342681) (lf 1138699) (lf 1138699)) (node (lf 1433771) (lf 9371972897029367824414) (lf 1433771) (lf 1433771)) (node (lf 14564335817) (lf 124806382223408) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 855787294031331388) (lf 892971) (lf 892971))) (node (node (lf 14161191059) (lf 86870479077406) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 9298077846437966217268) (lf 1482931) (lf 1482931)) (node (lf 14027432081) (lf 1022431477776384068) (lf 14027432081) (lf 14027432081)) (node (lf 16712114357) (lf 8117414170323392626744) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627467) (lf 1135009369739460666) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 963882476886474828) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 891800696679612430) (lf 1777753) (lf 1777753)) (lf 68727329366077))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 9150368773764572102686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 1022407284762116108) (lf 1613893) (lf 1613893)) (node (lf 64328208785445) (lf 999903580947726358) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1206973497100812292) (lf 3424613) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879620749) (lf 8412553062806469427246) (lf 11879620749) (lf 11879620749)) (node (lf 1679437) (lf 1022413883442593828) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 122059079548998) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 918829990555516974) (lf 12147925139) (lf 12147925139)) (node (lf 31339638464533) (lf 1135006070466150452) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 140752723837016) (lf 14564352197) (lf 14564352197)) (node (lf 16712130775) (lf 7969849227131725791292) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832328853) (lf 1135019265209892940) (lf 14832328853) (lf 14832328853)) (node (lf 105016045559987) (lf 9150611993433217990732) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711884953) (lf 1153025967741452302) (lf 16711884953) (lf 16711884953)) (lf 1720444884832075838))) (node (node (node (lf 581639) (lf 3473723) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 8412553054010376405022) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 87970460688398) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 140748227035162) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10671497359) (lf 3539315) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122169870) (lf 981880382721572910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 140752723427366) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 7010609514903689986084) (lf 974947) (lf 974947))) (node (node (lf 14429708439) (lf 837768495663366196) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 9150503897146556252218) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679371776148) (lf 122056529248268) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303956300009) (lf 8117459209618201296958) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 990895282853200020) (lf 1144031962157006934) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685107381) (lf 1035945568885276758) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 1044923084413141012) (lf 120410684874907) (lf 120410684874907)) (lf 3195139))) (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 7046832169) (lf 9150548917749667250206) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1044959918052671508) (lf 5436416071) (lf 5436416071)) (node (lf 16712016103) (lf 140748495519780) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 9372080992216517935150) (lf 1450033) (lf 1450033)) (node (lf 14966907023) (lf 1130512370738184252) (lf 14966907023) (lf 14966907023)) (node (lf 2056403) (lf 140752387883046) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 1144013270325116980) (lf 12416458905) (lf 12416458905)) (node (lf 12819161239) (lf 1026922976333529146) (lf 12819161239) (lf 12819161239)) (node (lf 135804653084887) (lf 1153035863212032012) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445854497302812360888) (lf 1153040265150922822) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357582479) (lf 136348502524000) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576082975) (lf 9150612001129799385178) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353243) (lf 1153029266679037972) (lf 16980353243) (lf 16980353243)) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 1138821) (lf 1138821)) (node (lf 10805829785) (lf 1135043454599921784) (lf 10805829785) (lf 10805829785)) (node (lf 175926021685304) (lf 9371981942711529554020) (lf 175926021685304) (lf 175926021685304)) (node (lf 193520556769360) (lf 122056529330198) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 2885902347) (lf 3473755) (lf 2885902347) (lf 2885902347)) (node (lf 11745452195) (lf 9372080983420424912926) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 124807724400708) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 122058408460348) (lf 811083) (lf 811083))) (node (node (lf 12013756563) (lf 1035914784774340638) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 8412679166894570913844) (lf 1532083) (lf 1532083)) (node (lf 6107586627) (lf 1044959921273897028) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 999903583229427768) (lf 2007269) (lf 2007269))) (node (node (lf 120407194820755) (lf 963882479503720524) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 9298122895628379537484) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 122056529264654) (lf 66526426882121) (lf 66526426882121)) (lf 14020088513050675216444))) (node (node (node (lf 106501) (lf 3260711) (lf 106501) (lf 106501)) (node (lf 15369281699) (lf 7527082316872943042590) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 1022421578413490188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705812644005) (lf 1153040261929697302) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9731940491) (lf 3457383) (lf 9731940491) (lf 9731940491)) (node (lf 96768433094796) (lf 9371783754641110941742) (lf 96768433094796) (lf 96768433094796)) (node (lf 51132458688581) (lf 1022424878559035428) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248886993) (lf 140751448309840) (lf 17248886993) (lf 17248886993))) (node (node (lf 1237015) (lf 981880385338818606) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 9371972909123995729972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14161584277) (lf 140754334482524) (lf 14161584277) (lf 14161584277)) (node (lf 2089207) (lf 999906882032795708) (lf 2089207) (lf 2089207))) (node (node (lf 10805747853) (lf 1144026464464650316) (lf 10805747853) (lf 10805747853)) (node (lf 105015911276699) (lf 9298194953222417596492) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388745191374874) (lf 1153040261392826382) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 141304358756543))) (node (node (node (lf 1630343) (lf 3375425) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 9371783745845017919518) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504451858438) (lf 1022438071222370318) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1108013067185963174) (lf 7010609509406131847194) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 11745353871) (lf 3424633) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510351) (lf 9298140893534214635566) (lf 97318524510351) (lf 97318524510351)) (node (lf 990906280989769868) (lf 1022435874480783408) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 679987) (lf 6789194543922755797030) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 963869285229969460) (lf 3825410071) (lf 3825410071)) (node (lf 12819308723) (lf 963872581281824826) (lf 12819308723) (lf 12819308723)) (node (lf 1098999269854576788) (lf 999900281741705228) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 136905775325369) (lf 1153035866567475262) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 1035947770123173978) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 9150611998930776129622) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 1153018271562596372) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326211))) (node (node (node (lf 1646727) (lf 3457357) (lf 1646727) (lf 1646727)) (node (lf 12416524455) (lf 8412697169198452523038) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1022424877619511318) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 855780696961564720) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 837768493180338228) (lf 11879702673) (lf 11879702673)) (node (lf 122059750949006) (lf 1130531062436134972) (lf 122059750949006) (lf 122059750949006)) (node (lf 1728691) (lf 8117414165925346115632) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 963872583764852794) (lf 1269787) (lf 1269787)) (node (lf 855785096216887446) (lf 1144016568389992506) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122609976631495) (lf 720657313769357326) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 999920077514702928) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 122606352326799) (lf 139647037456480) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 9371981937213971415130) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1153042460818767892) (lf 16980353229) (lf 16980353229)) (lf 3162383))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 548869) (lf 548869)) (node (lf 105014032031887) (lf 1117018060974129252) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866527) (lf 1117018059967332448) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967070879) (lf 1153006177068728342) (lf 14967070879) (lf 14967070879))) (node (node (lf 1253521) (lf 3342673) (lf 1253521) (lf 1253521)) (node (lf 12416589993) (lf 1026907583170740254) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 140754333909014) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 882806692772347960) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812111379) (lf 783713205641134110) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 9371783757939645825076) (lf 1450129) (lf 1450129)) (node (lf 1513254010118275088) (lf 1130524465500487742) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131061) (lf 1153029268558086192) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404368998033136959498) (lf 1026922978548154426) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989973884518550) (lf 9150620990736868098106) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804116066455) (lf 720660612304289806) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007675) (lf 140752388292696) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1144052852877934716) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 9372081023002843512934) (lf 5570617411) (lf 5570617411)) (node (lf 1876195) (lf 1153022669743390742) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3375457) (lf 10403045515) (lf 10403045515)) (node (lf 11879669925) (lf 8412526041208705155118) (lf 11879669925) (lf 11879669925)) (node (lf 14698520779) (lf 124809335013468) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 990896382364319806) (lf 1859755) (lf 1859755))) (node (node (lf 1243006692703223812) (lf 1144001175697211422) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1482805) (lf 8412697181293080428596) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 124809469542470) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 1153035866164822072) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539877081226) (lf 1026932874152804428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 9298140910026889052236) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1153018271159943182) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1153060609606975676))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 9150395795362336374814) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 124809469067276) (lf 15369543875) (lf 15369543875)) (node (lf 9003056068993060733092) (lf 747685509408800794) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1679501) (lf 3506539) (lf 1679501) (lf 1679501)) (node (lf 34637904994343) (lf 9298077843139431333934) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 1022413883576811558) (lf 51132727140365) (lf 51132727140365)) (node (lf 17181769904) (lf 127558248300648) (lf 17181769904) (lf 17181769904))) (node (node (lf 10256777031044682629126) (lf 1035923580733145134) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973740181) (lf 9372062981116543303732) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564237461) (lf 1152999579327774732) (lf 14564237461) (lf 14564237461)) (node (lf 66528440295481) (lf 999917877149237308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832607393) (lf 1026938371710943318) (lf 14832607393) (lf 14832607393)) (node (lf 9224218816401005428890) (lf 981902372954128470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350219) (lf 720658413683654676) (lf 122610379350219) (lf 122610379350219)) (lf 1148555360443547838))) (node (node (node (lf 335877) (lf 3547567) (lf 335877) (lf 335877)) (node (lf 3288670247) (lf 9150503881753393463326) (lf 3288670247) (lf 3288670247)) (node (lf 14430036163) (lf 124805308383252) (lf 14430036163) (lf 14430036163)) (node (lf 66527500755045) (lf 1153030366593335322) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957263) (lf 3391869) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 1144009971320225838) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027415695) (lf 1022435875017654328) (lf 14027415695) (lf 14027415695)) (node (lf 2007251) (lf 999902482509824038) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 1035926879268028468) (lf 10268893333) (lf 10268893333)) (node (lf 16577454265) (lf 9371909862027747311674) (lf 16577454265) (lf 16577454265)) (node (lf 47834326425623) (lf 1153024868095590412) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238713) (lf 1153042463637340222) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288063580369010710) (lf 1144034161046044762) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1564735) (lf 9372062999808240975958) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 999902481301864468) (lf 68725718605901) (lf 68725718605901)) (lf 3178761)))) (node (node (node (node (lf 155659) (lf 3277077) (lf 155659) (lf 155659)) (node (lf 122608365592727) (lf 1144039658738401380) (lf 122608365592727) (lf 122608365592727)) (node (lf 1144019321196232862) (lf 1135033558256894048) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699579551) (lf 828750302433181718) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1646745) (lf 3211609) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 1144001175227203614) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 140754333941786) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 122058140024888) (lf 909421) (lf 909421))) (node (node (lf 5570256915) (lf 918821194462494750) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 8412634130898297126964) (lf 3557187603) (lf 3557187603)) (node (lf 1712329) (lf 140752723623998) (lf 1712329) (lf 1712329)) (node (lf 16980582645) (lf 1153042462697816112) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698143899) (lf 1116994971095728186) (lf 14698143899) (lf 14698143899)) (node (lf 8120639541) (lf 9372062984415078187066) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 792721504877281294) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 140753059430504) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 7895990176750040891422) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1022399588180606988) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7231979443291280621590) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 11476967565) (lf 7896044228741662457902) (lf 11476967565) (lf 11476967565)) (node (lf 1663115) (lf 17181728928) (lf 1663115) (lf 1663115)) (node (lf 137454121730218) (lf 122058945331268) (lf 137454121730218) (lf 137454121730218))) (node (node (lf 10268876947) (lf 837765197128482862) (lf 10268876947) (lf 10268876947)) (node (lf 29140480991253) (lf 9371927873127721943092) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 140754334384208) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 140752388030520) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832378011) (lf 1117004866700378188) (lf 14832378011) (lf 14832378011)) (node (lf 94905178124558541550665754) (lf 1117004865827766348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 1153024868229808142) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884832141422))) (node (node (node (lf 122887) (lf 3359035) (lf 122887) (lf 122887)) (node (lf 88859811084653856798556166) (lf 7896044219945569435678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 1022398488803180558) (lf 15369609413) (lf 15369609413)) (node (lf 65427854647335) (lf 990879889287249946) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9961448974183116652550) (lf 3391859) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 9150548926545760272430) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 1022425978204897318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974965) (lf 8560081973902582349860) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 1135002772669693998) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 918836585008037946) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482261) (lf 855771899526365196) (lf 16443482261) (lf 16443482261)) (node (lf 13872496543863466033208) (lf 140752388063292) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14832607373) (lf 1135024762768031830) (lf 14832607373) (lf 14832607373)) (node (lf 8389107771) (lf 9298140915524447191126) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 882793497827508244) (lf 121510733373595) (lf 121510733373595)) (lf 17249050873))) (node (node (node (lf 335897) (lf 3260741) (lf 335897) (lf 335897)) (node (lf 3825541157) (lf 963857188119035934) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1022424877485293588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 1153042461221421082) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 855780697969082510) (lf 9298194936729743179822) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14966939847) (lf 140754334187576) (lf 14966939847) (lf 14966939847)) (node (lf 2023635) (lf 1153035864956862502) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 1116991672695062580) (lf 10805780629) (lf 10805780629)) (node (lf 12819259559) (lf 9150566947541339553850) (lf 12819259559) (lf 12819259559)) (node (lf 122610110882003) (lf 999906878811570188) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303956054201) (lf 1153035866970128452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521357615247) (lf 125353386082400) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228243487) (lf 1135026961187078234) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 999903580813508628) (lf 16980353243) (lf 16980353243)) (lf 3293449)))) (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 8191210140627843104918) (lf 1144040758115811430) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094107697) (lf 1144052852273938528) (lf 4094107697) (lf 4094107697)) (node (lf 1585320401323098192) (lf 891800697216483350) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 1400995) (lf 9298194927933650157598) (lf 1400995) (lf 1400995)) (node (lf 15638077641) (lf 124806919094328) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 936852087324147772) (lf 909411) (lf 909411))) (node (node (lf 10403111059) (lf 1026907585385365534) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 9371864822732938641460) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1022435875822960708) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 8560136028093227171896) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 1144016568860000314) (lf 14698111115) (lf 14698111115)) (node (lf 12416622761) (lf 8412679180088710447180) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348809) (lf 936836692953399310) (lf 53332287348809) (lf 53332287348809)) (lf 68727329235005))) (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 11342749859) (lf 9297942726354516951070) (lf 11342749859) (lf 11342749859)) (node (lf 55530505183301) (lf 1022408384273760268) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 1153025968278323222) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797105876965343236) (lf 3457381) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12685025421) (lf 8486340039101441851438) (lf 12685025421) (lf 12685025421)) (node (lf 44535388921925) (lf 1022418281489170468) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 1044943975939375174) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147957909) (lf 963865986695086126) (lf 12147957909) (lf 12147957909)) (node (lf 33538661720085) (lf 1144013269855109172) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352149) (lf 140754334449752) (lf 14564352149) (lf 14564352149)) (node (lf 2040055) (lf 999903583497863228) (lf 2040055) (lf 2040055))) (node (node (lf 12684845197) (lf 1135019264605519879) (lf 12684845197) (lf 12684845197)) (node (lf 105016045559979) (lf 9298185946023162839116) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117012018962432152) (lf 1153029266276384782) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 14093884496544902529086))) (node (node (node (lf 1171591) (lf 3506491) (lf 1171591) (lf 1171591)) (node (lf 11745435815) (lf 8486340030305348829214) (lf 11745435815) (lf 11745435815)) (node (lf 12027664485213765386246) (lf 1022408384407977998) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608413863) (lf 1153011674895384602) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 8412697177994545545262) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 140754334040102) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 999902482375606308) (lf 974931) (lf 974931))) (node (node (lf 7895918115861830975622) (lf 837768495797583924) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 9298077849736501100602) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 140748226920460) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303956299993) (lf 999907981678657598) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 990895282853200012) (lf 119855827910746) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12685107381) (lf 1117010363385905238) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 140748226986004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227907))) (node (node (node (lf 1187975) (lf 3260743) (lf 1187975) (lf 1187975)) (node (lf 7046897705) (lf 9298122870339612098590) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 140752723279892) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 122056932065318) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 3288719401) (lf 7527109350565335220276) (lf 3288719401) (lf 3288719401)) (node (lf 122059750981830) (lf 1022435875286089788) (lf 122059750981830) (lf 122059750981830)) (node (lf 2056371) (lf 1153049059096592422) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 1144013270459334708) (lf 14563942553) (lf 14563942553)) (node (lf 16577454247) (lf 1035930175722487866) (lf 16577454247) (lf 16577454247)) (node (lf 122610110881943) (lf 999920072951300108) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445854497302812229816) (lf 1153042464174211142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014166282391) (lf 138547391594592) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 9298185953719744233562) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 1153035863748902932) (lf 16980353229) (lf 16980353229)) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 1204357) (lf 1204357)) (node (lf 10805829777) (lf 1144050653720461432) (lf 10805829777) (lf 10805829777)) (node (lf 175926021685296) (lf 9372063007504822370404) (lf 175926021685296) (lf 175926021685296)) (node (lf 1585320401323098192) (lf 1044923084547358742) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 12550791339) (lf 6862999539014284247086) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 107762877947972) (lf 6107521091) (lf 6107521091)) (node (lf 811051) (lf 140750106132540) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 1116979578067157022) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 9150548929844295155764) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 140752723673156) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 1153025970560024632) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776331) (lf 981896877879017548) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622809) (lf 9371909871923351961676) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 1044923084010487822) (lf 66526963769417) (lf 66526963769417)) (lf 14020088513050138345532))) (node (node (node (lf 172037) (lf 3309863) (lf 172037) (lf 172037)) (node (lf 12148088997) (lf 7896017198347805163550) (lf 12148088997) (lf 12148088997)) (node (lf 11953940561512800755716) (lf 1022424876948422668) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474179749) (lf 999920073622388758) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155211) (lf 3178857) (lf 1155211) (lf 1155211)) (node (lf 103365905563788) (lf 7896125293534955274286) (lf 103365905563788) (lf 103365905563788)) (node (lf 42336231399437) (lf 1022425978070679588) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248886961) (lf 122060287508568) (lf 17248886961) (lf 17248886961))) (node (node (lf 47830836387863) (lf 95666437881902) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 9150620987438333214772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836805) (lf 17181925598) (lf 14832836805) (lf 14832836805)) (node (lf 16577781975) (lf 1153029269363392572) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894357) (lf 1144026463994478599) (lf 12684894357) (lf 12684894357)) (node (lf 105015911211163) (lf 9371981929517390020684) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388745191309338) (lf 999920073085517838) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 140204310257855))) (node (node (node (lf 139271) (lf 3408193) (lf 139271) (lf 139271)) (node (lf 15503581351) (lf 7896125284738862252062) (lf 15503581351) (lf 15503581351)) (node (lf 13490512067) (lf 124809469083662) (lf 13490512067) (lf 13490512067)) (node (lf 1044962122311188646) (lf 1153024869035114522) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 9371927869829187059758) (lf 105015240155303) (lf 105015240155303)) (node (lf 990904631520952460) (lf 138003608895536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111830139851395718072385586) (lf 8560081975002093977638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 981883683873701940) (lf 5972893719) (lf 5972893719)) (node (lf 12416606375) (lf 8412679170193105797178) (lf 12416606375) (lf 12416606375)) (node (lf 1761367) (lf 1153022669072302092) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 8117540274411494113342) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 17044242358287) (lf 1117012563415990362) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548469) (lf 9298185951520720978006) (lf 1548469) (lf 1548469)) (node (lf 9224371956382669815962) (lf 6936804515414115024916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3416479))) (node (node (node (lf 1187973) (lf 3178833) (lf 1187973) (lf 1187973)) (node (lf 15637749927) (lf 8486484145493424947230) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 1022425977131155478) (lf 7047028805) (lf 7047028805)) (node (lf 16712016101) (lf 990888685782925360) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 1450159) (lf 8412553066105004310580) (lf 1450159) (lf 1450159)) (node (lf 122059348295822) (lf 140752723607612) (lf 122059348295822) (lf 122059348295822)) (node (lf 9224480056518695862450) (lf 999902483180912688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 963872580610506759) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974287270054) (lf 8486529196882861523002) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122609976631447) (lf 1153002877996924942) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 1153042464845299792) (lf 2056315) (lf 2056315))) (node (node (lf 122608365609119) (lf 1035953267547095140) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 9298276025712291807322) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 140752387735572) (lf 14967070935) (lf 14967070935)) (lf 3211535))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 90119) (lf 90119)) (node (lf 122608365592731) (lf 1135032459349426276) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 1135032458745249888) (lf 12819226783) (lf 12819226783)) (node (lf 140202699612319) (lf 738678309885607958) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1384593) (lf 3424599) (lf 1384593) (lf 1384593)) (node (lf 15637815465) (lf 1035914782559698974) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 124805308432410) (lf 14027399367) (lf 14027399367)) (node (lf 16712016073) (lf 936849888300892216) (lf 16712016073) (lf 16712016073))) (node (node (lf 3422724115) (lf 810734803271188510) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 7896125296833490157620) (lf 1466419) (lf 1466419)) (node (lf 1513262256791027728) (lf 138003609010238) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8389566565) (lf 1153030368069730352) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579283) (lf 1026922978682372154) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 9298194943326812946490) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 999883789201260558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 1153049062452035672) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335431) (lf 3359007) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 6641611579735509680158) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 9372081032898448162936) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 7010609507207108591638) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 12685025451) (lf 9150395804158429397038) (lf 12685025451) (lf 12685025451)) (node (lf 13758980235) (lf 15235530912) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 122058542678078) (lf 2056395) (lf 2056395))) (node (node (lf 10182836929063844724740) (lf 1144001175831429150) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638579237) (lf 8486484157588052852788) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 140752723689542) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1153040264211398712) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797013) (lf 1026932874287022156) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399003) (lf 9371927886321861476428) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 1153022669206519822) (lf 14564384969) (lf 14564384969)) (lf 1153060609606779068))) (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 9297969747952281223198) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758963909) (lf 1044959917515800588) (lf 13758963909) (lf 13758963909)) (node (lf 1099004218327990436) (lf 846764701211131930) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 9371864819434403758126) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 1022418281623388198) (lf 51132458639373) (lf 51132458639373)) (node (lf 15570960560) (lf 17181687968) (lf 15570960560) (lf 15570960560))) (node (node (lf 10268893331) (lf 1116988374025961518) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 9372080995515052818484) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449493) (lf 1153002877862707212) (lf 16443449493) (lf 16443449493)) (node (lf 66527500640313) (lf 1153040264479834172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684796045) (lf 1026938371845161046) (lf 12684796045) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 8412697199984778100822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350171) (lf 1153003977911222292) (lf 122610379350171) (lf 122610379350171)) (lf 141304359002361))) (node (node (node (lf 204817) (lf 3178821) (lf 204817) (lf 204817)) (node (lf 3825541159) (lf 9298077834343338311710) (lf 3825541159) (lf 3825541159)) (node (lf 15503777987) (lf 1022407285298987028) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 1153035864151556122) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 9150611976940543574062) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966988999) (lf 138003608961080) (lf 14966988999) (lf 14966988999)) (node (lf 2007219) (lf 1153024869840420902) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 1035926879402246196) (lf 10805780631) (lf 10805780631)) (node (lf 12416508055) (lf 981886979791339578) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419557713788998) (lf 8117423153333391573004) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905641107641) (lf 140752388079678) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1288063580369010702) (lf 1144034160575987719) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4228341807) (lf 9372081014206750490710) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057741) (lf 8560136008302017871892) (lf 68725987057741) (lf 68725987057741)) (lf 3211529)))) (node (node (node (node (lf 286731) (lf 3293461) (lf 286731) (lf 286731)) (node (lf 122608365592719) (lf 1117019160485757030) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228358201) (lf 1144040757645852768) (lf 4228358201) (lf 4228358201)) (node (lf 17114587295) (lf 846764700942696470) (lf 17114587295) (lf 17114587295))) (node (node (lf 1646761) (lf 3227993) (lf 1646761) (lf 1646761)) (node (lf 3959775267) (lf 9150611968144450551838) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 124805576917028) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 1044936279357980728) (lf 893027) (lf 893027))) (node (node (lf 10134659219) (lf 963857190736281630) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 8486421107193269551156) (lf 3959840803) (lf 3959840803)) (node (lf 1712273) (lf 140754334236734) (lf 1712273) (lf 1712273)) (node (lf 16712114405) (lf 140752387964976) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 1116994971229945914) (lf 12550627475) (lf 12550627475)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 828750301896310798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 8043564129339985739806) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 1022401787203895308) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 7674701301061115166742) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684976269) (lf 8043618181331607306286) (lf 12684976269) (lf 12684976269)) (node (lf 14698504387) (lf 17181925536) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 1044942876427747396) (lf 8389501029) (lf 8389501029))) (node (node (lf 12147925139) (lf 837765197262700590) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286629) (lf 1026919677798645812) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 124809469689944) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7231979464182001549372) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094669) (lf 1117004866834595916) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 1135019264605683788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043033) (lf 8117423154432903200782) (lf 136903762043033) (lf 136903762043033)) (lf 14093884496544902529086))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 8043618172535514284062) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 1022399588314824718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 122056529362970) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961448981879765196806) (lf 3424627) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 9298122879135705120814) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 1022435873809694758) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 1153018272636338212) (lf 958547) (lf 958547))) (node (node (lf 118208171532435) (lf 1144009971790233646) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 8412634134196832010298) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 936836692819181580) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543862660726840) (lf 1153049060572987452) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 846764701211852940) (lf 1135024762902249558) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570860085) (lf 9371927891819419615318) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245066907) (lf 972865490375082004) (lf 122610245066907) (lf 122610245066907)) (lf 141304291885304))) (node (node (node (lf 598057) (lf 3342661) (lf 598057) (lf 598057)) (node (lf 7046766629) (lf 8412679154799943008286) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1022425976996937748) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 140752387784730) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 855780697969049742) (lf 9298276001523035996206) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13624729743) (lf 1022421581634715708) (lf 13624729743) (lf 13624729743)) (node (lf 2023603) (lf 1153040263003439142) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 1135006071070359604) (lf 12416393365) (lf 12416393365)) (node (lf 12819259543) (lf 9298140900131284402234) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748119) (lf 1153029266142167052) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 999920076709396548) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 105014166282395) (lf 126452897726560) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 1144034160576036954) (lf 8523341871) (lf 8523341871)) (node (lf 1810651) (lf 1153025968144105492) (lf 1810651) (lf 1810651)) (lf 3326217)))) (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 8191210140627843072142) (lf 1144040758250029158) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441185969646010416) (lf 9150621013826612281444) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 193520556802136) (lf 972865490509299734) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 1532075) (lf 9298275992726942973982) (lf 1532075) (lf 1532075)) (node (lf 15638143177) (lf 124807187529788) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 972880884343177276) (lf 909387) (lf 909387))) (node (node (lf 12013723795) (lf 1026907585519583262) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 8043744285419708792884) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1022438074846249028) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 1153024871048380472) (lf 2072821) (lf 2072821))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 8486466156383682871372) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 972865489972428814) (lf 66526963769431) (lf 66526963769431)) (lf 14020088513050675347548))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130211) (lf 9371729702649489375262) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953832472922519257092) (lf 1022413881831981068) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280612) (lf 1153030366324899862) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1207006482449645572) (lf 3408231) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12684927117) (lf 9150422825756193669166) (lf 12684927117) (lf 12684927117)) (node (lf 51132727140427) (lf 1022420480512458788) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449927727) (lf 140750777221190) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253525) (lf 963865986829303854) (lf 1253525) (lf 1253525)) (node (lf 64325524299797) (lf 9150611980239078457396) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832787653) (lf 138003609256028) (lf 14832787653) (lf 14832787653)) (node (lf 17114783975) (lf 8560145037491505184828) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328845) (lf 1135019265344110668) (lf 14832328845) (lf 14832328845)) (node (lf 105016045559963) (lf 9371972922318135263308) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 1153030365788028942) (lf 1794139) (lf 1794139)) (lf 141304358953183))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 9150422816960100646942) (lf 15503532199) (lf 15503532199)) (node (lf 12027736542807803314182) (lf 1022424877082640398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805189808295) (lf 1153018271965249562) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 96217938911371) (lf 3375481) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510375) (lf 8486484154289517969454) (lf 97318524510375) (lf 97318524510375)) (node (lf 990906280989769924) (lf 1022418282294476848) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974899) (lf 1153024869706203172) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 918833288956182580) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 9371864826031473524794) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 1153012773467504652) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303956299961) (lf 1153030369009254462) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990895282450497676) (lf 1026940570734198874) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1548475) (lf 1135024762163822678) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675162) (lf 6936714443421567451156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260675))) (node (node (node (lf 1253511) (lf 3342663) (lf 1253511) (lf 1253511)) (node (lf 11342766245) (lf 9371909846634584522782) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 140754333892628) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 140748629737510) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 3288719377) (lf 7896044232040197341236) (lf 3288719377) (lf 3288719377)) (node (lf 114362766901390) (lf 138003608993852) (lf 114362766901390) (lf 114362766901390)) (node (lf 1859795) (lf 8560118009296671146032) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 918836587491065914) (lf 14564139161) (lf 14564139161)) (node (lf 16577454231) (lf 1116994970223116346) (lf 16577454231) (lf 16577454231)) (node (lf 119311441649815) (lf 1153042460281896972) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 140752388145222) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 122606352326807) (lf 138547525812320) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705567) (lf 9371972930014716657754) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 1153040261795479572) (lf 1810637) (lf 1810637)) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 88521290481808) (lf 1144050653250650119) (lf 88521290481808) (lf 88521290481808)) (node (lf 175926021652528) (lf 9372081021903331885156) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859683) (lf 140748227002390) (lf 1859683) (lf 1859683))) (node (node (lf 10403029131) (lf 3539291) (lf 10403029131) (lf 10403029131)) (node (lf 11745452171) (lf 7527082325669036064814) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 124807858618438) (lf 6107521035) (lf 6107521035)) (node (lf 614443) (lf 882809991307231294) (lf 614443) (lf 614443))) (node (node (lf 7748434236364146507923) (lf 1134993975837704197) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 9298122882434240004148) (lf 1466515) (lf 1466515)) (node (lf 1761491) (lf 140754334285892) (lf 1761491) (lf 1761491)) (node (lf 2007221) (lf 999906881764360248) (lf 2007221) (lf 2007221))) (node (node (lf 120407194820747) (lf 981896878013235276) (lf 120407194820747) (lf 120407194820747)) (node (lf 136901614280873) (lf 981896875395989580) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769369) (lf 140748226936846) (lf 66526963769369) (lf 66526963769369)) (lf 114852565098911132447113276))) (node (node (node (lf 303109) (lf 3408175) (lf 303109) (lf 303109)) (node (lf 15369314469) (lf 8043591150937750011934) (lf 15369314469) (lf 15369314469)) (node (lf 13490495683) (lf 1022425976460066828) (lf 13490495683) (lf 13490495683)) (node (lf 1099005867797004484) (lf 1153042460952985622) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 13758472331) (lf 3211625) (lf 13758472331) (lf 13758472331)) (node (lf 103365502861452) (lf 8043699246124900122670) (lf 103365502861452) (lf 103365502861452)) (node (lf 51132727140421) (lf 1044959919126413348) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638077617) (lf 140751985180760) (lf 15638077617) (lf 15638077617))) (node (node (lf 10256524826167014998022) (lf 95666572099630) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93091568025196665124454420) (lf 9298194940028278063156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443482329) (lf 140753059471464) (lf 16443482329) (lf 16443482329)) (node (lf 2023655) (lf 999907981544439868) (lf 2023655) (lf 2023655))) (node (node (lf 14832378005) (lf 1144026464598868044) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029098) (lf 9298276018015710412876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584816600607743361050) (lf 1153042460416114702) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1153061709118619870))) (node (node (node (lf 204807) (lf 3440961) (lf 204807) (lf 204807)) (node (lf 8486285992611741450374) (lf 8043699237328807100446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497987) (lf 1044959917650018318) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 8117423161029972967450) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 1026916379263762478) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989720716) (lf 140754334122032) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 1153018272770555942) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 98965106982964) (lf 3825410069) (lf 3825410069)) (node (lf 12416606359) (lf 8486466146488078221370) (lf 12416606359) (lf 12416606359)) (node (lf 48934106587207) (lf 7010609501709550452748) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283609) (lf 999917877283455038) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 34636696870935) (lf 1135026961791287386) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091061) (lf 9150621006130030886998) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 7010609506107596963860) (lf 1810525) (lf 1810525)) (lf 3514795))) (node (node (node (lf 1253509) (lf 3211601) (lf 1253509) (lf 1253509)) (node (lf 11879653541) (lf 9150566932148176764958) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 1022431474689376278) (lf 5973352521) (lf 5973352521)) (node (lf 15638241481) (lf 122057603153968) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027202705) (lf 98964972404743) (lf 14027202705) (lf 14027202705)) (node (lf 11879702697) (lf 8486340042399976734772) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 140754334220348) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1153024870511509552) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707987) (lf 963872583899070522) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974287270038) (lf 9150611983537613340730) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 118211661586583) (lf 720658413281001486) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 140752388227152) (lf 1024123) (lf 1024123))) (node (node (lf 87421577519247) (lf 1035953267681312868) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9372063002007264231514) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 1153049057888632852) (lf 140202699612375) (lf 140202699612375)) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p38869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441639486b51412281c285850f180e2ed404885e1093616bc3da8bdd11ea41c486e47b39412281c1e487b30d921b141448687073a440e28780908f67282450386e90dc20bcc14287b30d7e03fc3b8849321fd1ece1c38789183e1e345c083eb0f162fd4361867318321ad43d991019f3e106287fc177012143f617e82eca17f1e1c85f50fb875e43bc2e0455b870a0df408a816902a9154e2a986e50ab543e686785db0d5a14bc296829921ef0a5401b50f5885a109c2a850f383163ec61eb8fb0a1e30c8c19084a2a1df215c432889ea1db1e2439b87c09ff73fec44a50418f1617b48204fbd8f0e1c5c7de47b38f061eca875c0fb043d221e46e8886a1d305dc14290e781fe0242872c86510ad22ee46488baa0931a8482488528f670fac3d950e388d61962870c8f1109a1ebe3c087af0dae0eaa86fcffd11c540163c283e902fa43641d6869f2009437628b85b8a1b71e140be85bca1b30fa47d047e3912a1f8c4528618a1af239c45347dd91ca1f7486ac8a70c31434e39486b50f59434612e82eaa19f1a8c37b85daa0d322ac83450cd888200da865c2850745432628584f6a18f03140ea50c589220242861c4a50a4217ac2ed4f978f1a3e541e28f9706420c8c83750c187b61e3485fc5f91f31207e46f881ea05f40bc0384f958f1a1aac15082a31f29212e451884aa17b195434550bb91861a8285cc4ab0d5942de39c87bea16b1dfc39587b0894f1e3437d83210646129c2ee50b38f1a175c37d83c6a1631f7447250af863641527d6c78d1f5941863c1849b0d664182856c7e311c61e62855c29d0d5942a606d84f8a14f062c84650a58dce1bec2aa50a3852e0f5c850c0c50579427e4798894a0d31e0c2de85bb0d2e41a284ec7810f65426e2358f90a13322ac594509791ca239c42e5095a10e1ab2455c77f11e223d43f187dd11c6225c84a47df8fbe22aa84ac5bd0b761a443678796a127147c2c5509185460674835508f831641ae1fe878d20d5411e3c6831b208d42363c6831b07fa0f02845c78d1f6142262918525006d163e3a08153070916262c786ed0b11421e25684a9006d42163c0879721074144840c7810e521ad43d746538c46194a83fc62708d61cf4330507d8942407283dc7c90f8141e620487c0a0ef09f413b8640a0eb189c315825ea0e73abc15c82fd04bd22763ef889ca0e3239c44b506f8962129e25780368947129c25180369ff33fe444b506d815a10bc08e8036917322e447b506b86360f1a834c6d50f59419e314862b006d4196475887b919221ea831c51f0b19418647a87dd112e23c43f188e30bca1e5c36785b8a0bf1e043d7503b86361e341fe829d207541761fe9058a0b70f5c15c5059852e0c6c3c6903aa0af189480e50558e82054c1bf5053818a0aea828d03711e1413e37d85909173237445c504d851a0b42825c3d7077d230646086a0a0631ed481882d0a0932324461504787fa0efa822c0c5057d410e29387410c02054c2c847ad8f021eb2820c7170f4540fe0e38554a07b05dc1d1503b83160f1a81cc895206f23cc471503591922102819c781051a0fd416a87b52063210446488f8a05f231c3f54359808e09dc1128242869f0d3c373835880d3149c2eb406580d2019404b80b2a05b0c541df502b8e820552814c31306fd3e4639f8f90a04f15b42b986fca04b01140b78090a047189c35650218e3e0d4a80fc05905260a5412f4eb58c4a18a42274eaf84f209dc15c4eab9d563ad42388eae9d5711dc23e8eaaa03b1e3414b86aca03705dc24b9016a033128435640018022000421b501780b209ec04850158ba21ab2809c293094a1ab22c0c5810af61bf2808c05b09160242807cdd50f763742806c8e11059402e0b9821e90e3237c43850098efe401c2de83ad112a1b443f188e30f3d401e3bf884d10aa1f8c3ef88e3113a16ec2de86cf0d221e7a802c6db0b7d400e14b82bf036e0f1238ac7870e2a1e92800c49501213ffe7ff879f11c61f8c42688cb07561a7436e4fff8d1e1a4c0cfc6dd0756233c46e88508337066c0cf80369ffb23cc4264ffb91e622927fcc7dd11e93fde0a982189f273e4c2ee4ff582a6162a7f3c78b0bde3f9a7f9c31506ad3fc638b8fee9f771e1c7dd4fef8f0e0f8c7dd4fe7831a18147f34fed8c4a18fa7f5c81711aa1ffa7f4c7410df93f9e29085d69fcb1e2c25285da9fc704e40e94fab8f163eaa7f0c8fd1fbf10743f0c7e110c53f7624787709fb705f41d84fd99f3a22927ebc79d0d260eaa11ec23d01213f563c585270bfa12ac2ea4fd38f16149c2fe84ab0bb93f461208fcf8c4a11343234fcd8f1a0a5c1e24fcb852e3f263c6831b077d3f1e3c08fc69f831e047e087e311c63ed442787dd11ea3f1e3d887b30d9a1a343cc4fb5875a1b447da4fc591ea3f0e473884e9f831e0442688f1075a1b5c3d84fbf86120eaa7dec5f90f453eee2fc87a89f731c5c3d24fb7871a106a7dac3af0d261e627d9c781112a225c3f187dd11c623d43cb868d0f593ec614b83c29f5f1e340bd8fad852e0f5c18d83c49f5712ac29385dc9f531a8447a88c191ce23027d3c7010d661e627d2c5970e4e3e8e382838d0e993e863c1817d075d3e7e42d8f9d91e623c27cdc13906a53e6638b87a89f2f176c37d83c49f2b176c7c9c52d0a5e00da7c8c62704ba19827c7c73b0f89) (ReplayFast.packedGroup 6 0x1ca40cf514ba2a601244168a07229a25bc385914b1295454e47887130eca454c4b7514b8efa45444788663009220b450386210086011c35f914aa29b011402383132299455e4d99155894213628a9c045009237341998e84a2a30fbc747872f1445453e0228043008e0aec160828b052e0f244c8878507560c1c184896f229b0e641aa514b85760b041458297079226443c283090756213447988af0c6a1ac428589b2a293098c6685133a26601c2478c71111e1451e0389133017145161998335082d450e1eb8990a2430a741fd82f08f670a5c3d94e8f87ca0fbc3e08a229ce30f241eb833d132221143c2828d11e621341d54d2d808e01247388e8f0c5e3a12478c77d11e2288c39787730d8a1f041798c4b87ca0e1c1ff8409073226444a5896f0f0a0a3418483cb082e0eac4d4cffd10b523c636184ff13ea26a437687210e62284435a87ad11e223cc45280450092155c2ac85930bbe18524d4c0490d8613fc28587710b5227342c989b313ea01144d489df0a4217bc2ac49a98f02126c28b85e10b72225644a88f3114a1852416c625105926863c0828b052e26441fa87b5061223d47e183aa933b0c6c1be482d8e1e19f431f47b387ae0afa3bec6a9105a1df402380430f6634b402180490d4e136462589b28f671df40218049105a19cc3d986a70d5e1c1c89084d9008601243c4899d189626ea4cec04300921e2c3c68c4b135225dc4ce89a107d6178c84251218efa010c023882d0d5234b635f82ba9a3f16a42c348b5919222d2625cd2d1a3e130462547fb809a237c3fd80caa21f1e243c682e1081934d635a864e8fd323543f480709a53443c038477d8dc21ba4890882d0d121df43648d291a6a32ba888c071222208c28a0c7070d5e18841aa8353045a0f2431b8799227f22cc46e88e8a27b1034687513b82d20242898c2dd04bd44161ce80909a6b332466187749117222c409c8df1025330e0b98cc29a531a9c67dc05500b613da466c8e7119a1b723bec7b319f620b4344866322421afc882913119aa1ba437087750e0e1abc310877d0de640942ab85550866177c31a88b311ba23a43cb47eb8fd601c266acd3519be1bcc37486a900ae015402c805b190a318c66a82eb1a5216341638563126d44e6446880991c2202289bc5e5176144d603880b322671fcc3f35105a20a44c607e8caea20b1dbc3449104a25f17942f189a2a20b44b48828090a25b016402b86e90dea0e02881c103028133ee416868922421bd437486e119f61b2488187751412143c2d98090a25711b427e510399f61b24416868922421aa488183e522560e7404880f305da1e243c69119171e0fbc55c511987d64462895c3e50dea1ba4894c05700b20e12881c82d19f61b2433986890f6618b489086a9073a44a407c82bd22060aea894c76f0c421e2c3c4877d0de61ba43c680912022015c4f08a251326284c2c686b50e52273c28b83990f6a25c447b8309224f1c2c892c8dd2247233c36e5103868e090c0139102a22f237c3fd4cfb905a448437486e119f61dd41ce86890d7e445a88cc3e715e5445643f87f391c21fca67dc82d0ede1afc2d99118841b08341c04cc982ea330e07d80909413015c02c8380905b1ecc89086f10dd21b8436286c30ee620b414280ff1992330c048901700b6196c5048a1299933324661c04700923504661862f1a3d332607f86e10dd21dcc14282f3105a024480b86f10dd2196c02d87070d5e1b843b983870f121df43c68a091316285c1e683eb0832425c3cc4a099a8233543258d288f67448437886e90dc21ecc88a8a090cfa1b14361863f0ee6190414280ff0092024480b8cc90f1a33fc679c3d1079a09044aa4cc98de21ba432d805b0f1a284c4c98cc919db0f2c1208970999333ec664864b19e528268908ced14120a1434486c4a2431ba43708687223f1b0c885c4930ee1282688a87b30d52442c364911f140e282404880f90579447e3c68cff079a261c4c28caf223b03f4048510ba22a1ecc3c6910b19fe0f344c38985220d442e88a8a071412441a676d1150f661ba437087730d121a1c67f8ced082a32bc66f86bf2215446e06082bca22b1ecc374878d0dc220b467f9115220a1dd288ac67d074244545c083cb167144561d0867d22270f441e68afc905b1ba4370877102ee1dca3d9c6e90dc220b43ba87b3220b05d465747b38dc21ba441687730d0e1a2488287b3195e442c88981c51a75442e35386c9221603ec88a51198dc21ba43b986870d12445e3538305222b0244808805509ed444e3c591130bc6143c4f5511393ae2fa428985e7174127662d9877493af27644eb809093d727ac4f68090a22340343f3482d905a1dbc65781bd038a1bcc37085548fd71fac09288c7101940fe0e6903ea21f443c3f4488f911e443e46a8880a21b2394473885d0841442e69686a70092010c26c8d1f189613044d2482da20a1e2437486e10e861b143618771050a03fc24981772212350417e82b50562312c661803b04de442c33588bf11c220b4119822319aa0d8480b8d0f07de2502885c47708fa34a468f805b00920242417c8d5105d44265058a0d0121441637886e10cfa1b141588640983303cc04847b38efa1e2460f878b17ea1e345c083eb0dd21b843d987750ee61a243438673183244143648a09140e16cc883c3050121)) (q (ReplayFast.packedGroup 6 0x238c47288f311ce213442e841d05e60aec4d0828b1f7e26220cfc77d0e6a067c64e8049105a282c3be819f0e6a26cc64ec07f00fa1efc3e081fd043d27f615386ac936700841e887b30d5e1c243bf894f132a0a3418483e71365067e39a80210efe0124416877d033e25041e88c9d14160fbc42087b31309210635c8049105a0a3418483ab10a6215c4648865108223f484089fd0ce6196c4d08d4d848a0bcc1684c9d87a21dfc02280470f8218c41f28985051a0c241d5884d11e6216c807841b066639ca4d0c6730d8918c61ff87c0833f18c40cf49018e221dca318c0210efa240431848cf8a2e16ea318c7350f821abc384877f07a218c44d088cf0ce628544a2898907de1ae4629c28d18971e6481b90e0919f0f4402488cf13ea312a467c6c50f8201244a7899507ce233c15389df93be3cda625cf690c5e3d42318c3d10e6a1f0435787091342281c4a789950c620f9c36286630975281e46189f587de0fac496463187a21abc310877f0092253c4ca83e70c6212ec15389df8c5e3cba4d0c31b052e412a480c0210d5e1c243bf83e5120219cc4d0894507a21ecc4ef89889343240433183e500421abc39a87090efe0114021877d07a2230c3d984bb0f7e102c4d081d10bbe1e7c47288e710ba403c1e883330835268600e801b0c0606922bdc5c7034912ee35786210e121dfc0218049132a15ec4a7828d06120eac24c884d11e622bc47186350f3e177c25d84dd1375240601089a10c5e1b1417983e50d5e01141e887090efe24046ff49df851a0c244d9c3ab215a21324d0c6c505e60f94357804500920f44384877f1be624063cc833311e323bc3f08418919f285432c902309c21b0a461c77f21061e62318c57b09321ab22bdc995129e0a3418483ab0d6e4122010c85f004112f63b785568043008437588f10ce62844024882d140e1df44a58e8f05a625bc4a586b70d461a943318043008e012415d82bf0d7e0f2426c89b322861ac438586210f0a0a3418483ab109a214c47988c9115e230c31a86a1097a12d4620402190be008220bc309067500860108417009220b450388f10cc6252c310877d22a20b4c4b7870b0086011c3d989910f0a0a3418483cb0756213447988af0c6e1ac44d9857b05760b0435581c509b915ee02488f10086011c35f84d909be1aac0e282be882f0b4c024882d140e25bc3be894b22a223c43398a110d6e008431080450086011c3d989910f0a0a3418483cb0756214c46488c3082e0aec16086ab038a13744d986b10d42126c4ef87110a42156220bc77d129645444c88785051a25bc1e583090756214c46488c3109a23cc42d8049105a281c38588f10ce6284435b808100e6007c12f86630c42010c17986bf082e0e1c3888deb0c6215ea3d9c043008e1eca431c31507aa0d5a010c02110bf010c023864d85fa0a4c15d463392de0b4e389914c804300840cfc0471ce500861698049105a281c42f86330c621c440cf86c90e22067c8a6896f0efa252c8a888f10ce6284435b808100e6007c12f8049105a281c310804305e600844678307063626443c2828d07960eac42988c9118615ee350849909b21ab44d982a7097a12d46b04021a29a25bc39a8a110c420114024876f0af6008437d855680431f0451180c7010201cc00f825f00fe007437e8385004205542be857f09f500865088781018e252c35b808100e6007c12f80210106163c236864d0d5613da326c043008e1ab415f8499079243cc4c8828d061241241d5457b870e45344b7873512961adc3108043008e19346258a23081a1e043948297057e0f2420b8f9f0f69067e8a6896f0e6a1df44a5915111e219cc50886b7009220b450386210086011c35f914f05760b04429828b052e0f24464899111861e14350857b052e252c0cf840d0f7e142c30189b30936277a2bdc7c114461ca44d042d38af61b24024882d140e217c388914d12de18cc3be894b22a223c43398a110d6e0204039801f04be188417982d3119e3aa439a894b0d6e45344b782d30dfa145403e8045003601cc3268c4b01ba288c6bd8c530e52451419688630dba219446948cfa29a25bc39a877522b60df2169c307063626443c2828d07960eac169903510a519361ad91590a2a1bf22bdc049105a281c42f8711229a25bc11787350c6618c43be894b22a223c43398a110d6e1884021804709fe1afc8a782bb05822134429885105160a5c47988c911ba264445288411186233c3c282d305aa1a8417b857b0eea164c28589b313ea12ec30e419f85161adc205819f14461b544d0457ba29a25bc4c883090e6a252c8a88673142224040218039070e1dbc738857b1a9a3a8c25e816108f6451a2bdc99106121e144a5807d003601cc1ad86fd0a2a456436e80dd081a1cb432687bf139a15ec6c9485f8efa252c8a8808100e623c4339801f04be2844024882d140e454c8a586c912960bcc8a6885f0e1625ba42fc6630c4201140248735229a25bc6f58dcd193a3a7c6259145065a0d6c511885f0dfa1ca446e8515224537ae8a6896f0e6a0114024877522ae37ac1998f18a2af25bc31080430092456c183831b13221e1414683cb0756213447988af0c6a1ac48ab515b80fe007403986fd070214542b7915902a944ce23f9132a2b30ff40cf828d1321067e1fe840b1322288c3c283cb0612) (q (ReplayFast.packedGroup 6 0x179487cc49b0b71437624d85bca1771c6c856c44d1fd9421635985e7210941ee2cb8748a0f30a341d850738e5e1efa777ceef0c963dca819cf2d0e8e3e12818c42708d9403e16588b2a00719943a44fff8076451a7edc77f22813f5e3c590f89f6b1e1487d4f938f0240c2797c78d200539de3bf8ffe9a6b1dfc7eb40a780aa029a676c625201d330e0118f2e8ab744a42ad4c5380b241ca479c78b1f25239e3bf8fb48c7f189431f48e1879a33b246fc6b9206523763c28fda91b7188c85647b58f021ed246ac6ed18a5234e3c58e7691a31e2483c484d8f0a2132467c04f2205232e3118d349193016489848c7850a330a462c781119d22c63c190dc915b1e2483d400188f600021d7c785075d18d631086348c9f188c3274233807e08ca118c03f046110e60208438886f010421b443b808210ea05bc03b016d02ce01d80b2816b00ec05a40b9807602e20a1c04f028505060278140828b013c0a2413f809e04fa093c03d024d032602680c8819b013406640cb809a032a068c04d01a1033e02680ce849b0144126424f80a2093a125c051049504ae01e812a887b010421e425180a20942094c03d0251049601e812488af014c22b445980a6116222ac05308a9116e029845a8f631e043d846518c461942441c8e711611fb647987ec904f23cc41347d7918e1f5a436c8c710d920ee463883a9063231c41847f7918e1fda400c8c7100121d6463888290d7231c43a47d591aa1f52432c8d510d520e646a8838902f235440b480b91aa202a415c865105522264568888905322b441448b3919242ea451c8dd11b5211e46e884690df2374459485990b221ba449c8591125221642c888490ef216443b48439146210a41ec8a3107920ce45188328fa723843e9486991c221a2410c8e110411f4646f87d0906b237c41a46dd91a61b723f7c8d10db91fb646586dc8d43231435040718fde01c23f3c7ed00e11f963f380708fb71f9403840198fb600623ebc7d700311f663ec80188fab1f5400c47d38fa6006242bc85710ca23f482f489787ee05f41d686db0f020ebc34f86d70d32417c47a88e7112e17021d5c78507550ec63c283b0875b1e141d647978efe1e5a3cfc77f0f3d1e763bf879c9f4f1dfc7d345bd8f0616f22e0c7830b8116e63c185b88b771e0c2dd45bf8f0616fa31bc6210c6d18e6310863889771e2425d4e8f8a163a3a7d8c78d1f6143f614990fca16f1e2485b502b80ae40aa7ccc7871f313ee63c38fb8a0ef189483b40698f1601a2816c78d2059097e02c825e88db016c23647c38f121f0a3e0c7890f811efe3c487be8f8b1e243e24f8f8f123e3a2ecc78b0bb1175e3c585d6878f1e341e345dd8f1617722eac78b0ba9176e3c585da845718ac11544318c5210c2330c6270cc1055602b815481bb015406e46418c4a1902322c6250c89197e313865e8cbb189c32e465b8c4e196a32cc6270cb1090e0238242889f012422743bf8f1a0efa1e0c78d07810f0e3c683c2878b1e341e246438c4a190a323c6250c8d1ea63c387a88f4f1e1c3d347a58f0e1e923d1c7870f4540de3bf9036a1871e2c8614dff808e37fa867c78b219d41d602c90749d6b012475a47d18fa20062054c0eb1d0d029e06e80a701521ab2091c071024620243f350f388da18a421686fca1c71bf408f90d6a1c314a42958036a1af1a9435180af20cd0836106837ca15b1ad4328508380aa016417548418c4e0974420504b8e1e19f43b8504986360ff42c750378f061e0460050238e66189c33990e28f6b1adc39487b4a01f18ac35282430575276638889d899730c1465c4fdd8e521cac5f04fbf9b660b1c7744e71873a39c231fc70f1fba18fa7cfc7330e223da62d487749e6f1ae435a8aec9e5f00bc256912a8ef70a5c1eb81a905791de63bc86df0ef53c6625680d9015d3a7e0b581690ee93a3e25084f89cef1c4429086fc9ce30e6c0484e4d8e6a1a241cd87729bff01e401382429bd7393470c81dd1b3135ee28586c89a1b1c4488f4cb98a1e1b2264ec6870a1a1b0a472d0d711c9312e3bf8c4a98a71b942b78774940f1c1c35787998efe1e62427c62710811df614b82ba89771cbc3e0402190be00820cfced71bd20ccc78b402180420124416877d033e327425d86eb0c4e01fc03e82d312c224a44a98c530d5e1c1c1f389730f82102c10f8d7a897700843848c9d033e1bac3138049105a01fc03e877d07a212ec4a089450d5e281c4a787c10816087c65644bb80420f4464e819f0dd6189c024882d008e1df442787c11a1a28544ca83e719723404505862f097534361f78d0c909f067c35280470086327401083d105760bcc384877f009220b402283e518ea3304199841910ba239c472884f0f3221343578984993b067c1eb86a50c63010c02382be833f0084024882d0efa067c31887b305a6314e4fa877f12c224a44a986af0e0e1ae41e68c528c630124416873505a625844b986af0e0e1f0431883e5081637ac64e8d7a9bd71cd43df86730cb2139c3614d7b92a60f3400d807d00e60374494877f003e020412f87991b3e2394473885d1cee0b1c20e4d619f3e106a4d9c81f03051e6e3bf879a909b0a347df48418ce61cc432d419f864a00843bf8049105a1cd40cf87b3109a25044c2911313ea2102426c0210d5e1c243bf8043008e0f444fa8a070f32) (ReplayFast.packedGroup 6 0x4c2c3ed53178206049a98ac32105420f12989c4710846049497b8436849b192c1265311806a113c38d930f84761902986c00701694c2e4098835027e092c0ed930985860372983c6ab09b5210e0b980ef2189207643b881c85f31f9c42182f8a60b10dc981c8590ff14c0604585b49f0f02142da4eef9dde3e1a97fc13f0026092a97ec7fd0fe602ca8eac5f123a94bee36f86ed0aa94be62688554a5ef216440852f582ea16d2979c16125a54bc67fe92ef90b6106a976c1c105751fee04c87faa5d711dc3f4504f8e82054c827858ea5d31cfc12e865a8e331c643d4438384da00fc027815b205d0dee1c186ef06f54b9e0b081030ac6050a972c7470725150e2da87110e621bf2299c5330a861bf2971c80b0ffd046e08d86fca5c31cfc32d52df8206049296ec299006d4b6e1148242801b049c00680b2a5b34b2c118435f86d60d7c37e52d786e21bf296ad26b024908ce1118232a5a7041409252d1919e2054967c80902494b3600680b4a59720cc40752c1812a4b02964c12724f20502963c319006d4b1604a80cca54b4a943ff52c181964b043fe52c3821206140a0881710454b063f980b48f5f3e747fe87ae8db31be437583808da71b4c36c92bfa0be4af67e283aaa57712ac30285dca57309fc12152b78e6a0df295ac1fd256703ec80550c58092431200ad02f00e2206443b8143002a1152958cb5f079a2f82957c7270b2e159a956c68d20bd4aae36b83aaa5530d941b0865a869305bc1a483a2a54f026406552a5902e04fa951c29305d54a861328250a53f1cfc330529d8d720a34625529b99564a66648864b193d443e07882e1221e029a94bc8330fcd4a562f88610a52745dc3cd5291a1c2162a947c729210222e4465528d823e00da818c48520614a2e394908122e64a2645188f6a50f088c118528598e60cd465f52838e122c92940c5f70aa93f6684e8fd90c3149fe3c6831b1fd1499e18d9266a4fb096c330527b824e49e64048814a4ef1ae482f4d9183ba364293ac847067949ce1c3841aa42b0a7490a527184de40ba937c7010f3549b6059926b8fee2032934c30907960eb2933c3fb053a0f1a932c2f3083d497e817925e9117222c2d152638e461ec2930c17b0789497e44885a287b30f643d252238e6a488a92ec31b07f6484292dc72b0f61496612e8384a4af0fc49245255a22a02d2929c6b30f39494608a8154a49f1b5434b85b8a4230a74908916ca49b0c6c925515f8732457a925c29707ae0efa924c8fb11da491e84e87b10d1a49163668796a47f05f41f4923ea4870a3486c52418866164c900523f879a239a91ec31b0df9488e3899222a4771c8c82852398e3e1bf2917c89f113a439447d922e9f271ae47c952378e7a11ac32c52358d3e0ec2919c8f51f862372918c17d245f0fdc84e87b10d321b5c1d8522d87f248a2915c3cf109948a635c909ca2bf0c4c8af48d18e762342913c31d04bd48961f9828d11b9488e1cc8774a4430c4c1cc8350a43f0a4c15e521d85261ab290dc3ff24331cec3e0521784820d5a90ac3d52059481e1ea9206a42704e4810521183720f1a907c49b21b545a638e9168a0a31e5c82887b0a41b1a6c2dc520b878e06e41df51678e621982834c6b322cd3ece7d99068a41309043205207862a0f02902c8ab0f61480e34f85bca4031c7c09c8556a3ff05f41d8869f21b53f4638d8fd0a3fb1c243cd51fb8fda238a8fcc701229947de35582bca3eb401c1d651f383ce20ac44f51f18112087a8f7c71f027215528f6c71b090a113a8f5c5550aa61c6c22751e98d3e17028f3c51f0aa9479681c85bca3c711042a851e1818a04e40ec51df862a0d4a7e6c3d71f99477611c82952089476e1208646a3b31a443cb51d7832e3e5a8eac4a52365474e4518850a3a31ec47ec8616a39f15640ba848f0b69473614b83bea39712942f885daa3930c5437e51c787d24652694cd290a0947161c6833ca387227447d87b0a3831c8c38091b0a37f1abc3838796a37b17ec3d44ffb8b2e3fec8ac51bb852e40b28dcc2a1236f0a8c84451b588d613d28abc4a522ad46ce06284daa3633ecc2dc86910d2e1e5c82887aca35f0fc43d851ad8b2e185a8d5c8a7114a42c47ce91a98f2e469e34687aca34b3e742dc91a38d2e1eb28d0c89d0b75467e2c98748a33b14842a8519ba0a21e628ccc309079e46528cbc5eb0a42458c856844d092e16d40b88558a19b04e418b90cd0ab146563cc9193a1be0eb28c8c8ed0fbe185a8c7c7370912125c32c518d8a3e15428c5d0710b71462621b885900e1461e3818634a30b17dc26b51839d7e3adc2b18e1e8c7f1a0c31f444988923fb2466c8cd11e946061948636a2ff0e1c1a8517d913a1fba8bdc0a501b945e638885b10ee945de85888d8a2eb05dc2da51738e0619943a55171914622628b7c3d5078945b614e83bea2d7459c2de4ec99d923afc3a38e90a2d309041a85033a0663e328b3d0390f3d459625585210bde17528b1c5210bd611342a851618fa61ff28afc71306a545760a188130fb5456e38d8feca2b3178424d88b0a2af17ac8a9c5210ba945462f090f8a29f0c241d84ffb9ff6185a8a6c5e722971acc3cb51478b26185a881c7172205451681c879aa2831c04898c6b30bca43ec895d0390f2d448e2cb8f84a23f229c83885baa20717ec3d150fb8a2e)))) (q (q (ReplayFast.packedGroup 6 0x14423b864b0fce20f412753cd807e0574027848324e14f2e08293c982c2049489c85a0a78f15f408c8154a3e305d48f892f4a78b0a241408640a787147c2d487110aad0016435902f000a1152085c109021645f42df500181fe40029e0c09901914efe75788c906fd4ef60529066a7731a949dc53bb87324e3a65ac05700b21b62634cc67196a338419a8c68a7730afc63582bc9fdf1b8c7f753b7898203a405c53b5836e070c64353b38662057c09353b182b24ebe081813ea75b1bac37c838522524eae0a690d6a7431bac37c81f903e60e128a4d3a11a3611e46954cb19962452465f53a9802608c2943c335250d4e9e4068124a74b03b49d1c09d01b94ae604b80b298d7189431592b898cf4e8c635832f18cd4e8e1988333196d32c6137826919614e86240847d1a254e7e1119110a73b4e743f2400d901200329cec80902554e6e4068126a7330d2c9c750bd891242f29cbc087010a0e8a9cac08d011e0e8a9c9c0e1205d4e46312862705121a2c04683a2a71f1894315884a908b3ff4422538d8c5e326a98dc1690dd61bdc2c684e70b1534ce699874719d54b9624b868a81a7034c27c52d7871a2c32904c6250c560a0c12151798a2e16ea885c3050d913ad68818eb499db01f404380f901fe33b285ec6270c5215c42364d2f81f21b22692c2c705f113462688ce9891a113a640c30305121b12216c0450859216665f8c73066633a2038c07110b210f2501c8f51f860eb24b5c1f306fd258e0bb8091050a0a0415d49498dd61b8c24a910a90970a041214657992a323c1998c648c8b34946978563190115fe17e86c4885b044404f906686f306540c8803686e3183c7c743458e3a4822031c48b217901861d187431116050a02fc04f1b06014c0288db71b46018432a865700c6017c3b8931b0ee5017e6308c6300a2368c0298db700c2195c031865500be0d146dd83710a663fb21a2c0511b460d9c6d3806106e636cc876894880bf017c0288da306ce369c6308c6300a636dc030865700c619546e183591b420d146dd842d0e8e25ac1998d7d0a764b5a1a2c0511b46017c1ac8da118c2318c0298db700c2195c03186551b860dc437e85330a6a0d12031c0531b6e01446d180610caa370c32b805f18c63184373871b06ce0d646d38da100c636ec2998547068b36d49c78d7c80c3017c0288da300a636dc02b8c6318c20de41b883671b4e01842bb857f1f3e36ec38d8359068a36840318dc280c3369c0288da300a636dc8188db50c8a1c4438d83591b420d146e180630c5e36ec4b1854700c10d1613e83448c8b014c6db90311b4e01446d18c6321e6122424591791b7610b42c2cfed06b110b66e18db51b421914501434589161a2a031c71b0e22280c3a38db512d6153c030c3331af9017e0288da300a636dc6318c610e3e017c1b8857e80bf1c7c0288da300a636dc6318c6100c6017c0b4816b085a369c6dd86550e8e370a02fc06300be018438f80511b46014c6db805718c60de41b8836721e6369c32a8dc30e8e16d46dd406380be018438f80511b46014c6db805718c60dcc1bc83711b6643cc12e90ed0b09017e030871f064a01446d180531b6e002402f8c6318c21d0c1a28d7d024e2044449938d00a636dc02f80630aba15dc2d18dba868b1c7c9c6871f0afe0d147cf40618272014c6db848b1b8612246dd832500a2368c004805f00c235f4093880f10960d9c9728da6a17b09f485e4a038e8e18bc501538f866618bc4b1538d80ae0de41b883670ee619548794a1f895613e24a4c0511b46014c6db865504ba370c3a38585943e0fbc4a4457f8afe161437e442d811a11b4216837925ad4abe28b92ae954b1c243838aa4a7170c8415083bea713110c32344d981ee03fc26c53878eae1d8437e538581ea136a9c1c0ef22f5129e0d084a703424e041e344a78df6129a9c0c6ab05420a8c479537f8a2e17029bec3ff1f1d4cae99588d687b31c341ec517f8d5e19948bf537b8aae13542aa53799002209291cc51f24714dde39a837ea6eb1cac28b9370a0d343ec2f29068a6e7466c3d653718bc646c29b7c16702a94db637d85c30b9e3e541e3536b8e4e178c2cb93698f2e45dc3a4464f8c9e1d2422885930b0d4d9e2ff87c4894f177425884a6a6cb149c2c3536388d61cf42c353618e561eb29afc735247917d62fa8f98a6bb17b47cc523d8f1a48f29adcf9d21a54b1e14a8299258d3f3e38d8fcea6b31f243d253578c16054c2c45355a0be1a641d54417871a105a9a9c66d0d854d46944905ea69f1244227534d913a23b43ce534b82fa49a24d4c9a908314d263c4873b268f0c4c37e5345889a20b29a1c73f0df946de37d9315236e0f129a0c4a5095e113a8bfc8f911ee22d445186370e9608b48bf533f869a154a99ec241057142b62fb844d215a154c2ac84972677147c2da48839106236299cc175266f03f410f5335863204bc1a9468389ae13747f680f90d0a1a0c04852dd85820af411c92dca66714842f791eea66304e41a7532f8dda1dda996c13b06fd4cae7ce87aca65304e48af53278e120f3c3cc4f8b8c963e2a8e5c52723951d8e991816b02aa15bc1b78762a64b1a240108090a647045c08c87638ec61d6437e532183ba4b0298fc2cd04954c761998230a6371dbc3ad83670cb54c6608c81170df9201643b8804a617) (q (ReplayFast.packedGroup 6 0x29641f38a34a9df00cc0d254ed82360692a75c3e907da2ae290bc71d242d48562009214a9d306bc15f54e784720afaa72c1af06960b028ddc3d32375538e37685dc915f1ccc2c547ed8fda22baa70c7310cb545b61fd916c88d3016c2348036a9bf0c6c82a904929bb09ec12f54db82d6055292cc73f24b1536602b8055042d42ce85986ab0bb141de83b825ea9af0fc485a54d5853a10041e354d387e242728c5d3610a2e462c47a4d4d8d8e353432d54d182d20552a67c25d0e7e4ba41be8663070e1d2aa66c10f02a9532e17e86c50572198c11694c4a9930a6c12c822aa98f1a6482f54c58d5e1c1c31b506f8df60c6483785dca55b1c8c380885d10b642c47ce92ad0f31530ea5e83792983175c2ec852f096200daa5fc25b045552f629684af0ba952ee25294b9818a1372a5bc49b0bca47948df54b5847208aaa59c18b29630c547e648ad915a1b7c3d254af85260bf41748359057152464718699292152b60be909d0f621a6434b86d51f6952ae255901ca9530c6c1e2516b893617948b554a7a336417aa52d32721be48aa085c51d02154c9634393248d071c3c34154a38c4e42527d4c7811f5102b635380ac800711d400151ed8a3e47b2419c26d1065150e85e85428b4705842d153f188e24fc23f3c2690fcd42b638d90aca1e7016c87949a9879626a29c4c3dd271110f623c843ca90f120ca43546583ba5192a21c269288551160729444911b41d4446545b8e46516aa23c0e5288d4fa604c93e8a643038499046d38d2a1b4a8cbc71b232d00560ae8014a907120ca41547f891a51fa88ec0572239518e1f19462a7a3057c9e854a181ca4a9a9f1c47d27c54f4e0ae93d2a50f098c94348438512210a126c26904994c76136931ca2e71c948b9530385064c0aa44c2832911527e0ba93faa80f0594a0353ed89224fb293ec73f24f94b1607092c4a2c71c6c8b148db8e52236a467c159119d232e39488ca919309e4464405f809a017a1b8c40b06e1527639b87c4a3b71c748ed549b81b60bc27d4c6231f524202056c11b015a0692a3ac3ff1f9143de18c9474a1e3128c878818f0789105e38284168887031431284a51fae13743568191032a110c87b49a987ce26a49eb549985fa487aa4bc3e30f4d525687288ef0f3551ce3979472a927087410d8090a9233ff41d544498cfe11229c4c71d048241149c48299052a00dc18c812f06ad514625285f10bb150f63468693257d43fe14290fea6071244a1e443d81d2130421e93030171197e29d854f0df900562b181090285001639e865e8007014c2b18015000a000ca28548f809e05743f4548d84d218bc119548b8e1e1902a44c63d0485521e13a948582c61fa2a41c1630e8e1692005c04110ca1fa40058436a2f703c48bd54818d5613f2a3fc04901f2134c048947d8052113aa3dc80b25a540061439000a8f302b405586aca8ef1c6c3205475862e00da8f6d2fb0aaa154c8f6858c8347068c01b44c98d66126c2f284c8a23b059c88e54738f961efa8e4c78d239151c61e8838d140e45dc8b9546f9f9a4074a36c193031e419aa35c4a11d1e51a616d946781e2029aa32d3e702124a927c3c0891f0d19be33792e8a8c7492c37387a8a8c323f484e545f91d622d431c516d863645b2a2ec5270bfe1752a2dc70126e551662ed81f10ba94ebe08193aea5bf056496f52d98b060552967d2d9024d047696788728237047408d5457898a515604a9454a8870b34a21545581c202d2a29c31f023d0ab615686aca8a320640a1544f8446092aa26c42308e210daa25c493012151262448090a88f1314990544583c2032aa21c64b04a151063af87552631150e24481750ae2150a982c4c1260a4f82289c513089d50fe285844ea687125c9a145438a8611b29a1c17527b92236018825f063e4d0a2d1c5a3259e2232a1ec63d0d1550ee0bb93fca873108c22a5437891611b2a1ac4970b6950ce7f682428c771c7c31d54318dbe0dac1a9542d82ea50b2a17c10302b21574968542d81de50ae0fd821ea853040c0ac880b02494f8607493e0a84f03a42629425812e02d2a11c7390c121f12a10c2890121507e2f7941d8a42176aa0dc175283303bc10f541782ea087a960c0e1098e4b029d7c159275d505607092c0a4a307ac928541383e2087aa08c09501c2032aa07c1db043d503633e86c4a8174c640aa437786de0ddc37e53af824a201c40993ae89771f2c25d5409897e10daa03c10f04120552a02c36506b61bf2a01c2832021500629085d6a7ff249c4928090a7fb0a241d153fb892616d2975c05325d54fe600e802501214f7e00d80230121080e10193de801b1fcc00653f7898e02d29fac08501124cea214c429089d4b369668126a7e71ccc398846ca7e3014c2119188a7df0a2434540a38cb640c2050c0a101461ab29efc57527bd4fb631e844ea7d70b3406453e983ba0b1c06453e783ba4a9a3f5c03d0fd54f9601e816108fe1faa9f1c4230c96115a102c20522f54f8626080b4a7bf05ac92853dd808603d4048525588f20394260809524aa14129edc4e50d594f66238842308aa10dc4348872a7af0f2c1f3884ca16f1c043cc47198c1242da1efc3df0e310b6e16d86aca627041498953d5840649429e9c56302814f460828333024d18ee31d8358a79f05ac2ba81549067088c41982308fcf) (ReplayFast.packedGroup 6 0x4a449ab858b0156118437d82ed118e0dfab17c1750122122424984faa09f101c305904f0b1e526c232829f2a0d56d606d80fd01f656d2b16c46109f558ae28f85a90b15471638b86170b2617e4b0890bf0aaa2bfc1e48121238958a639787c4a73f098c9cf52ff902e20e497f5627812a03223d1c70d0f455896247804900aa03c487f412382c2041409156238f9e1b12b10c4a1297145f63c191590a2e45f2878c7d7104a060a200c29d03161002822c29707ae4114062844d047643c426e561f8e3e0d5ab0ec3d52c3704e48efc71f23bd586628586c2ac2f198c89fd4c5227e46fa99fcfcf089a4cfab04c1210ab14b1e1ee813923b6582490b8445258d585608187eaa67b0a4c17e83dd2679584e24d88b2ac230f8485f560fa2ee281a44bc3f7112d42ae3c690aaac1b1e2c85c5445813251129f4c0e327d1194e39486528f871ce43e141998d4a0662a5fc31d297d22b63e488ac90870154421530b80a24c2a8bfc70722fd01860ae8060a19b1b9c866560b8cc6199432c8c24ac130f7409c91db04820afc90b8445017a43dab03c3e31f31581633690baac07031417e82930576137c98186c6ac03220c8b955ff8e6e1962afec50b09e957ee141834e8d1f1a3c99355f9a0e222c2afbc66d0c8557d606d84fcabe7229c30a52c381324b0a964c103259157c614683aaa3270f348c9879aab9f1cf4ae755ef95ae29f4af6c0db2bd70a4c17e82eaabd34b7c6f455e7a27e1e5aaf2c2fd0d8d578e1e5833aabc3109c22752359f8641c491a52c383ba4b0aa5dc44d2975467e38d90bb089a198c8cf8550abbf17bca0055dd8bc6414291ad2350b81576e1129488abb3188435895d78f0a1ae414688b28cc3198442855d5891e1562a56c5ef00d1225e44b8fc529590ba614982fd05d1574e87288fd10aa227428b905f0d2e1702ae8c0db05d5573e2358590854b0a9435655cda46e2952ae5c29705795726a1e94a6ab8f12ac2ea55c5851a5712a71c6030956538cab455c58756437c3cf55c3a94a2902330c847067511a62348660aa730224a9c51fb8c4247ec8df55c188ca10c2108c05700aa084293ad27511d1483647488e3224a427c90655bf831a1762adec5df00d13fe64628ff926c156ee39f8658ab730fe482f55b786121c8c95fc3f50d720a3495f55b5a15253f635582eca44b05f43c2922529fa2144a8085c0ab6719b436255b19faa06b47e955af8d72516aad6c6fb2a0e12bc2ee55ab9f3a3ff49aa55a9832a12c42ee46538d6a194aad3c3f524ed21ce3e9887308a95696252945cab4717c4a5d5495879e5252ad0c30923f64c9a921c17d200e490aacfc1d303b2027c0d2559d87e65292acdc31b2b33065c7e655978e82149c0a986010b15541e18e9506ab2b3fbc3c58293217101a60c68068ab270fac7e054cb8526532aac8cf471e9e1d1c78b558f8d5612bc2588631006d17ce2f983deab1b1ce437e45d989561762ac5c22d0675176630285d880d3180403455898baa06e42ee5587832e3f4aac2c047008a0d5aac1c6030f894d9e39c9366a99b0594a66558187de49da7d4c6b51f5155fe33692369fef101c7fb557d82fa48bc2dd557b880e52baab7d56f15f60f445bc55798a161b1a34ec7810d3955de8e188c4aaeb065c933557384ee097a809d0b10f351b763c590128da72144369469d8d3a1b7489290e50da723dc9aa469d8d3a1b4aa87d50f16f60fbc558557187aa45b2a4ad495109955be1e683cb1665543e1f583e715c951aea358d7a8a57162c2c486f30dee14ac294805b2a1d55b625285f128b955ae3c49012aad3180c3df47c38c1a1f0aab3c79b212f425c20d55658e76558e20587c0a6970fa49a555618cda1b1aaafc3dd2ab55146303818d28a155761f483aeaa1f543c35654f18a1653c28aac50b22a9556e17e82932141556628584a12365555e2058f8eaaab102caa9c60d1f1d546608181592a31554630787c4aa9f0a5ca3a554d862604d41cb8352aa970f9c1e5838d2a934bc49eb554789fe13eaa4ec60f2939551639c8586aa8703bc0534405880a4162aa0c3e907ce28daa9fc31322d154f60a8852b023d067633692e883331bac18d83fd20d60674894819920cd54ee0b490caaa73021c34552078316481a837c6a30df90c5e18b906eaa6f2b7412e8bfaa2d30f748b45535a1ee1bf2389c7350e260e643bb486990d221fa21cc62f087154ce021804503a14cbe372932ea2df0c548b743b79d4a0edc74c55318902140a200c401078554be11682baaa5b1cc432c552b8dce1bbc3bb552980b2016c33055278d560aea265c49b099554960cb94b0aa4705ec9335115a22a140aa90c2250701547e112825eaa3b0ffc8dd551b88263a92a8cd27b027d545e0828126aa2b2df41a28afeaa271c943a55511955a48dc55a54ff8c4653fa3ecc83d0fb1532618e94c8aa1f0a7c14d8036aa1b12c425790f7006e08e41a852218e264882a85c40724b154261f3828d075d4f1629386fc8e3b0f7438e91db068a090490b9169278a124416080c12049541e18f8036aa0b16fc34f83ae882f0f2c20b55038e7e09741c055018d364492a7fc72d224952d618b94b4a9fb1e1444c889f224a439434e83b0a9f705f47da54b5852a52d2a7cc6ab057d53de0238043058153d60d2811103b153ce2048f8ea9e3128426d54eba9d6))) (q (ReplayFast.packedGroup 6 0x4c9cb414c4b98964d5436892bca6ab417c3668c4a97ab42043958bd51815035e06b9672a4570c249aa40d790aa23b48078b77079a5a045038c052d0a2b8499e8b3106120eac1f283e907d60ba487e8a891826035c9155685a01e2ddc1e688ed140e301442a89f313e24f5c1f395f116621b449c487990d662eb2b40d00f16ee0a3457083cd11da5a04b41cb31267a281c6025681a01e2ddc34988ed264d59fe2f2879eacfb227447d889f21ca571a915c9f113e60964149871b0c4a1cec3c490890dfa0c7c84a4661861248ac1e787090cc159ee19082a1078d59e62228558a337466c84e87b121a61ae43958c0b15c22f5684d8bd4acef427c7ce85bd0b761a5c36a905ea9a71ca49b950458e5646c2807d673201e301414b89f313e24174544831b07ae45b4aa783c515c2304c0bd86b92b322faca6988ab20c2177c8228baca01f0f5cb3b8b312a9e304c8b68ae11fe230441e88a0711c63e7476942cf859e403ab3bc9f313e259d6a588193031e419c1e991bb062a1c7c3c6961d02720d5c11c90892809470e8e185bcace73fc460853c58f164f1242bc6db0daa0fd442b9078ace31b6c36a86cf079a59be1f59491a87a5724a488798acdb437caf84e179d46365c0f18e16abfb1284afe566b80a24e7ab34c51702fa1702b33d0df140d41ee393907a8c9f1c943275665aa061032b31c61911ca46fab30c3f51469597e1e48a06acbb0f341f588c2acb70f341f594a6acb3196cb118b7d848a2df2adcc6b92b71469684f91a4acaf0974174446588ca13d2b2ac17d03cd166e2cd84570ad5594e9748aceac9f1c8c8d756458e46590e1f587b0ac673e74ae3c3eb25553b4e35c83ef21390aa628586c31af6198c1548ed30c694cb61fa909ca36b573c23591b524fa05448435249913a4922955d09d0f621a6495552ad914a185a94ec08d043d3b4e219915493bf277c769527b8206056493d5291906221228eed56917d547463ef861897130f3494e4b8791da48fa5c2c4650b212df6179904c936726cc4034b7585d20bf412a86c50d9212543454b6ba55a106a5afd32d03c92d46388877495ff1c3c39790e894ab0fc48e8498b89ea209e244846c8bab12ac30185d48c731ccc3bb45f59312262c2fa8ff1170e1c24b1945f5a52218e44138b6b14aa2d448ab85f50e222e143918727171217fc5af45f5904e2dac52a8b510bea568a52ac63916ea209c5b585ef0bce453447787e114aa1c8438f871115fe2e141e8838d0e46106c5c483e52c861f1231cc82716d617bc29086390e362df4b2795c68c7318e45a88b75104e2dac2f78ff1170e179c8a68a5594aa47740d381b11d3204e4b2251dd904e2dac55ac5210956176a52ac8ed0fbe2dd44138b6b0bde14848a385548c73209c5b591572ca611345be964f252217d62fa844d16fa262c4138b6b218626242208379088e10cc0c8819520ce455c2f785210f16595457f93330272433481386fd0c72281c1e491dc8c732d7c3578ab514aa23ac47188b51f3a18e4a6b822d17120d543979174acab11345be882716d62dd41e88a0711da1f7c30d84ff23a917d62268b7d1316209c5b590c3131211041bc84330bde14842c993330aaa2bfc0d781b10bea2e1c35783d1140e23ac45a8639045a0a5415f564f956a29545ba882716d61c7c388871715fe2e145c3838d07a21abcb2790b7171223a42ff88a32c722d7ab29c8272b462daab21c8270c062daa8e2c4412b45209e55a8a552c9a2d444138b892c862e1439191c5170e41848d756518aa206fc2ab51c596ea209c5c49643170a59345a885e1156a29541f89263281a23dc47a91ad108e41c45af91510a3e1b3c36d91c4a2571acc2f086d50d9a44ac8a85643904e2e245ba964d16a22ad452a83f12b162e1cadac7cd1f79562e2f0906124921ec444e86d522a1503645388a520e23e748a886d50f61209ea0688270f962e12413d64d16a22dd441395b5114d209e55a8a5516ea59345a885e1281a590c8ac8b5f0e72454436d86cf0a2a1e244c4898b0c2e18642c984ff0c12508c3e4858b07ca2e1c09d91f911d2238c423882703d2031c27c86ab0d460dcc1b781512472421c57f822b071a0f44ac55643913a23b48fc87c9170d50365ba964d16a21784a068b850e323fec5af540dac9a2d444c589890e221cbc8748b7d2c863ef45c350e98cfa5034825863f0d8643a43b956438e0e44c4b2154eda8f253b2b27c3f11ac2498ab26c5f72ab1592e93592deac93165c7c15647826e154ab22c3d115fd508624a9420ac871c645af5641871a1c143a5563f8c2a1144aa3563d8f923ef2b1dc60f20e558e62cb8fa2aa2b1cd43bb4ab59fe22e1cb1c8b752c762d443598ab511c646fc3cb91f916fa1c245c2867d2a292ad6b1d8b5116ea2ad45af909f22b23f9c5b5563b970e2dd41b88b89156a2d7cb1b8b6b26ea1c243838aff1fa22df2b1ccb750bce178c5a88b6b2c6f06348615635831a4aeab19c70715fe4b1c5be56318bee467a8c2c4a1089a142c8c2504f8bc646fa55ac60b1312262c1b8874102a62e2410b8ab516ea413c5a8851f0b1616a45c287232b0223d4adad0b123f24a42827c37102a61d0430585f71faa2dac28f858b0b522dd482785e325233fc45c3504f9f123fde7f887ce842f054c3a0860b01b6101c7fb82172b6a413c12c82552c5e) (q (ReplayFast.packedGroup 6 0x4cd430fc1bb034e435a12ac625183e189c6128665184e198c35283250c3e09541c3938f073a0ae451182f32d4643ac0cc969f171d095637186eb0eee09541928c6b18d25a84b51d6a3171e0f2c64b56a1864a33be0dd93b884ab288c51286eb0d4a1be436384932cce05d4b4680fd0122087c12a819915e62e3c1f383cb19de3abc81fd5f50701187e3128c1f0e160c943138c250cca309c37186631446289437586a30df2187c315903f0eee5a84b558c6b04860d643638087011651bc1c08b8f2bea0c24b5685f70bde2f0c60a8c010b522f9c8bec72d22f95ab660a8a23144a5a3c6528c010bc2142c5e156ab982a5a845118a252d46082406281cd038232945e1968f2d07178460042098dd61a9437c82bb2d520bf41818381081a5a0c0a6820921ad5a8619286eb0df218941be83592d425aa635282bb05fa5a9e1819074ad430c9431286f90dd60df41ac81c70382195a81fc625183e189c6128665184e1b8c37b876d2d4640fcb5056a5839a1552b51ca23144a5962b50c325271e0e1c3528b8f05760bccb4fc2fd13522bcab4ec5df0bc65a3c5fb5137ad3a178c89b569d97de179c5d352bd8d464af2b47c62b0c525a3aaf3d5e70c695a6ea3785f4ad33121427a569781da0242b4ac48b09e95a4e13e9074ad231bac37b86f90de21b8c0fa81ef21c5597eb2f82b8ad1f0de4867568d82ea03bc4b5c6eb0df2087c0fc896aad1706c409881c721ad5a2610090d6ad0f0ae4675c1c7057531d637c86e306aa18943138d3f198233ac63a833316815a16a37840cad071bac37c86270c56097c1be89f308194efe37586a50df2189c31593bead031bac37c82e105be0df2b39c6f90dc60f741a986a5057a06ecb33cc97192a105464956598d461be4a3755f583ea087a9dfd3bf0db157ce37b86e32ba7123c2aa556b86c20baaaa3c0bd20cd4ef608a93bc84ab1a9412a82ea9833189460c50af892a304a5a0cb45167619945a0506ba09241aa60cc51f0e3649fa329c58d08a2194a45cc4931831194e86988b90ca5403e28f900ea09301fc022804920920ff4857827b29664f0c1d1506b87fa1d0418d9129031653548355275a4ea1e7aa9ac5a90ee1537e1e6879c9fd3541c7f454518a2e4702881c6870d120242039c073130541063318fec80e751444c9807300ee01ec2c9953512fe16d488189790f9a016c02b8e411eee41042b2898122a2178484f88a529bd440e03d80772a6a16d4a2889930f9a440aa9ac07300b6015ca63c51f298d537e02d80552a8e1852a63c7410b215146a28898100e6016c02a94c1895613f2a28d45112f201cc02d8055094213f29adc07700f651cc9ad85b4a8a301cc02d805509f6164c27f8cf2a6b71ce428f919a99e7178ca0195f280e7260c7f8899326b62604864897900b200940118073004e418467988e3213e43ec4bf86090ae611a44cb9449a1a617d2679c6b30bc647e454491bf0f3a263c37f8cf3130d500e83890b122a21b3c544535b9fe2264c03b807b0b2617f425586030b6a265c864898300b6016402a89790bce13dc27f8615109e22949ad85f4a713087c6f550c980b6015425090c899e719f46798640a0071c9480152358e6e54a2854c4e30d850c5e85483172be9066ea5e819b29814776339952ca38f011ca01506b82a6182c1fe906b2cf60a8ca6f90e12b9d466e02b805b0b2141be3a0831d0df9403e388927e989712742e04c118e6a234a605c5631c813016262941497d7016ca244bd58bde3f525d6c60329e52dde14b83d728e92cc62fb81d895c31ae46254a898bca452a4f9c37d04020e024f8c7092261175629085ef0ba9177628b95d3246a0ec447a94c68887420445c88da862f121c23640d781ae2fac3c589f313e23fc460883170be217743578443180917764f889f301ae2fac18b85f115c23f940ca819120ce3fc46088bd528a22a2480785dd16ed2b8606b852117d517768cd956b16625674570431781ae2fac290900f16ee3fc4608831716620f3c3848309175a1acc5ea80d717d612ac30185dd2c6a05ec8e38a88862f0c5c4f889f301ae2fac0c8819520ce1c7c7f88c1118162f5218bc0d717d6148406b8beb062e12bc9c4431781ae2fac8ee8ff118222f5418b87b713e227cc83793898bde176a837c71f0f161a8c2589534862f3fc46088bd50e7627c44f980d717d60c5c38f85210f1641bc2ee51dd81ae2fac9c480d717d617bc5ea80d717d6175437691dcab4704ec0f45389a082304206bc0d72ce54d56292908909464af605f84dc81af035c544837117a9035e8078b7707d205f45ea80d7175a0f348cd8b3106121c248ca86af230a301206bc5e50936035c44e900f16ee0dc486d8a88a3370f740ed92bd17d6466caad8ae0a57b568c8ea848d0be20f7406281392666076497a85ab266d466e38f83dd237a30444f889f3271230148078b77051a05f41e696672ab9304e31386250d15132e35985e50995302e290934897ab27cc4f88bd50d661abc5d68c0518164e245984c0ba01e2ddc5ea86930d1a304c1e683eb2ce21abc602878f06121c2434e83ab0e421ca44298c0b206a0674336965915c12f568078b77079a304c8078b7707d6304c5ea86b518161ae4570819d180a1c1c8cd4bd59826403c5bb8c4b051a2b8495e88e318263e745ea905ea57b403c5bb828d15c2) (ReplayFast.packedGroup 6 0x1a9415d4c69acce319e3528cea983b09f412f48c98dee1a9437c862b0c520aec0e380bd036a4a32289c20902ca32ac35e8cac847b125c60942098c4e18ac11e8c1d047a5a2405d8cb50dd61a8c35286f906fa07d41048513081a18c4a37451385fa08f2104d68903ea32d40e081ab1f5a103442f8208847b02ec352823d05710956175840c847b02ec63a4233810e022c10f40bb817608cc63592092c4508ce0238cb50dd61a8c37c96732d1209fc17e907506fa144c0a9968481771bac37182330eee482405d83dd0dc6553205dc6eb0dc608cc3ba87770d7a1a1c9048047196a1be41ee8353025e02ea119c233008e32d411e86c718d60ac4634423d808e32d437586e30d0e1a243b4910b0d92024474f9688846708f46768232847b1bac37187770d761dd2119c16519561aec65641658dd6189c371866304aa08cc0b287770ee6164c11e88c909fe1b046338ce1181e33b464a8c93082a281c47687df0c3533b60238493196a1bac37c80fd02ea024413b8ce5a07e0df2670c6e30cc61bac3bb8047196a4efc24986eb0df21894315824306b233b4045837d0702306cafa9298996f0f741a94c678dd6198c11986e302ca23243b986c10d4a5a1c63386eb0cc608cc37181650ee6232436086a5057231d635292ec98cf1bac37186630466059411e877718ce14f49c64c678dd6198c11986e302ca1ddc46484930ee61b0435286250c520aec4f984d389a6113a4f9c6f70dc61562464c23d02ca1bac371866304661ddc65a86a30c4a18a4363968902d6232461189f30092113c29e84db01ee0c0c0484c23808e09fc88349f38cc61b1c313862b13e6307613c82fd04bd27ceb4486eb0df20df44f9938c9837189c314857708d927ce07d95f491931bac33182330dc605942d887768a27189c31588c92d1232d437586f90dc631ac15882b306a6043ca66940713e6435a11ec1650dd61b8c33182330eee16c4119862502ca1bac37186630eee08f4363968902d60c0c289423d84aa08cc65a862502ca1bac37186631812306c50587770b2613fc11e819917060f3430e88a721621e74359850b176d306e3128a0b2d3908f627f862502ca1bac37186630466302450587770b2632d412a823d0e122cec63483c90c36229c858850b176e2d063598a158bce1e7211ec6eb0cc61b8c3bb8625181216cc27f850f2212087c31386251836164c653861b217a229c64f90b10c9645346488bb704ee0314b5441658cc6588c0b282552d3e08f431281650466282c60e8cb50d461be450a874719c20ac4a378c66942b18943138ce519ea0e341588c6707a62d0211ec62502ca198c119968902d60c0c11e8513860a442211ec4930f9e1b0a0b2c5130606189c50a8c230cc608cc11e851304aa32d4b448cb70f9e1b0c63a8d3301fe0594a254cb78c4e08f435186f9056232dc1e6969a996f1f3c67e4a158466144c37c86e3142a31ac1588f9a942b2854313825504661be431286e320b60d4465b83d11681416e11985130c4e08f463382330c4e08f465a9658942b08cc65a8a150c4e08f4b2c4a15845a095411985130cca189cb44823d196a2e341e68a1518cf32d437586f905fa0c0c15a907504120df250ac22d0c4e08f435286f90c4a1b8c1a88ce11682319c0879547057d08f650a8665143902ee833862925ba02ec11e45138cc6588a119c66304661b143e7866304661b143b683992776095497c86c70dee1b8cb2f88e31ffa416c28996a1008a155a289c0490a25597e352965ead4308cc1cc93bb11c63ff4b50905b8d4a25d4841895127ae416c4cb56a1ad42198c11986c50eda1b1c73880f901e61bdc37185570aa206cc09890d6ad47177cb479136ad43198c119850d0d8d4be633182330d8a1b1c12a86251416283497c83990eda5a84289c6250c5212342898e70ad43189459d870907a20e1c37b86a50df21b8c2ab85510242177c0d9879b11d223bc42387e1067a0c245c183c726370f9420d52f98cc6588c119c23304aa5a8498d86272d1a198c36180ff050a4be4b518cfca5f303fc14286f70c4a18a437182b1069233043178d1d0092123422790ff25f15a8e33186c30dee1be431286270dc60f241e88b41072e56140488493091a480298dc6632d421b0c14286250c4e18ac60d931b1a4e192c669857f04bd4c6e3128a0d141603fc14286eb0df21bc431386e3090e442487f931b21e55a8611987cead3f18945068a0b0d461be41e6946f17055a3650b8665144108ce179838704aa1bdc3718399117e08cc0248045004223c63b68556917f1bac37c862512ea283489483d107ca19ae4788a0684670e649dd86630e860a1417983870c4a5a34044846f05fa41d4658969f16762bac33589a9117e2e0c80681992016323c1198c90ad3f09541cc83870d461be4357870728de4436179969f160a0f44886569f85e60f34886d10d0f315a361828e70a20b4f5c57249498d86252407f8e7084ab198c37586250c4e1b8c60f8a25144630943328c2704aa1b0c3628e4d0ee6252407f9104ad131bac37c86270c560dfc46486d884ab198c3128c1f0c4e30943328c2704aa2d1c5128a23277f0f74634538da71a323a634c71307321b8c37586f90c4e18ac1a9835102e231a413f82b305fa4efc182825f021e02441be85ad280e5a24a664c698df21b8c1a996672d1a))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c1b08c7b1a024ec40ef8c9b1912308e0d68558906f0a243b790ae88a718943138d1308fe452468a876f27dd09460f9821e80db332c41b86eb08a60d8c03687c51a3a094468d82691846092c1118cbb27763fbc3e74cfd81d21f92611cd010dd61f141f780ba84a3347435186250c4e1dac35d969527dd01b61b18d01106e1bdc37c86f10c4a189c3148c2300da058464d8d150a8607dc9e78d110056094468d876f092e4fba128d4430c96315c12880ef2611308e1b18d01106e00f467e8c231a3623c44248d33044632ec023938f068e46ec6788d3118ae038c0708d2a9a63015c31393bd19120e9c69885f49a674c7c1278c571a63192c2798d109847308c1b18d0102d2015c0288837051234c465d8223263e092c62b82c3058a082c06e8cd9003602749ef8c3d08de34cc3f24d318512011c9dd8091215e11bc68987e501d203ac695cc3d0566336267ec26504d2336467e8d1a984705a402b80891a56098c1328cbb18463362695c0df01120d8c6808051106e189431387e511e2346c9f793bb0ede32ec68a822308fe4c7c68980f318ad114e6658051106e205401e86eb0df21bc431386e318f6056408193b1028615746988cd904ca34fc69c808901be34ac87987e518ae34441638453254134fe0ac81030286157437586f90de2189c371808d02ee43cc68a92e71a2134ae37586f90de2189c371808901be03cc8798d2b0fc934e60ed821f193534c60ed92b319353396142836120ea0d9c16f8d0118f6315c0f193b09093014413487e4872701440278ccb06ce31ea197c0fb070e09141978cfd1a361d1c68a81750dd61be4672432f909232ec1118267065e0e4c94882309093099c02882b318d630f41928393109234c468e4d3381d203846898c5700aa4002698c03b0d7a1b04689914901d240ba697c0cf25fe1ffa695cd1308e63442478c46f11e211dc693cc1b1a21342637c86e305620d4c635432f864a31ac65d8333065d33f635e8d1c865f0cbc63681bd19e133ee0e08cf099f30624833461f808a187a67ac0452d15338663c81dd18a1334e022862b0c520294088803699a305f42f191f49983585c36344d18c4a18a426848bf917e34fa634c6af0e0e517c8df48f188fa120c68a48bf99a6192c6934859898e3ffa25ecd3f1a3a18bc6604357840e0f12104c1f92015059624b8287182502ee7f780ba825f30f42628d1281ef0e344d440bb81ee1f3c05d81651a7d02ee07b80bb0512189c312868b092e32fc67a939081ef04bc512820901760d5c3b5885901ee34ba1abc12f01760e645a3839d07364eec10481650dee18943718357250a33e415a86c70d8a51fc4784357825e02ec1cc8b47144a08240b2842d038e1a9437c8cf9078a0d261e58b8e825f082405d81650d4a1be41ab812f073206bc1a484bd117e31a415a8cf9078a320e1e883cd160922fe03d80430a225a8c0e48d38897b0e6c0b786f70c4a1b8c0e484bd0d8e1b14a3f876d0aa112f61cc8043070e0bcc07b88bf1ce10d2605d816504120d5c097839b02de010c37b86250c521b8c343876f03921544a3f844f18d203dc8649102825f1894313834905124e44345807b025d0d2667d816f0d4a1be41a483a319f20f340978997035e0f12097c043017a04bc8334357841202ec25e8c83197e0d5c6708cd119f70a14b114ce18dee1b8c24796a499a302ec25e8c83197e0d5c1e4820900860e1c37586f70df2189431486e3089e4decb11817705e603dc87f91090cd60f948944cbf8c4a189c1448cfa990712f410480bb0dee189431486e307360e74a3f8c69056a0d5c248876f18e74dec2274c698d8e1dac36444bd897a0d5c10486f70dc607342ac43578412010c05d81650df21b8c67c83d1079a31a41cc83570566588a634c6a30df22c144ba946e91931bdc3718556897b02ec14486f70c4a189c37188c901761bdc37184bc841302ec3138209197e33441ca8ce1069631a49818c8298d331cc05d8209197e33446708347045a0e1c0b2862719f20f34b4f85f518d22e32641c6f70c4a189c37188c991921a2a639c0bb041232fc6688ce1068e52641a5832502ca189c5c78af307ce31cc9818cfc98e731cc6848363081a320c0ed951899fb082405d8cbf19a233841a386a5057a0e5c5128c2306961bdc37188c899f712443454cf58dee4802670c209197e334435283dd057d334605d81650dd61a9437c938f27220afc15d96a9050a432c17e834902d231cc1c28c83081a076c9d74cbf817608249dd839919c20e1c35282bb05e60bf46688cbf171e2bcc4d48b4699a302ec35188590d7e33ea65fc20901760e6435293bb02ca0afc15d82f32d520e1c62388bf197e32c44a4876d0d8234c46688161195606f46394cd182ca34c4695847f01d23344028803b01760e1cb358fff0e121acc886494980422522676d137182933861828c7498d35804a6248c9892e155a42cc39d0ed64c92289c0fd0d9108261eb8209017605cc352904721d60af2104c6f90d4a0f1405d816519560afc3128627008e4eeca36807b27dd051e1a382bc8177082428980bb2cce32d437c86e318d20d546708043039a5a3c6528147168e2cb406285e51629051e0b280bb0412144cb338cad196a31a467080430c5618a442c88c9018202f401b814722061f3a675c72528e1338605d851318eb) (ReplayFast.packedGroup 6 0x30bc04c8cdb1876019c06587ff1016205c6218c2d00ae435c463810f1872057c6154c3b89a603f40248cf105865a9c61a864b059a30ec6628c2f19b6031c37586f70df21bc431386e3188a07f448d90eb02da438a624c4510d4631240f884fc99e3134c0638049185e336c04c80d10ffe202c40b8c43185a015c86b8101021e04946154cdb81fa07840ee8c3b185a33160b395f49893134407e8cd2819f033c07080e319b6134c35f8c36819f18943148491089e12cc62487f50ffe515466d84d101fa134c35f8c37198a0334067809903b630bc669c6f70dc6087c0d38ccf82ea1552662c2c3058e5a4c61a4c498c4a18a4248844f096633140ed941519a6134c35d8c4898874b7c0848c2b27a6310a662c6a5199e331404a809919b6134c61781ab0579331666286250c52124422784b30dd6189c06687fd0fe602d466d80fd0d76402c10f808b13b21a2a621c5451885336e31286290922113c669cc4109aa331a667c6250c52124422786a30d7e334c8d94cc58c4a18a4248844f198a334c663c6a323653316161969309a61afc662803b186a0b1c61b4cc599b603f41619693009a33146728cc704e2338ca0b8cce99cb03f48054cdb81fa013416386bf19b6402c66b4cdb84ce338ca0b8cda99c711d4a424ce18c4a18a4650848d09a2134c2278c31096600ec04a80e1016a1fd43f89117019a0b0c670969319220b1c35f8c9299c3202c0268cab08ee3384651854518ca4b7c63c8ce3192a057c13a87e899c70d9c64882cd06c63262670c4771072013437b86e30b26521c2aa8c952732323c137948f18f20d8c1b38c992886324266cc451018e1a8c27f84f699a7189431484910bee113a665c0c70bee326a65dd1b3196f1bdc31286290dc6574c2274c9b8d46189431484db089e01ecaf9861f8262187a644c6af0e0e230a3fdc0e5018e1a8c313903109f2140c2c1887d19c21fea269c6250c5212342694c7b8e0e1abcaf34c6d82ce494262bc6f70c4a18a4371849118e530f635184f89847122460d46d9974a2d540be8a6688a7015c02d858c865f276c4f785e314250c5e37b86e30aa108160b893fa83ff1a8ca5c4009801231b409c81ff277206f464d41ff801231b40dd8c9a825f04e49dc406d80aa334a004c00900da338c090827104da33646848cba801304bc689806d19c6057c0048c7b0206081461e8317024e07fc075968919b10c5e0368ce306660cc465d82b719e108160048c7b020604bc689806d19c6057c31280e903fe049c192833319760d6436c41ff8206013c689806d19c6057c01e86270c52201c4068813205e11bc2398d1108da15740a14009825e344c0368ce302be00f41028317101a0cbc0048c57009a1f9480681ff19760ccc9d4812683ff04bc689832f007a08140368ce302be002462b804d0fca1fcc18b880d00ae048437c862b0c521b8c02381ff064a0d4c0938101020a00dc644809f187a3404a2a41ff80da04846848cd9009a338c0af803d0c4a0d646928cca801304bc689832f062e2034102805700da338c0af803d0c4a07fc66c80091976011c9de8c89020a049c192833106b248246788ccb1a360adc4248c3d0fe633ea004c317101a04bc689832f040a01b4671815f007a0ccc0938009002644420ffc06d19c604846848cbb27a232240ff968122f50cbe0368ce302be037c07580e501d2336462b8c3d19360cbc04e81f319960b7c06e4317825e344c418831701d603942298cd918ae332c4a4c27911e30b7c83a4317807a04bc689820500da338c0af902f009a315c0298d1109e63462102c46f08fe11cc6938d14825f01b409086f90dc632dc64d806d19c6057c35186270c5618a407e812f065e332c13c968904be059c10f81f702a60c5a097c12f191204140368ce302be0814093880d0fee33644788cfb187923c666c806d19c6070420a8cf0840b04bc644806d19c608140af8121007a1bac37b86f90de218943718333066232ec67880471a1248246ff8359056e336468d8ccb187a039c02892b90fea1fa497588f11a2213a4871412f825e326a102c27504e2346c35f8cd880db326c036812f82421bdc3718c2282530b84102406d825e01b43f98c8919ca30f467d8cd902521afc4a48d1a825301b46448105101204a24a4c06d0fe632246728c3d19f6252466c4cfb81ce4ae24a4cc9b064a198c09781731912339461e806d0fe6432c95c80e118ae01547f786c1129133966448c9b19ca33ec082806d1012049c1928335271e32ea672c173025e03e4021806d201a05840ac8d1518f6124c80b911d19960a046728cba825f04bc64d4393898a02e2097c06d201a0e4c66584530fe6048437b86e3025e30f40e18558825f02c495c80b9191204bc0d68d169a3b02540594d01825e06e468b4ce583824a1c67844539a2603ac0748cd9187a326c0e082b319e24a1c65d439388a6344c13d9075072603ac0728cd905be315a229c46f08a50e4e680836718f6056413d907506c20e4c01e86a5205e206467293b11a7e0bb40ed94191935340613d907505860d84680836718f6347440c88011a56336416f8c5703c6033a695c3611a0218941358cbb06b20d1c2088cf09a3b0d841b38c7b04f641d43528ce519b20bb413582731a32326c65d8d1b01de13cc0238d1120364b9c68a406d82421bdc371881500da)) (q (ReplayFast.packedGroup 6 0x1b8c628800d00da1af4076809d09a220dc2aa40ed8ed632fa04ec0091086033c628806d18ca32540af8ca1007a1894314800d0922113c2598c9301d609c404e8c130ed2328c62b847f186203b46479209064a04b464880510fca1fcc40492cc825b3254649969305ce104c64c40ed8d4a54ba04ecc95194231940af86290c4a1244227805500921a8c315827d05063244647865701da328c29e84db013a00dc08081271066203a076c051192603ac632803d08fe4e7a036c6250c520034248844f00aa0124351862b0a8a152c651806d1942136c23f80ed013a00dc080810f025a04cc63c90c524120574130827d050e323c6488c93007e088c075930a80db1aec006cc7119560034647826f007e015402486a519421204036854519460d1c64980eb0a12523c63c810f20ce027415d450981d615146518055009222042a58ca50c2604c42849067098a0274618434780da328402a80490c5618a41a380e91862027401b810f2d1201b402a86290c560124650834701d230c404e8037021e31e42a28ca30a963294309894901e21bac37b8627050a40942428c9f253616342b18bd289ab0fac2fa4347801a323c4a48c91044603c40368545194632ac650848104de00fc02a80490c5618a41a38c31013a00dc080810f18f205749854347992201442a28ca3195632842408c8f04de00fc1a3902f1122135464a854b2906184c65244d59956323c648803f068e088c1429025090a1f9c64f43478a8a328c0b18c95050a4094242929b088e151465186270a9632942628613175501b66558ca1090231940368c3101d20d1c26a815f02c23254b128ca289ab003464789491922088c0288cab04de00fc02487e5101213549698c8689ab252464880f100aa18ac31480a5277a00dc63c810126150d1e036800d18e901b6632806d02be058464a8ca32c4a1b1a036c0550c5218ac024809d006e04046328ca119560034647826f00da03ac64989491922088c9678c65191e0cd415a8c9680db32ac0068c8f04de3284240806d00aa18a43158049013a00dc08087eb18c9048e37b86e30aa901b637b86250c521b8c029804f193e31e42428c1b18e50036638800d00da3424363406d824631c403686c705660ac40ea4123801a31c4363854b1a1100366558c7119421204312862905024e3c9cc8325068e319401e8c7d19460584645800d09aa0acc2278c93090a4ed40758273193e014c091400d807a12043528c31057a03a4006884911e23242645c6a3197531f602a80490d461894314848f0a7a05dc227969709b531c62758ca69087033c4218cac869b0d34904483789a6123435f8c311926039c3128629089e12cc2a2883718ca32540af80b90fea202c09583252412195a630c44f187f1a8c07e938492d718ac3148055013a31f2421c00900921bac35186f70d4a189c3718843091e14f40ba8eb512d630fc07e84d318c216a43b99031043e5164197896298c330fc07e8175293e087c63086eb0dee07ec0f984e90b2130fe247853d0a8a32dc02486a309b630fc6384c7fa06213d263ecc6f006d31c635186f70df218ac31492f518c2015404e80370352047c60d857509e931be37b86f903e607b408f4c5580aa1bdc37c821f0ff607cc08f4c3f8a7a151465b86a309b603d40ba86270b5231524b5c96b187d315681884f7285613d24b5c6bf09a61a94313896b26060aea4b5c837091e03f475a8175196a4c92421c00918aa317c4b5884318c125ae31284910dee1b8c268855502da03f437586270eea1a2c03c896b0c3d317e2488c4498ab31543614c458d461bdc31286290dc6113c94085f71889315662a800898b707cca664c55891a1894314943e865f189c02a805918b2317c62d8c550c960cba623c5ef219d31160dd84da987f1894314848f089e14f46634c3b82b24b223fdcc45043d10b60de812e819f00240678c3b193e10b42738ca6885b18943148485089e12cc313903100b6031c35186f70dc6328427c90bd0b06328c63c847f187e13549bd8ca5085a184c3fd8c86987f12cc3518c3109b651542a587f52852319261dc0090c4a18a461d848d09a6113c2598c47187e50540ed80fd18de31f40b3821e98df51543fa880b26424b7c64581a718dd311e24684d301fa13440638049188e312602d86eb0dee1be437886e321ae04c42aa8c1b21c5311e02d8cd3188b061c67c4c3b8012031c1268c3b0386031465b4c3b818e310c6378c3b01ca18943148c3f012a332c2278cb7091e348c0b081ad191649b49694c438d461bdc31286290dc6121427c844f217a4a0261dc0c70d461bdc31286270c521b8c6908485206213e422790bd0b0612cc63f824d18e24dec96f8c41101a1fdca2a40cf801233640678ce0849b06ec0df8c9a819f033c12686a308a2031c27b424d8dee189431486e3091a134407e844f09660934a0a81db1876505c2aa4c3b849a1894314848d089e12cca0a81db186f03f4616c16d043d0936269804d188e11dc61d8c3701c609cc1268c2d02ce07ac99b4c2d89a630b40d38c2b10070564b0a424d81c612342698049185e093461681dd27ce1ffc405881718850936617809904e6038c23b80fd009a031c02b911d02ce435c080810f18561fac0af8c39202e0a0461a8c33058e088c066824d107a200a61dc4d3188e123406380491892) (q (ReplayFast.packedGroup 6 0xf9ca52422f8e760ffc4ce40a990be251c1e8862718a21cdc32c8a01140e238c7fe93d7131a4074276937c808b18cc42f808100fe0e8c386801b128e0f4402180470c8e280450388e31ffa4f5c4c6829724361af415d401b87a21c240408083071a011431686af140e23ac47488ef116a211c45187e1108a198c345874b298a18d43a886d7045e11ec19e816110c61aec20d842107ca527442f807f00fa00e400d80dd043e363c054804d05920be2431ca0711de1f8498d90ec908b0e34022807f00fa0dc410f8d2c808b011c02480450c860e341e8837110be250403f807d043e24541f68e83083621747e193d707fe2612022c07f00fa020404180450c8e27aa022c70907a2198c03f8083108a16d43238045009227142a9907b0bbe4a4a422c38d2aaa217c03f807d0086006c02480dd043e3a147488d4b1b1e1aec92a8e868f4b020404186470d151c3631983e314320e3442f894b0f6626441e583e72a91195e18493d7108a578a319c3e305a618cc0108a228c670f8c319802100920b4c0219155137518ce1f182d310be18cc010894e8c670f8c31980218f960082319c049008a4f0c16989d105a60f4405d870913f2179c3cd88e3213e3ff48ac93d713ca52ac4ca45ed909e19cc39a87cb09760d843b943e38bda3ee43e483e28bdb17e431983db07c61cbc3e3956300fe01f410f801d003617b40d285f92a6518ce38b8baa87c70b4c42f894f0176010c02383e329ee53e4179901d0e1a195c4ca8a1d01ee25ca318c309257d0b4e49c886305a618cc7f88a1929ee0bcc3188657052e25bc07b89908c670b4c431870d29ee008431886bd0d8218cc14b89908c671c34431863312720a341fa86b910c60c241e593d7257e214c3908729206a3534508470d8e1a1e92169c93910c60f241f1893d14322514169896f06124afc3958729139a408c508494590c6450a49ec3c91272218c02180470e4624f44c8829707a60aec4b783ef2b020bcc1c69100927b1c8c1e4893910c64afc18483dd12dd1e963e687a49273217c4318ff1129524d61e78918925b0f3448cc3f518ad218e0228047126a1c7c43189350092476c48c86b310be24e449e892d130a1ae41f78707294e1c8c169898c927b2464359885f13ea0f7402491db10be18c4624828b15c2250249cc3c90cad24d648c86b312ae24d449c8b89127a0f24318829707a2254a49ec939126a1ae44ab89190d661e64a5388e30e461ecc4bd898c92731c1c3848988926b255c48c86b310be24a4384864712820f4450388c311c625147ce8ffd0c4e24d4915892d295624e4aee893c926b217c02280490e461cac4a393c31269255e1f5885f07de1ecc49649318e564dca48cc85f18aa306c498895707de191c4d286af0e12217c49886b9294a25dc1e88a07294e238c391872b1f3a26b448c899898af0a3457049ad808601248aa89ac9313191c4b0497b9f3a217c4fa90810d725604395897b051a0f343d7497b9312408c4bd4c5587ba195a48cc9190e52560248cd049245a408c48c4c51808e0124afb4c4f87a2529a626cffd1f3a0fdc9554c49808a011ca7b834f05e60e1c3354c47a2024272401c04f1005311639886730ee1310e383914c987f126c2f2918a8ab7013c8ae429d853a499c18d909b04ba1cfca4d855a9837010c0249154975701fc02280490106154c99d85588c8f011c024871b0c8d17b6290804500921c5c2f649f38c42449a4b5c409284523c62cb87270e9917b62f685588fc71f8c8ac48c98d6645aa448c1dd1c3521263e588d0908739246c88e10906f036ca40949a90671c049b5480f812a038497e96268ff745dc3a847a38f9a1e8a3f3c7410e3e0c4c9e247a987ee0c241e795c88caf1c7c18995848c3f016402b86fb0dda0e12284c05900aa1aac1784503890a578226dc03b009a4e4a269d31d25964f42268c3f107d22aea240c5350a8e1bf21a3c60926c50cbe004843313e50c5e63581391a1109360048433062d092e00484331191019e033813e828f002421986f70dc604c42ac412984e609d4137812919ad04ce9359424825b11dc81741298d4a32cc0a3938e82473fac9d840ed81e204a2007c00f0495033e14490c4813b11fc281888f0b4101b6029805119990036130907519610026004800d00da033c04e80ed037a06ec37b91ef277103b6091809d81de05d410f805500921514352862b0c5207b44b58c6f0139033e006800909a214f403681ad038606fc622808d01de015402486a50c5618a462a821f013b3c6401b406d80da003406780090d46027407684d1188613da076c09d026603b4024812d00b6121462187fb09a63122099c6f70dc6333a096c0ed189a087c0ed812d00ae4ebc627412d81da087c02486eb0dee1be437886e30ff604b40e093ab21c504b635181d709a613da04ec1bf013903b631286290112318204ec0490dc609340de81a7188e06ec24687a90c3e3124197406d801a210c004806d013a1aec126409d8012033c421800d00da027424886250c52113c37b86e32501027624880ed0c52189422786270a7a05d43b48c3f0d1609f410f809d03fa317204ec6eb0df20df2036c00909221894314844f001a012435180ef00da0274096853d02ea136c4b5821e825b0024006806d18bd02762488545188901b635d8842801b210c06780090dee) (ReplayFast.packedGroup 6 0x6ca834ca3803656b2295c01b0a55066600d81989937006ca864c8b8036530a63ec01b21ed31ce00d90fe98df006ca374c6180364e021bcc01b06f1317e00d900098bb006c9d649638036258a62bc01b26d9315600d91b898a3006c8db468380361a0a625c01b2945312600d90e09837006c8664bab8036438a5c4c01b20d92b8600d8e709447006c66448c78036231a50ec01b1f29286600d8fd69423006c7cb4a0b8036421a251c01b0945280600d908893f3006c83348f3803623ca4fac01b202d27ae00d9010806f006c01b4091803602424f2c01b25b927463c4958c8643006c37a832306420a5c84a49cd803659d24e2c01b0926439a4ddcd9f03c6387a4d6c15b027d1cde0b98736803b0c2400e49a580a6338a2eec72b0bb9254e01f966a83471c1c4a940ab8156068a104c0ef04112676315906e90af1ae442b49998c023eaa4cac159262d264608293b2931b11c4a1c429d87f60a724c4c263289d261628d8c4a8a5314a4ae0497b8c0653024bbc31f2a7925ce38f954c92df1c7c8e449698e3e4cd24b2c71f26910d4638f835092c307b49c1495b8e3e45fa4abc3f32449254e3bf91fa929f1e0c906410b8f06042a4a5c71f1fb5251e3849494928b0f74a724941aa3639f2001c15d000502b635180ac927b01049f8401f8be252ea008c01b092e0a1c66440078982002c3fa80b5000e004400f4939a1623f0c18493270d260eaa483c01b29620f4c38f813903263fcc11c908891ff1c6c2268fcf045a08ec19f9609108b006c22693548fb71cacb3747b580361c440cc909103164d7cb3d908882330e141be811929a102ee02a805b09f602ec3088647895613da05dc0bb1faa241c3238911121a1ed4b0389228f6b4184869873d1235191e3da89071faa02ec323899f0a3e21144ee87db0bce3fc44f047db80ee01d4012802300aa015c49c89e10fb623fa49cc72300b20154359870120a20fe41fb893b22422602323c7b5120e02ec28f88450c8e24e43ed807700ea087c3e78ec2927317842f187db136d249e71f81dd1b7d1f6e1ed8f988c8f016c28f8057124e191c24d892900e61f6a494c17d245e436a323c97902fa55f491792030c8d249e2f085e3136e25e47cc83c9112d1ed64838fd50176015402d891313aa268c27b87b50bca27dc7cc83c907b6225c4c147b58e7a27bc24d8913124e24fc1fc87b511ea41c42de817b122601dc03a805500ae4e22493c6ab124b0bf4841473d8e7a54a2483c05b00aa128427b44698a3e16a416940bb8176249c4fd805500b613ec27b8499094212ac4df861113d217844838a2508d2245451091f911c6427c28f90db24fe265a48ac05b00ae1ccc2d4906288d3006c02d8059004a008c01380570dbe1b94234858d108a164c50b86ff13f62884392871b2806283446c968d0e91241e7cc892700ee01d4012802300aa015c1ed88ff834a4e223d1c7a31239218e36f86e50b19217e1f783f11209211602d80570b521ccc2c647db8e8216323d9c07700ea087a3d2c9110bc6248a3bec6131d711366248844d0d15068e00d82a103450b86b0c8d7b0a16128431486270dd60024a1b843309ea13dc8aa84d903fe4e8c17087c125291d1e00d96191af60a1c28584a11d1e13d4a3580f10916404437186f70dd6304c2d78e9f0b15135e28584a109ae10cc004907c89a7088c269474589e21ab21aac71f06a91cde9cb821e8e1b294452585e714b119ae0b493c706bd191e1fb86d50db648cc3d84633862618ca321c01b284118ce3a092388b7f200443580cb0022115221dc42308e210ea1f1c42328110e4601d80e10fb50d4e28f87331a3d0be61bd922706fd0b4e388855484631024b2b422f9fe22bca113c7330e2254d20f5c2c1045a33020a0cea908263a42054c47b086d029601f9270810706b40d5811503d631b49c180a522da3f540d2408182ba050203fc85521ca227447785bf00fb1a443ce404985820af41138242808f427c7fe9004808b19f4a4540438036015c89d4039803617dc09c871f06a64cd437d90cc803f010426084792311006e62a801a803b1c241e795c480370f8c00d82d312e6007c00d885f12521ecc4a983e707c625bc1e68701003a23fc01c804305ea0bdc02290b711d623a447188b511463ff4af886d7061e1d2c3a483911312531431a823108f64a5a022c3e3003601144b7404387c6006c4b78043008b1abc4c440438f660f8c00d885f1252254c1f3896f079a42dc010cfdf11dd0076169801b12e60f8c00e801f804225a200ec3e3003625bc331801f12c20b4c4b9885f125201fc04087430cca0e8c4b287372bfe0dc4228890707da011c503804311d2238c3a28747110e3ff400e89532be21b6c2b3923712b5007603f801d0089011e00d83e312de0b4c4b983c9079a553c4a940438036217c49483ed003e25841f1896f212e281a00dc3e305a6217c03f807d0102020c319801b129e288c1e880430cc6007c8848a0711c63ff49eb87b31329010e1698a1d0086282c62887a5003d010e1f182d314460f441c6870910be253c50388e911c6228c7fe874b27ae1c9c4ca89d1008641ac179892507da19aa021c043008e1df2022c3ff26fa0c6c96c837e803f011c02486428037011c02480450c8618cc040807f07461c3400d80450152007c42f825f128e2804357822f131a)))) (q (q (ReplayFast.packedGroup 6 0x17e42fb85ef0a3e1b9428a86fb0dda14c481b8a6b04162e945cd85df0d322274462817b1162126426a88f9117623dc29b8bbf105a2ed439585230cc619cc5dd943711b609147e689b716aa1b641658b13096b0c244f942cba4460e646f8820d09e9082e2f785f90bee1b9428a86fb0dda147c298903714d6384429b85390d3222744149151179a2ff4395882d17ea188435884d511f223dc47a820b096a2fe435a88c105962f861ee915e85972fd481b8b2b13e60c245b7925d15b6492c7e683d707ca0ff40bd81ad1e5e2a04308835903ce0b2c73a44b58c4219cc42788410eee2b6c1b095d724962dba105ca6b0bde17e42fb86e50a2a1bb428f85311c221a6444e915117fa082c3ba87710d0e278465c8ae0841717bc2fc85f70dca145437d86ed0a3e14c45358e110d3222748a884990d3e2f3426a88f51f8623e445d853717fa22243ef85390dee1bcc2ef8be117f2082c90e8ada84170fbc24c8bcd0e562784637856b08a237c427a84f70c22082c24c84f509ee083c25a8e2e9be31aec287850d15c21dda25ac49909fe12d427a8e2d03fa384a637c4990e5631bc2b1861514aa12d49d78df098df278446586630e262cac9eb8c6f16dd2f862f785f90a3e2f3439589e10a621bb437291dd0ce6213c2318777048a2f844208adb1f260bcc363850f15c12f861f78faa8d33147c2fc85ef11f61a6426ac72b2346135234cc8fb21a62f8c5e68be10d3219cc1f7965289ab434c2fc85ef0e561eb435c84d517fa2fe44208ada89ab1cac3d887ad21a617e42ef88b11132221c26a872b0f620f943d686b921a61bec28a85df143630845779211171655f414d8a9689ab0f9435c86fb0bf23eac79b921109a93eae1f2872b0dda1bec28a85f923ba54a4228856b02763eac62a920a9f570f9492c83eb157138462ef80d717ae2fb45d7849b1f56227447d918b21a61ae4606884115c529d63368fec94d717bc2fc8a6b0bee145437d851f14ea177c70888f511f641c43ef91ad1f572fb487c8bae9c231c8c2ef8e1113ee2fb49b08cf10f621ae460683e515c648445bc957d05362a2a708c7230bbe434c3d687b10d720f9470889e117f22b6c9088b6f07ee0a6c5404e118e46165c8d292ac94eb177c4e78bcd17362f5c8a8889d11f61a6470890d307ca1ae45f08acf24222d8cabe829b14e929ae39185ef0a3e1bec2fb87011f563f5c5e28b9113821acc8fc88e31f3a3ee45ac9581079a0fac56488c3189a2f2414d8a6a9faf1c8c29b86fb0dca17dc2f785df1fbe3f5cac08ad31fb648447f4c3e50f613f7e38088f711ea228c85891bf22962e7c5d0904120f53f6e2ef8fd70e4617bcb218b668537097414d4fd78e021c8c2cb91ab0c2d3ee67dc8a6b2b7249745644fb983165354ac08ac89f5714542ef91c09f370f749094f97abaa15527cac3eb20be3f149344eb58b52035a743c7410e7e40c2742c097030539f61428281058139c608193b29c93038495c4e118e461eb26c8c3c5262a1be41918cb29b1f07844074939879e24e26a5c5270bfa006a69cd1a10f2d34be3cb87b1213a22749274b5f84ca34ba430c575105707dca6642f183fa43aa14dd29f08ce036c20382f1053e0a6c6588037029a542a3cbc79711f623b42f192468f2f20ac3cb8d4b11f63642415cd391b1e352c47d908110c2284c57685f50f62427436a87211fba1a5c10b916d24ce0fec18d8a95079205ec2e0841b113e0e1c4158b5e9b231ec484e872b1c91363e69c8d8f0f2e352c47d8d910ce6496cb294d919b1e352c47d8fdd0f61363e3cb8d4b11f6420442a9023142634e4576821724622a5269cc8fb24511e5e6a588fb24c61e5c8408c211a72427435c8d3e8f2f23ec93188ed0bc61e5a6a5c6991f3223ec3d8872b213a498c840885507924aac1ed85f51b22363a1d6c6db07591a662fc86988f2f1ec439587968d3323ec92d88fb24c61a642ef88ed0f2f42043d8909d0d9a1a3435c87971c211a662ef88fb11da1a6469c87b1213a1b3434687971c9134e647d925a8d3323ec92d88fb213a177c47d88ed0d1a1a6492287b08d3323ec8408be10f6223ec8408f371426085c54a869924c6215436b88dd1a72352a724c6b90ce6408cb294e119a7e30826c8c84121362d826c7c6b9155a408c55b4d4ba10217d44208b8a9a7f2f8c84d8aee9a73497479b4d35827211a2699ce8f274a53c2698c3dd204134b628f801a9a573fc45eb4d279fe229d2692c1531a471d04b154d21a7ae3ff442d83cb0839347e13b951e9a370f3480395089a33504404a92fc81a7143c0694d1784ae19dc9704d15853202f40c48f189a270a1c13c865a99833fc45f3401ba46e41fc13e825b08d61cfca948cc10b0e573c0a8816b1416006c27e47d980a21f644c443d387a652c414b8315242e0904a744d118f06584a680c67d0d8533e63848a8899e31ad49b04ce38e5e1dd2670c67d0689336e1e683eb20be23d47e190b119b31e6c3688d3499af177caac4cd387a20f3457a48b98212077c0c14831a50e0cd4418880d1329019e0ee8109222e204c03393c08037006c45c4ccf80365a42666c01b2205332e00d949297d7006c5f54cc980363fa20cdc01b0335331e00d91d69983006c8da4aff80362bfa10bc01b042d32fe00d90e89977006cb174cb780364b1a659c01b2129129e00d84a69963) (q (ReplayFast.packedGroup 6 0xf3419588e911c63ff40238a8d0b76476c59a45bb93f61c2418493d729fe2b9414d8c0e8ad7476c24e8c83066d12765ab8cd3162a1c24184849c85970f3419b41a38bde02a42ef85f9206e0bec1858c01061a2dc45f785f7174e1acca6f88e911c63ff40d18b2d079a14c429b85390df6476c5fb82cb0f9e2ffc2cb83dd1e8d068e45183cd0df61454384830927ae068c73b94ff15ba2fdc1f28bfb299e19bc5ff44d584723454500449d929e1e6a19bc6b3269a4562196c1c5035a3142186c30b015217dc2fc85ef0bbe0c3460a89fb17622fbc35990fb113a23b419583d1120e2cd2195c79d18290c36054851f0df617dc2fc85ef06560c345e189bf18aa423c30889071f9a0f5c58a81ad07a23a6a195c0a90a3e1bec2fc85ef180227a462a908f06560f444838b2c865718447e683d7035a3a6a186c30b0152147c29c86ed0df617e42f785df22b22274476830d00ae016403a8a2522520e0435991f907fa2884308900b073237444ba9131066e1e72186c30b22b2226445182fb015217bc2fc90370a6e147c29c86fb0a2a0c344838b47064e0ca4308832b105a307a195c9f31f9a0f5c0d68e9b06563742194c3fd0f690c9eb1c8c26861b0c2c8ac889d11da02a435991f919f22a24383830d120e2d12186c0a90a6e14e42ef879d0792457c4168b3a861702a42f785f90a3e14542fb8b9d179e2f645f3830b16421c248a8889d11da2a22185c51f015217bc5e785f7173a17e45f38bd90a2a177c18588e3213e4542185c6b30a3e274ca6f890716c90bee17d851f015217dc5ce85ef179e17e45f3912b17b10bee05485f70bf217bc39382fb01ae2ffc5e0912b184d0bee396830b015214c437686fb0dca17dc2fc85ef05f62f0c6008c15184a456444f90e50ce621043bb92a915e64f5c9258b8e85f71b3405485f70bde0bec5d8913117dd0bee18580a90a6214dc37686fb0a2a1b942fb85ef0bbe0c3206ac0d505f64a8a186c72d0d9a20b4186912b177a2edc42091bf158e238c84f8ffd0b764f5c0bd8fcd16ad0c365d38bfb229a19cc42788e30eee4aa4a9b8ffd27ae492c5b8430b815214c428f85f90bde0c34193830b179e2cb4393872d17fe12745fd4327966a2f64393872d01ae1274607430d97ce2d1c393872d184e1274612430b8bee147c29880a922562c545ce87270e5a2f0424e8bbc85971c4c1cc8663129502a628f85f70bde02a416584d506160c343958b0722562c5a186c30b015213541658a6b0a6e147c28a86e50bee17bc2ef830d064e20b459291bf11c63e7486987ad164e1ae4427825d15410c9e2ef85ef0bee1b9428a851f0a6e29ac05482cb09aa0c2c18693710e0e0ca4193882d16350ca629b85f7105a2c32193c5150bbe02a426a91a511c64dc42f785f70dca147c29b8a6b05960c2c18686b3187e41843ce86b90f620f241f2882d295e2a92186cb1d16522c441868c3f0e0e1ad459b8a7516790c2e05484d514d617bc2fc90370a3e1bec28a85f70bbe1c24193830b061a2e8c359914d20a223a447183e51f3a1eb434a86b9224a2b64184921116d90c9e05484d50bde17e481b85370a3e14542fb8327065a1cac194912b105a2e52196c70926e20cb48a688e911c63e7486987ad0d2a1ae4892830910ce20b433992e915a90cb64168ba0865320b45e343278152177c26a91bf11c63ff47ce909f11d2211c38482cb0bde17e481b85310a6e147c29c86ed0df6145437285f7064e1b5c39583d1065219cc3bb838706760cb42b591511a5e0fac1eb8b488ad74ba41eb8ac916b20fbcaf8432d87a208b419692e925522b241f789de865b46fc4718f9d213e454469783e507d63f2c5a443298e561ca45e49151172d0c9e2ef91bf11c63e7447488870c5a1c249b881a306120c9c3bb83870fa2434c36c87ad0d72219c32c865b08a20d642b583290c22076c9d783d11bc2379c3178dd686532304194832d1bc923066ec832b1da91b662ef91bf11c63e7486986af0e1241440d1830926e223a44438847079207140dc86d9068224c435c88670cb211442b593af03b6077c3088e4e90cf2b5c92e85f48fa33ee45ac46d9865a374c3178dcc864f177c0d191bf11d622d447486af0e12198c89f86d9065a0c9c3e881c51baa1dac6e547d19bd21dac6ee44d5859602a453585ef0a6e147c28a85f709aa035a36cd18113e5135636c882d09a91b662ef91bf11c6427c36c8b9321f22f1236cc5df237e238c7ce87070e56068cac0904515a62c8c92e830916cd13565978bd117d227c45d442cb815229ac29885370a3e14e437d85df0596035c26a87130732198cb0e894b105a19cc5b98c030d331ad466d44d58e521cac5e9849d8ce61c4a165c0a914d60b2c29c8be086171b34395830d17950b2e29b851f0a2a17dc2f785df23b60c2c1658707061b46c49ba912b17310b2e2f785f70a6e476c165430b97962e8c5f9872b0d661c1c82883f107d629fca598b6c85972fcc5d98a052b1641841f883ef21a62a3c573829b182d082ea948a0e815317e42fb85ef0a3e14542988a6b1c22082c5d28b9b0bbe1a6444e88c51162127c24e84d511ee14dc5df882d176a1cac8d288a5059602a43898b12815305ec2fb85f9136e26c44da85ef206e14dc28f85150bbe27cc1858309061a1f445aa90f110ce31440ed8617015207143088eac8597) (ReplayFast.packedGroup 6 0x41961ac8380a0b71a9415e505592ca4e5a3a8ca0120a91d3e3a786cd0ea1415638d9679006d41269fc93df0349411e50584f6a08b2c4c58485e3161541069ca85b4a07f00dc5008430a037178c2f38ba2856f031415b5017a8661c6c1214031805a00c26e5ce0d1b8a056c6e54ecd84d63b32005c4c70015404601794ee87770eec37e500d89f6122442c500194c2400453c403180620692800c5e515153b4629285212b3d391e2f085e71501047e08f89f89a4353cc6904e0183be391a6c2ca3f071a29fa690c3712749216627c884389f612a4236462f908634846c281e31c010ade2198009056e0abc32084290d59002e0058ed110b109ae139826b04e218ba768c7f526193b362c28ecc9b9b51e401b45858b0a3732766c26d04ea3b32317cdcd0b0a3b42038c03f0c5e11f40384fff86665462708ce1107213fce02c82790121381e1998e0684a303bc0b382509fd713cc7834fdf9b4a395c0ee8e22937726ec7544fdb9bfa4ebc7204fd781d203846dc4fb9807a4e727d5c2cd101d38360af81591c1935ce6b98d1d1b713e86189961e81674edc05980951b693b766cf8d55012a3b72078c05501e13e4e02c80909c23445c9624d8d8ab23e5ca3e80909a9f0c4c7084d499b1a03846a44d439a9e03a40728d429a9f353c0708d949efb394c7b6cd9f03ba387a797d0f309ed15ae39a856a9e47111c0484ee384fe0a141aa4e11827238449094ee1a0ca132276ecd551baa33e470f4edb8bc6129a76ace251cb207746d34eb19d3a10547484e778472280273ac31306a938be02d8485012138b622580909c230a04b0f4de780b2339a6adc5171ab5379607180e71a85050e081814299ef025467c4ce798fa00dc112961e825b014c0964cdda8820552654c3131f351a9e3538ca898ff50bc2da4a09919e49e496f4577891215dc3c3c16b0b691a9e37986a70dc228243c396992ca11e1e69e87870f121f3c67b8a0919ba1b1c34486730ed61bcc35386e119ce05b463f855699cf1a9c896809101de13e266ec7890dd21a9c37087870f9e1af43bb88c700aa13e2504cd3d02ea337450490eb1c2133763c487870b621f3a504cd3d19ee1bd437492f50eda33745048a231c21337669e876d19ce1bd43748de503ea341c1be8279082633726f2cd3d0eda1bd43748e1104f20e0267bcd3d1bca1e243c387cf1bce33dc0de84689bcf37940e28cf69bcb37946f386f30dd2466c69e8e2f1c5a0f243c486a90f0e1f3c363868927ba0af2717cde702a643aa716c6c70de61ba424b848b0b0d384e35482bc9c231e243c387cf1be31da43634de78de61ba40b381750b15379637986e90d4e16442c584f9091205d437a80ef043e07e4077905513ea163a6f0c4bf262537763c4878b0c21376623c84232609375e3dd87ce900b5284402898c9ba73a3473f84151d3537366e68dd304e609947704dd39b9a3b6c1348ef69b9b099c13a82711db9366e77182651df110ee97b843a9adf121c32c47fb8e020f441c687fb216d356e24d94fa9a43210c0f081df1afd2d7e1638b5e9123393c4488d9a99f3592c0594cbf859a363a637c15f0fd5305e60b8c6f1aee12fc6b74c6f898213147b84c179eda35cc2638f7c800f11e400344658c1211925f9c5e1241d1106220803697cf05f484f8ffd23d23e825f0c70f197d2f4e2f08929893624a257fc7cb15fd2f4638f86270e7e4d1a59bc70921092c6e0b980fd0c852bce14986250d592b562f09454954b147c2d38556951f1b9c37d855094eb05840b18dca94d71a9c27b49f18d4613da22bd445100a115a31ec22500b2124431e82a5094610a24efd31926dd168e2b181030b4526d63bf95a08fb70c241e587090fb526c61f38d2091cb356c2608f2281e303c404848c580ae01641bd48c180b209f404848bda786140c1a942e585ca4f6a3c8c49b0bc216f23a3c49b2bb11b3e34886cf0f2216e2170c74705c251aa433c797113a45423e8c6630f6b1c8cb20466f8cc65902334c4af096200da2ddd2f124d115ae38f83990ee50ebe14683f5075d14e618483cb0755129e30c88e50f390b2e2f282ca893b06b4740432b8c0a129a193c3ff09750c3621f85b10aad093e3258669117a21c441a8457002f005c127430b9aaa3ac42608eba85f70a0c14483548347143c18086c88153148c29285390df617dc2fc80a906160c340d1832b144a2f0c60a8b8f22b2227c3f082fb07920f2c5a3961f204208e41c38a01017a0c9c54d83e9083e0bcc4f2432781520c342fc832b171e0bec51283cb168e0f2437d85390ad50bee18581a30bf202a41958c150bee2f0c8ac889905f614dc24e832723b62d1a193c8a3182a20b4193449d8616068c2fc80a9065630542fb8bc322b222641868b8f05f617bc81b8515183e127425a8b46893b0c2c0d185f901520cac60a85f71786456444f87e1061a2e3c37d849d15360fa420d84d5870e3e6a24ec5f901520cac51285390b750cae0d1830d06160bec05485ef0bf240dc29b85150bee177c195866f0db20f3419b8bb7237e238c023849d09aa29a236ccb5717061a56383913089ab1bec29c85df0bee02a418581a30cde0f74b0f8337137e1352337c5df0bf217dc28a85370bde40dc05482fb06160c340d1832b17622dec60483cd0e0e41a22ddc6fb07ba15ae26a961e865715ac5d88b7b0d66))) (q (ReplayFast.packedGroup 6 0x1b04181830503b2137c09b8f228313456444e8796816302c40c48b6f16c62e3c2668ec30f9e55645aa849b23161ad435c85f510822ae20c4c93d0162133474c818907961b620c4c3cb0312027c58f41898796062404f8b468313145c1e583eb0f2e34e444e817b22b207540c480c516251336058893d099a2dbc2f0955916a9133649e84cd22fe02c443c8bcd0bc255645cd48799d36184443c8c0107d61cac3d888f51f864ca459583090c6249a41d58adb02f60a2c17e94992ba203040e982b91d5e04dc1ac8091089620b243cd0370bc2145c0c488792ab22f0a43cc3eb0e561ec447b88f51f86556458983090c6249a44f98abf02f62ed471694988f273a5c3098e94899b02c41e584cd0db32cac04fd1ef02723f8c37d85250a460764b0f809f20e9133649e81890bc20f2caac9044831347bc09c8fe30df63b44b0f81891ced02c649e89351d3224d45e383d11d861f3c0588b5916e22be43958ce116d21c1c3579051081e0e6474540b1926a2f1c76187cf07a202c45b28b0519c2556436c40b187a202c457b8ce116ba46fc4718f9d1a5e434c1f792b110822ab2058c3d10e56145c9ba91a50e0e1e4c43c80b123de04e47f185251da2148c0bd81891156339c678884f0be902c657e9185105a2bd42198c3f0936133435c80b129322a725e3c935079a3a6249ac5e3126a2d646e68b71178e3a743e7934516d21c1c35789310d6a1ae42fa8841155d2f1e1e891e115f124d62f385e3126a2e9c1e68e9d0f9e4d145fb8a07178e4ca45964bc791c63ff49eb955b15b924d665e83cd07d64414b3883eb079a179c2f1916b162e2e441848709268a1a745e387290d5e2f2449a8841159145ae1f583cd0bce178c3ed90b5208a23d49a290b1140e2c9265ec7cf079a3a7249ec93d265232f2882cfc102f63f8a49ec93d22d63a6249eccbd22d624f45ad8b7b16f22bec871872b0e124d145b986af26e61ad435c85f510822ac249ec93d17ae2ccc5f68c150e56145c18483eb0c621a742ee8ae329321c2c0bd8c071c5b074c41690e7018204dc716493d927a17948c08b3519da4d146048a0711c6556c7fe9104a3030fac7e0817b2302431c5c951818fb6431c585493d927a2c8a8b5ccbd265255ba65ed16b197945fe3e78e9ca2d745ac3088313027247bc4b981d325f6149429193d5040e06246f38384a2d71f3c7634cbd8f9e55bc74e493d978a1f6c5f74071801201c449e8cbc9ac30fbc6b09580928325047454c418012131c25f8c40a2bb4b5c5d941ff801210cc0ff5149880e0dea871d0e31699390e0bb90ca9c4338dc721864b1c4142be7bb8f8d0c963bca6e6cb4b0bce2dba08ac031202204546e64abfa15e2afc2f18ac4a287125c24986c69ee33dc49ec8f74a2770fcc4a3512d8d6a596a893d0e528c13e2e02a805b09f53bc612d80368d331ca434c43019eea3e2c77842ff85fe0c040485121a04617d288ec303060a024203ec5e300f944461f583ef14511b3e3ce86cf0f3523363c08729119a434a03ed67107d634bcb3e88f50b7242c403e4c399af61da4abc4c3587ce57c21cfc39f012130ce35a94d2985f23d46974c2b987230bc6158c3309a630d264fd3d9193d22fe45f89fea21b0e34520510b82ea43aa7dfc5272b110b6616c86ac859313a43ec42c59f7e0b141648da2a21346443ce445788e6115a725ce4b220f441c0ef81e11b05441e6c481e31c09392e6d98e3503ba398a70ac42308e211626bfcd7f058e38226c9cd931c2a07747254fff87ba0d62467cdd51d22387c7ff8e728b7f233c2df8818a2070c9461d5101a5be201c40981429fcb149c7f250ff9eca38fc0f18dbe86431be4190400781d2001a08cc6fb0231333e0fc8cce872703a41c94ecd82ce3b32186c52306190e46026839087c711c41f149f193e230f20a1c159028543de3b7943a88cb12a423250e78d0a439a294c4a90a51256e392895a98371bec60d47a98e121ea2879c70924e9326e38f8c9a9f573eac781458584a60e02268c3ed09a1080663b8c3b1909050610081411d0109ae2c2826a9c0f182c27d4dc59c0e3712099c0e9026543c6355822b14153dbe55a86109ed753f427b4d6d9ada3dec6ba84c11edd35c61f783eb1555262e31486270d46262a6b6cf6b1ada12fc6b84f6b898a131c7b5423f847e51da876c18b21d3065c30846698cd25072873c23f2915438e5b385e516f143863738380a1b703940758da485cb0b940534de581ce03a47844d499bca352286bd39920d94336197871b023651dc11d8750a17b1c6ca7647bd8f7a0eea857c5e70bc22b6a84bcae315a617945604e51a75e376a70ec2050a8a137a3ecc6e30df21bdc5d5422384461f625afc0e316bd36766ce8e5103ba387284ac40f1e05424673389b70bc22782733c9a313ee17944ea4e399b72399c0ee8e3892af145c4ab4927924e39b2758ceb11d01400603d80770b69391ea0a8da4943f40047238a670bc6297a056ca1f015a13e219bc5e3066d386670c81e31b31422635184dca10f128c220903e823f1be437b811ea10731f4810434fa0420d3c37c82aca0eb08e401b4ef782ea504a766c1f721d53b2ea5e901084d73b341358ecb04de3bda837c08f26013aae7558c9518de3192078c28701e1312e1558225189541060bb904093e342f44f8506d8d4a0afa833d15f25b6) (q (ReplayFast.packedGroup 6 0x483603d8079182509f613e838098f332540ad8c789ae335c456383e716ad473e29091cf1e89482e54683eb14a1480e39d9028a3f713c427594690d9147d624d91c2a173377485c51e18aea47828f7ca010aa94056206837525453b963c590149b373b946cd51e98f1a0ef435651e389e6163282bc2c123ee415c12150b9a17218428f0d1430f0d383e35684e30d91315e62b837e9c033a4c7008e0e805b00b4011802b053232ca83cc20320f1475e7a58f470c263d0a745ce8b1ec105e62d58178a2d71b7c8b55155a2aa152ca784f138e464d443a64ebd84d204b21abc357077d355675e8d549df73bec78442c5858a3c0c76f82cd1b493bee7838da51e0a201472b4e898e6616a48bf4c1d8caa3072447cefb08263c4a2d0c5a1111e141a6f1c16302be378a157c2af0d592e1601b8c491709373e36f86e50b1529d653a8e8902be373a2d6c5af0b5a02428e4c4fd09f643c42548a0b047633a27a2c5210aa938a67a285631c5146e6391838d06120facad592eea36f01e403b83a3118946d67e18538a36341ec41988d90d2257e20a6c14d28a5449e1fa91272be1253e28b894e9a5311cc69451ab8ac618528d1cae11c9a276404851a18b2654528c4c05500b613f2688c6230d6e34428c0c03508d92c763808709163945fe38887769de31cfcadd865b08ce3bc2466c71114024d7a33dc623119919e627d848b0d85066e38f819a88c7118c33c952c84af1cc433d8256a2d71bb42ab508d8cea4232882c7010e91066e0cd877491cf1c8c3958b6080ff59c41f5807f11ce40e488248459f9e467c11d8844a2a71ae466d5105875a54121d7c3f5075d43b63778774a1c32274476925298af53741c2419987fa0c6c0cc8c570e6a44a22eec3090bb90a6e39f95290535431e38d844508623fb422886631195428e39f86751ade1b1a850c78b0a422f424dac7091369423623195baa0f30be412f903d20ef0c4c1c250758cc61d3a832c2fd0d91280e1f58a0321393fa65038c088d0711343414fe3940e2dca7e2d5a71f333f1426e4f8387ce00721d7d2771f8a0eba708c04d1c21095e12b865a9e471bbc3b94f15941640fa753d0a909ed33c66788ea69dfb0384a324ee584ce09c476f4ebd81c2367a127c269049d31be13880e318dd315e388935f063631541e345db98ae176a75cc27104e63c52759c42727d908fe281823f1c5d0e861d083cd07a228e2716c34b074536067168db103be3602340c6810cfe0242757c097013235126bcce6f1af23c3a716c1e11b6135e66bc8dfd1e9a3cb44c8926b19f5210e4218e2d0d8d210e27c86c70ce6210a751c7112ca136c66d88e6103ba38ca750c553091a47aa74bc2c129321b1431d8359044a56cc83b4e958dda1bec2c24e8b9eb6184c7b24e838e6a24d273dc73521c21dd273cc37b0e6a4ddc46086e70eed39de189902085b30b6420642c79dfa36ac1638ee4824f058409341698eae1d840b4940a846b08d41154bd788522f5a716c48b09f5386670c8ea49c370cd4a8c4dcd9f0638fc2b18f7499e3393c0ef8e1a99cf140cab090308dc31b843748776997b1bb42a844dd87ea41e2220d1f72142137414c829508812f5e28184fc978f123426e4b5d8eba1d4c37e4b198a420b4a508cea31d4a184c750493d8cc64a3a49ac71f268d1e5618e83808f271e4c3ca8a5890f31c0491d479587f22ae23c9c3f72cc11df6391932b0e951b66381874a8ba32c443328b0e813f093404f422984523b020d0c1a1142112d63c284b4887f1e4c74c409f9f32027a200c4e71e810e8652c83cb148d0e7e2008ec283370e841cf40b18dca1bb43b8409f8162331c04f80b1087e066c14a960c887f1b6404f41e5852a00da04fc1e51d86079405887cf013e12ac8a9409f8a421c442a8871305a61e2c2e886ad243a0a54206809f026e06bc1bc843f088a44744a082c11cfa090a389c521099b3dbc2eb41e583ca3a6c058860503ca3a6c8bf80b10a421c442a882d3299a1e2c7b784ab0d5a0a541bc809f026e06bc21f8445223a0b0412194891cfa17020f2c0b10f16556438984ab243a10340f28ea909a21c341e694ea83cb02c40f28713095628643c586ad052a0de42e7921d081a1f3c04f82d30e2206bc09b8551087e111488e82c1048639f4266471383ca1b6630280b08b8354ac39a871320c9135e1af9514899b1334208840f1cf1133674184151cf5100675f86131d750ca638891e283cb02c476387cf22a60794a0042298efa3af20f2c5d319160b4c0d794f904523042058c0b103ca3b04308878d052e0c846c88207239907960f280b110f23a6a0f2c1e506521e54aac809f07a2411458c913116450ca605881e517ae2fb460a85170e561704190889d249623ec7f441e5816207948bf8e9b065218420f2c0b103ca135c76383d1099a100226bc1e507a21b64200c5e70bc6027c58441e5816207945e685e109ae2e6a0f2c40101620a5c600872b0f1a0c843568d91249605ec876818b07ca2a043d888fb1d7a20a430981e51d72158c2708eb290f31844876908c899b43b486344018a2e178405884cd0802135c5e144018bc202c4763861109ae100456283ef10f113362f080b1126a13345e1493581621b6449a83e507e2416450f49358a2e21e63cb889d0b830a5c3c68d910d5a05ec24c85c08db302c4266d0a3018a) (ReplayFast.packedGroup 6 0x259237bc00726bd1bc600393228dd7001c3b14533800e14ca371c00724fd1ab6003910e814f001c05346a5800e234a2c0c0070b01199e00390268c8b001c80e462b800e1ab2314c0070df9066e399819a8c4f001c8074625851a453a306c663070e18e22edc47f0b4a44e496f43bb800e1e243dc83ba8b4700bc01a84af11e5164600387890f790e3e392838f0cce1d2a094c29702510cbe3d8922d24c60cba194c3290f61135e0b7834b2195134e1898380897b29f414e8a2e885b1c243838b0c86fb379ca5a4377800e135a1a6c37325461032197c72b15990ca6391872b14e50c660038376861b1b9c87642c9800e1d9433542b1879646e2135c6b9224d093e75384fa80ff0f3403f424d82f63602125c5db216508f67478bd6823f17dc08f422381c23462102c523065107fe1e6959280fb0f3403e41198dda04620b2c7110619051e39a9066825f016462541298f1a364208fc319183501c655f909680db11d42d14043807e088a004c477049d001e0038009065e06ec2164009800e01c4313800900b2016c9068ca5253627bc7f78a130bce07fc4d54009800e00242198043257a051c4fc4043800e0cbc09c811f27720024036811f1862131c038824d000e0cbc02182050aba33d42748c9e808701b40218007065e04e412681710cc601c400484330c4a047c62086c7219631ac9c6915d1929047e3158629000e22fc1974043849a001c19780710d4a18ac3148cab02ca010c1418131006e02f415d406d800e3292021c071047900364348436800f17e4003800d0dee1bac915807100f64bd48cd80430f6618343e740438dee001c375800d245601c403d92f5233606fc906805b00b2182c36292b31a1204a2006c5f9000e32b400680710dd61be46eb9128801b01c4906805b00b2015c37586f70c4e466c800864525362722003c007039604ba003c00d000e010c0e281ad0ee64acc9138ccf27423172006c00d0d4a0af4021c1c3000d00360e280078bf20d34021806d000e073c65680710dd61b043e787c501da30f2003c0431316010c03682b1023e06e44f882fd2d5200340038c2a823f010c03883dd129101b637c81b7008618ac15981cd2c3e01c435286270496314c7218c8718ca323c64a84d31921010e352806d057a01b4b3381b704d60a0405e80c1023e092c8a1804284d71a9415c806d897a073464981b906fa1b1c00484330dd61a9437886250dc60f7415d835904d6092c0368c23059101b60368c871d56319225ec34d195a1e8403886eb0f9e1f141b181b9039a0df41a686c700e21bac37b86f10fb213a42c8824b092645d21bec0710c4a189c1be82830d16125c125437d86fa599c37c961f00e24e421bec6a5039a482415d4007801232846328c9502be001a1a6c34d06fa06fc0e281ad038612f21bec34d06fa262e3608cac86fb0df40e281c3037e0d340d684bd93164acc3b9437d8bf22eac1be8071195a375c25e4bab869a0df486b8071195a375c14286eb0c4e18ac5d582b3039e526483c824a975701c437c961f1293390c125437d8bf20d344a481cb056207344f886f900e21bac3618dd72d520df24f8c07102ca092a4a4c1b9039a0d340e583dd244e01c437586f9272254ec1c28dd70d851a8e07f849318e50d361a686a30d4a072415e46a383960d3612580710d46478482d80bd06991a8e35181b9039a092c03886eb0dee1be437886e30d8e47842758baa8d4701c4125849718260a0c91943179cce424489785e7133d01c603889f1062d01c63518c7500e11a8e4a4807103860c5e82d8071062e01dc37586a30df24624178912886a30a0415c431798f2316418b807118b2319c4f886f906a233bc1974c5998b201c46388c7998ce27c4038905b18eb06ec1974c6793e201c462c86f9037e070c6338c7520424ee263ac07118e316c44634c6780e2070c82d4c598dc601c400484330dee59424c5c6eb0de2262a4f8c071129206f4197498b83f607dc3ec4949838a01c662c8cb500e122fe09880bd006d1dce684906c80e3093403885b10b66447225ecc99192a103c64b434d836e047a094c0090866189431384bd117d01c61268cad00e21db4b334071801210cc3b989f118ce27c43b98c751fde09343b9812913e232b415886270c5216a44138949038e1db43b486c1194a310409c9045194232546558c3101d209d41c5807082531dcc004843313e2319c1a6824d0ed232ac3b98ca713e20d343e681c7192609342d4898b0eda189c31488270c4a04a40d88139219e31c402b804b1bfe399c8488c790bce01c2638cc7119e90d361a686c498cf071c844434d93e20d346334ca78ee6329263ac1b1219d262e4c586c693e31dcc197498b849a1da4364477383961bac3718c59131627c435f86c10ee527c66538cad049a16a462c87cb039a17bc30886eb0df2189463a8fff0419262e91786eb0dc631643b987cb18b248c412685a9039a48ec4c585ef0c22083c4f8523b8df23424b5492b69d57002421981051d5548ce0e68c74a4631b1c917c24d0ed232b262cc24d0eda32b2126d22b0499252662c894900d948ae125922b025f072409750d78392435a915c1cb0495324e64980e718613166029804d18b148261ee9208a44f1bac378805912920d9c3ec5225a0524cc41bd873f2ae54846241948ea41f035c4f6866513dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27145c98b9517223a725cacdf31a8e37d492a8d7c97273c946ae8f2124aa369a5c8c33104ce3ee24e2cd571b463bb492a8eea8b23052c3a085ab0b1508ee4b281551f5a16441eb829728ea062c17e917b031e1e34315896f095208ec4e286798a1a19e24e2c9c5035a3b1a4e2cb9123d508ee28f80a9138a08ec5c8d10b1d8d08ee04f8553035210a411d82be938b02342868c7921d6027a466c7110e6a32748d1459186360a5c1eb947503160bf48bd81931fe2063c3c687cf0d821af43138711119a1cd49878629006a02a427d83d30a06209c2a943bb8a7e14c42c8415587ae429c7d6813707ae065c0d781550a8a151c29a822b052e526488e8303057e45ec24484970b4e50cc9c589c507761b0a4e2c61109f508ae18189c482ab06bc0d381b3032604dc1798ff112ca063c14b83d70f1a2e440aa902b0c4e51d48b6831b1f960dcc32f87cf17263b1c29484e3006e0a941154b938f9e0e7c60b80d7175e2c2c5d88ac107a20e346234b91834e06cc1eb831b239a2e441ff809f0a3e1d04230858c972304dc88e4b498c263e12583c44709bd063e191818f1f9929761f589af14ba2e647f8872b177e1ec43ed83cd11ea2c448588a07196e2eca52ec3eb14ba23d47e18b070fce2c449eb8939158656545df4b07974601f455ecff1177d29761f5909d21021ae45dc909b1585266e6f58e19077a4122456c5a90c71003e88b8835001e032241fc3a71171048e0f1812327d51f1e24b8091051257ea0bcc13702f1144e07d85128eeb3a7c60d4565a3a659022afc5650abe38ea2b0cf730ac238da38ec73313e10eb67fe817d07d20eb45f346eb9fe2301a2d1c44d0bee46321f0c1530c66321461d813918ed0f4eadd805b1de103de1fb83cf189a24e447188f51f8d00865c9899b0dd61c7c1e985a3004258445cd80f7172217bc29081390f1632dc2ac8f97268221a207bcb9d14ba0fc42f1807d1a5e22aca918b4880431bac01083e10e39008637580f700411c7638e86ea8b470f4c5ce8b930dd6168cb088b9a8e3b1c7c7dd45a38e3a48545a4807d0b462e4238ec78f296600821ecc31317550f4e1b886eb0e3e0f4c5cd83e126b10f4e1e98a5d0dd61e3c01083dd08120f621e9c6eb172658f45cd952507a652c45c88b9502f619142f191bf09324792375cb931fe21bac5ce8b77160e2e6c1e88b4900420c241b88a5d07d233445d68b908dd72c1c7f88b9b0e120f443758b4900420c241f594910e521c8c5cb884117311bae7f88b9b17260f5c14b905d14ba0c6c8b683c52b322af40bd8b91245a15ae2f188aa81ef266c4e6402196922af41f38b9b079a03dc5ca856b0042281a2b5cabd0d5e0f9c179856b294a2c1a2b5c71d17320e6438f87350d5e0f34503891911c62e747fe87890f9612eca3995092c761dd42b586c902f6297437584eb26723df238ec6af079a0f9c14690b7123252944718b9d160e3ff437c837114ba43642908b9081ef2e6c55e8b490f8e2e6441f871d01ee2c1a38ec34523b61244189899b22d21c741cb911c907f2e6c5a487c717322af4179883f0cc619b45cb8725115a0e1c1c6953f160d22b638083cd07ce266c3a588d91f8624e461a8b07060e1c7241fc3e7068a2c1c1c68661045a51da3e3c3cd157a0f9c146899b0e6a1c3c33e90e729160d1457f822d160e2e74318866112721ae43948387107e2e5ca8a91dd1a9a16cc2878bea87b322b4583954f16920c2465683d90e5e32ccb1487c117261f1c5cd8cd10c062e421ecc3d107962e6c5a487c707b122b64568cab23762d22655c71f079a3eec5cd48ad897632cc0ed8e9319560e1c5cc8cb303b622b45cd8b9319ca402c3808f311f0e106c799885d0c26404a656ccb303b632b2659c3e907da2d248b68abc995b2c1c6568e930796553c5a44cad960e32b41e883cb17362d24a3181ad1f6132b65cc8b07071a1cdc7884cab92d24dbc9014ca786261a922d1c60509561e2c4cd818d2576168c29781e50c55329639987111943147c3144b7d8cb62df43624c9f8bc60f348a285b89933145c5f34c978e0a0e347894c9588fe11cc23c8f0b1e0e3c147438532992705f40ff4c91a18606448e281e585320792647c15d02064b42197c70126d10ca61978328990f54646fe4c79892e1b0a63acd1f0701311e35c83ef188d31ce35986af174131c68328c6b90d2139487e4c6787aa477a350c6230d6e1a82632ce291e7d317628f954498b305f48044007800e3b92629c00723f5312e00391e8805b001c0164c41800e42e261ec0072a8530c60038e0e855f001c15748cd800e233216cc00705b105a600381689857001c7414b5d800e2d7249ac0071269308e0039386822b001c08a4c1b800e502a172c00705c927f600389fc9827001c85e4c11800e4152156c00705592f5e0038cdc93bf001c4ef463d800e18f2335c0070cd518ce00386328e8b001c3a242a5800e0a921afc00706bd274600389d08903001c24047e7800e1f9a5d5c00718212afe003946893f3001c66449f1800e4f124c5c00729d925be0038cb292cb001c83e4949800e42aa36ec0070db923ce003947891a7001ca3348bf800e5832434c0072439197e003865e8fb3001c80c47bd800e25ba050c00701410b6e00382da8237001c08d47a1800e50123b9c00724711d8e00393188dfb001c91e46f9800e) (ReplayFast.packedGroup 6 0x2566ed8e81019a021c0338fdf1c46395c0ef8f0304123be477f8e71100e204c74080cd1c46021c0338e571e1e3f7c01a941b1e1600547f540679e1e3a040668e23034e06a46ed8d5900ce369404a80e119f1019e7408035034e376c24e8f0d024e019c78380cd1c46506c2758f0b1e1211d42b186132791049e0c18e8080cf3a0424e81831d0227147868e8109e636940d38ddb1d020334711815914ea019a043ce81019a388c0a28f0b02ba060c19c8ddb1e1e0e9c2b18f07024e3c340a08e57035213cc6ac808708ad050674080cd1c460514785815d03060ce46ed8125100e445c1d385631e0e050478741279d02033471181451e160e9c2b18f071e1e06b472b8141024e1ff20a0c4f30281049e74081c31ab2071477f81ad1cae0ce46ed8183028a3c2c4048821024e0f2c74243a78672376c74081451e1603346478e2286733a0401a816d06720e9a043ce81019a021a19cce81034e06fc78681451e1613fc3098b92828b3a040ba8035266e05147868e81038635640d68e57037e376c0e28eff06723be44c8880d0fee2e5219cce81028a3c340e181c5035a03347118035037e376c0ac900b01be17e41f141459d0205d401a9337028a3a0401a83391e123a040a280352016131474080ef1c8d051677c84811dfe3a040668e23028a103a2b6c0f5282d051624080350ada177c3d381448adb00d474081bb1ab2069c72b8097030605d40c288250a8a1fdc78293e1074d120674080cd1c463be40ad8e8102ea00d40de81c1266e506c6ed8d590306115e7848a751b490e9e99b8f088673356407a900a828b16dc6bd8a1e810f388c27385631e0d00d674081db019a388c78781f103f607f472b8da51e06026401a87ff0ffa205c41093b11bb620fc0de8efe806b076c78781fb03e2395c0fe8f03006a3b7c6d282cd01320342033c4e71e1100d602c8087199600d41618067019a388c78781f11cae04240fd8da503b60514785815d0ac63c1c2438f0921b64a949e041459e1e07f40fd8035092612247b5403580b23c3c0fe8f0303f636940f88e57010e0514785803504be192419c8493091e12241d34035828a3c2c02c80670aba03347118f0f03e2395c08481fb1b4a013c04381db006a08841128ecf007e096c4138f0719960264249848f1e123c14a50842322c10e9e7838f091e0a108c22b41459e1e07c472b80cd1c4604240ed815d028a206409f414580ce033471185631e0e3c3c0f88e5703f6076c40081419b4a139c95390db1e11048e2458c1d0caa4602033cf0f03e2395c0ed80cd1c4604240338f0b0102048c78481fb1b4a2064400809921b6032a091cf0f03fa3c0c0fd8da50246051402c8140828b051419cc087199505160ed80cd1c463c3c0f88e570212019c7858081103221ac24684871e0a263478341238c163c3a033c0cd1c463c3c0f88e57021207f478181fb1b4a021c0ed8cdf0b2605d4240812309fe03f40488f931dbe0bbc166893f126e019c0a2861b0ae615b440388c50b1e41ac49a881b11520e1c1838073125620f442383a725be262419c412383b63c3c0f881fb0902021c091805b1995048e78781fb1e12436c0668e2303e236940ed8f071df611cc2df81228903124c24784891df5050676f82ef059a24da043c0870902388a043c0870282395a240c0871cae076c74081a71ca1021e74080871b4a07ec7874087810e0334711815b09023bf46ac4481819a388c0ed81c103763bfc207cddb066254620a0c087070e03340a040879df2021c74041238a8a376a043c087011e022c4fa8edf03b6048c0f681a903de36947d58d588247021c047808b13ea3b7c72b840f037a07046ed8d59012e3c3c0668e2303f607f46d28f0301c2048a207c0cd1c460a0476781db1dfe103c70d8dda881f06ec73e4183819a388c08481031722395a066c4811bb600f40b38cdf04a2017c6d280cd03ea331499b80df01ea0d8c7848d591df2057c0c18e57035a3c341b9836f28ae366c3fa8c950fd1060e12880cd198a369407a8d5903061fd472441838902376c06683631df2057ca3d40cd84a2369406681f71e1d033678184811bb6059c10f933701be03d47848d59012a033472b810503c2060c77f81c5180a3c320c1c1e1074e103c0c18ef9104a0d9c40093eb1dbd033604a8f03035a06ac7868eff28ae103c3f88ef9222e0d9c76f82cd019912062be8ef9090206f477f836f212912062be8ef919be043c0b38b9903ea40ac0dd8481037e0dcc6ac8f0b1e1a3b7c6cd816300a200ec0fa8167198a4cdc06f80ef1e123694899945697333c0c2be8ef9037a103c77f457d99be043c0b38b99299a40ac787857d0cd6402c49a8711272d2e660f98da506c63c0c0d38e5706ce3b7c16681bb1b1e3562405c49511810f8e72b8eff1ab22e5c405951713220c9419a8ef907423b3c140931507c52e5e3fa92b8972b379495c4b939e1211fc72b81bb1ab2379404b84c5222a02d25c8c1a71bb529d696a9456938b06a46ac43e3864a415a1c1c10307060ccc9cd423b851227aa0c7cdbf1b6a0f8c6dc40b39fae35cc7eb80b282ab05547f88965031e0a5c1eb878d05fa0c0c7d68197031645eca3a831b1f9608ec308864512de12a428f8ca518321d0427184ed24fa1f3c361805f269e1a2c046846f0b4e4e5487585530b1a29d40db83731a86)) (q (ReplayFast.packedGroup 6 0x16c02c929e9013016c02a80571b251ff602a80570c5e3df444887cb1bad1ece1e883cd03422d4c5b0898f16da44c43838cb716fd1d165568aaf22822aaa38acbbf17c645645fe46078b2e45642f08899213e221c452963f255d17c628f853d0b1515962b293d68b7f0e341e6858f9272217420d457da46e0d1c33185930e9d156e2ad86d88ae719948b9855b870e252a25bc71f18fa18a223bc5e3129d0eb60f383cb08ed079e2ad899303ce0eb45aa41e78ab6079c2ea8b8e83cf55bc05c8fe70742156c1e483f10f5606440ca817b13262c0c2f78fd516c61cac3d888f711f6228c3ef88291f4a079c5c580c70e222eac658831d0ae6130c2c984b70c35130e04f81a7163112de4c984ff098612dc8238467117e17d41458fa88ae7264c52a86190b2613fc87a90468ab70f4423b434999060d22267cc83168d11de22a84770973334c589449d92e20f344aa44778bde22fc14a828b0f1612ac4348fd508ee2c0c5548971163e0f9c50c8c8b2ade05ec0c68603081a2d1c3958fc5060e2eac0d087cf0b2e32e47548ef71ec111de255877f079a1acc4aa8a9d1432322cab7818d0c06179c1d0840d19060fc49168d031d4a1ae447c88b303523f6425c8d6688ab17c4aac43ad89561e2c648862a834311540d08fbd168506860d08b01075a2ca423b8a45093a05ec0ff85d5168912760d08b01079a035c1d68b29093a2d1462688e321862d04588449d875a2ca422a94e288ef068458083cd01ae0eb4594818d08ee58dc588925311c63e747fe849d168a181caef449d8342571c5804477875a2ca42f3849c875b115423b8b45075a559452243ad83422c041e6817d075a238c91f90070bc6035a23bc1a1160201f406b4471a1f6179487041a187ae06848b68aa68343035c2388b450d720fbc8608b4308ee29140d08b292b16259458841a1a13a23d485881a1093b58dc58841a18bce25b492983c90bde068223bcb45245a3eb44b2817b032e406c84c4471a43611562388b0107ae429c2388b0112ca2c4424e845508ed12765a2847116ee2c0222ac4711602115c594906108a9120642988f9255511c623884779fe22d0a238c3cd08ae2ca406b85e308e2291422cc17d200e1162238c3710f1e1f3a22cd005113a2e1a22bcff10baa1f3a22aca45245a434c553829d1679005e23b864b002e116221dc3f107d22d5a21bcb6d071a2be2207c3e924d10ce63a0833887c743bc5f943a783a6075c1a1c0f5043d0ce622989f8831f148437c4145acda1e62066c521185502de7f88913031e2a1405b8cb7148102de05b8a51028a2a3419c8a3107ea2a2c18483cf019a246219cc145151a2a2c05b8a51067229843598343150a1c1c90583cd19121e6454388e910824ba445180d70cc61c8cb2094910db2290418383870272252a1a1ca8b067229843598145151a0d0c06b83a710822a1a1d3c7290c4602dc5289671136a4cf4520434394c21acc05b8a510e021c8c0ce912d150d0ce60c791851509063e0a28a8b016e294454683cd140e238c7ce8ffd2b8d0516b268a8b028a2a1435780b714a20f34530818f14620f9cae187070f121be4319852114da41a453c418f881253cc0c1c78902ab0a4c3a290fc828b02dc52883cd12261c6c57f80d70e020514520910d02aa46147d38a6082ab23a4471884711463ff420b93d7045a28c4320819d0cc6544c5434145922632da0a0caff232d033638480b714a20f3c48986930d661abc1d58a61150a21442fb884711fd02e62f78ab4816f02dc5208ff115163eb40cb891312ca287c14b83d702aa0af43bd81b707a23a6205bc913139902ce36f8cbc804f367c013806783b61eca013cd9f004e36b402b8d83037a4ebc6be40279b3e009c0dd8d7d00ae360c0598325132a2034436880710e2070c02d8db700b2368c014807b1062368412080c5089e36d4033818e8167367c01381a9037635f40e183c9019a369c02c8da300ae360c4188da11bfe525c05980b711c2264a05bd08b06b63f32059cd9f004e070c6df9497018a0f444b889590bce257a013cd9f00b636dc6a28027034e06fc6c48dbf1d5e02cc6da84710846131c21b88650fea02da059c0270272015c6c18d9f004e069c6c48109019a369c02d8db700ee01e40a085451b76158c03040279a8a0f2402d8db700b2368c02b8d83004e35f44188da1016602e46ff94890e2a370c325865d12ce0f4450940b980ae360c02c8da31afa20c46d0802900f6318c1928995101a1fdc0a2844f096602e47eb80e7099e0a9400a41459afa015c6c180591b4620c46d080cd1b4e0d0c1e492168167051419280b2828b015c6c180591b4620c46d081451bfd02ce6da80571b0635144ca8807101a21c43fb80b300cf016c6db842308e2015c6c180cd1b4e01646d1807708aa4f8c0338dc2828b36d402b8d8302b2040c02d8db70c5a10ec092414188e211d46da85451b75049e20a8014819b015c02c838706f637046cf809583fa1eca043d27b0285019e2ae85631b761dbc9fd403584ce156a00ac067006a3a0400a80cd010e3f7c0778c2c802b3a04066808700ce3f7c7118e5703be3c0c1048ef91e1e00d46ed80951ab207042798eff1e0e39c44038813002a506c78540959bb63a04066808700ce395c7878fdf01de00d404a81c5282e3c3478592f3101a13ac3fb94271e11) (q (ReplayFast.packedGroup 6 0x25440258a210e022a240138d0b1dd20b3c475404b80aa016c27b850912a212ac4f490c9137e1acc35584990efe4774680882709a6283435b8707122a274c39690690a2e43ec1e4889b113222cc892828d060e0efc4cb400d840e02ec006804b041704e46f7404b801a0c9410380bb1eb6016c7ab847300aa009c07280591dd2015c71a824700ee01d4025807900f600f40ac89951ece201c406911710ea3af481793e70a0e14141318e630bce562c25986b31eca44fc43c85c7041634044eb400d840e02ec7ad805b1eae11cc02a802701ca016477480571c6a091c025800d26a60e3c6f7803d02b2113c2828d2910fe099413187f3002a3b64a2a82b31ad5113e02d8f5700ae38d42398055004e03947b3844f0ffe22049f385071cc6179cac58f650b8e276c59b895c889f015ca148e34871f081c05d8f5b00b63d5c2398055004e039402b8e35071e12fc7a885450a963d84745856302ba16821c7c0e50a0a21f443f91170fe64f9ca2a8e63035e35aa006c05b1eae11cc02a802701ca016477480571c6a012c014807b1bfe3b6401f8263001a3d4422784b31a52200c0ae8def0a8a3d82006c0591dd2098c02d8f5708e6015401380e500ae38d4211838f1bde12fc0068504897f12fc2608f65039235aa1c7c47301ca200a123c20701763ef402a805b09ee14241c7805500b613dc284824f004e3d6c072805b1eae016477480571c6a253403c8817118a284c12380031ec21dbc87b92e523b60f741898545242d0e3e4a683ef07da0e3c51247b787d6264a390c95107d624ba323c18d0a12507a317c3f707e62542201c9430806261a2dcc5e518b1134e310862313fd0eee02c805709a50e3eab2892284233ef45124207840e02ec03b805b00aa015c03d8f8b219213dc3648499095608441dd85b9246a182417885b5230601dc03d85b500aa009c02d80570042272c4e089c313921c04a018ebf1d76236470f8eb701ca0e3c00145b9a19201dc03a805500ae01e403d8a21137e27a438091410bca0bc454489d311c6182c84f93ff1eda16f21ddc0bb040e084402a805b09ee12ac12790c90cfa0eec4df89e9141a2454383913113a50eee864805500b602ec127867d040e08443c784f709561b247c586092c760c5c1dd857b9062243c4888695122d0eee03b82f10f1e02ec3fe8ec3243615ea108c05500b613dc25586c921923e2c03b805704223ef451286092c760c5c17889cf12463b0c3fe857b0776460a108cfbd00ee016c02b807b144a182417885b52306273a103c0bb00aa0f9402d82071f16432427b86c9093212ac7de82111436498c39188f520e227841f2807700aa015c18b82f11162470c4e7817b0c163df4491421187ca432402a805b049e198c27b84ab1f7a29ac011802900ae082c93187230e0223dc45187490e96164c108899f062e51448e080210a2a218c19c4211870e23d485890611f4e0e341e6895d2c3a2602105c9dd135e418486987b10e42082a103d0c900b647743d583e5017601dc03a805500f201ec12784f70cfa126435584ab1f7a245410882cb11ea41c48588207062e41841d4d1bf13ad0b2e86987b10e562722108c9b71356267c4d380210e521ad486987070d5e145c47a94a70cf63ea483883c9060e0ea49bf926112f1081e41f89b68177016c7c586470f1e1edc3e791dd04220f9405d883d219222a410382cb00b6015427b8e0709321aac2dc89d513b6267c3178b3722de25722dcc937249216e249bc6d50a2e1ec483080208597016c8ee805513f6285c4f489bf122a274c16584f7066e1aac1e8893681771e3c2ef89890c0a02ea108c6470f1e1edc7c5821112da26444c4d0c9062d25b67c586470f6e1e3c3e78211131201dc03a821f03e227144b683c9143229048df9253141a4d144df4a4180b2238c7fe9059132e0f74174897527ae254250cc3c900b6477450c88e31f3a3ff486995c70bea1cd4518c31b225128661e491bf24a61e743cd90590d1a1b343848cdb12aa25e4039933f130d27167c586470f6e08444c8c07700ea181410f498980ee01d410f81f1038a17bc4b6c05b23ba016c02a90c909ee381c35583c30596285c4ed89ef00fa17d2165c62f13f627a44cb89bf0596274a317c7290d6a434c66d898120c225e2108c78f0f9e015402b82110176177c4b6862f0b8e22a24b6c05b23ba01dc03a807900f64ffc48d87290d6a336c4a7d24d1215084602d878f0f9e47744a7821102f606340c5896d142e07fc2fa496d82f6016c02a856b13d2265c2f18d1b12a2142427b456b83fe434c2b58980929f27ec4f78729129e02dc108817b031607fc4c1494f93f6015402b81db0c5e0fc405d817b0bbe171c90289d48f6f1f2c7c587b70f761e24462807700f20e8c30f89349297035c4d1914113a924fe48e890d2282244249bd16f12e9114e28f84528af70094011857a8c8f3e2c32387431fe21f3c4fb874300ee01d402a805700f61eec307821f124618242da89cf0b2e385a489c9e913020fd449d40b3951e02cc1c048e18f7646da454c9150c2120fe48a89cf13ee45644f0883d8bde1484b1a80ba8c8f016c02a8ff1143627dc3e591dd144a284c86988f520e224544e790c9136e456432389e090634324486482780b601648b38a16904b17dc4df4821879a3192269c39909a5206e83f8610902f) (ReplayFast.packedGroup 6 0x3d8c2068f91123607fc840892311ea3f0c93483df1211012e2e69188804f00940bd807700ea01e403d85b72092009c1e481b9076d009e00280b71a721b5490290bf124500960bd800500b6015ca6c818d03160f940128073130216244bf85171a72260a012d4d9031a05ec76085f9000a00941f289e1079a101c49d83af0d9a1b5c8c9402580fe0f944fb8d39080e215c4a640238e5655da002c023000a003401287cd144a27ec27f90c9137e179c86a90c9137e1acc2f390b12806537c4f4959b132d00960118ff70009008e02580050046555c3e580bb11c1008e05d87cb004623849ad40238f9602ec3e4805b00aa009c4bd807700ea087c01a9235004a008c0d287fd016e248c48d890b12122474488890f0f4a1c049378725061211da05dc0bb00b2015c39d840b20ed02ee00686c107ba1f243c4807700ea016c02c8057043e1cec37c83130c3e0e043dd935b0b1202ec3fe89231216208448740bb87ba01dc03a807900f641244a285d30b96587c15681d8806b127401a83cb132500d61e8849c80531cd41dd40278e72114a002c005021648d41b8800d0a16016c02a897b0e3200a42ef84ff00ee01e403d8fbd042216d43458263004e27bc90780ba804f01ec91a80790d16098c03b85b500b6016401389db13ba165c777402780f648d403c868b04c60154013805b00b2015c01a81c91c42081c2cb893f135e091c5024263a46a0154013805b00b2015c4e789c9121e271c4e080211c42091e0ee94b68423142c02d805512f61c642ef878909fe41cc25d84e30c560a2c10889cf13862704010940321a9084602a805b0e3225ec1b88211048e098c3f189b684c71e0c1f2805b00aa25ec91a857b2cc627fc4d3915909361acc898889f113a1a8436890e511ba100a123c07700ea01e403d89e113ae267c3ee8c42839301dc03a807900f607241088615114e41c4858824722b20ea44f04247936e46fc4d3421193ee27544d1869513d907264e789c3138233cc010410b801a1c64014807702164fec29e882c821700a402d805512f600342858fbd246a0dc438c85df0f12009c27f824704221afc3318015039230c401a828b0216273c4e189c10042272c67986b3280644ac380859d23f2167c46c88eb0e9621ec68882711c22132a085c72d0216252c4fb410b821627844ee899f0d66165c197410b80aa009c02b87e3136e26bc2cb810b1c750726006802900b601547de8211246a091c35f871b0f7e4624a4086ed03920ae40e695268393003435f93030aae07240e582bc8423091c285805b00aa25ec38c86c5042251da123c72f2095084691a878900b6016401a90af09c60a92103c9f7139e165c50d403593b626ac50989c92282283a014c05b00aa25ec38c8029001a13fc2858fbd136e27dc4e789e1062e1f8a014c719006a003402d805512f6275401490c9225d00a602d805512f6270c91a89ef00ee0164012802300ae00a418093fb0eb23e24b1d80b70f82138c4938c4b034900d638c90c9006a00841b885e7040d00d6006805b00aa00d44bd80571c7e016c7ba84ff0ac6185445390b1237e3e242ae807700524fec91a8055004e01d402c807900f6142c307810b13b6275c33e830082171854453907119e645e40ee890c806b1e3c2ae800d00ee00d49fd821120e500d6006807700b6015c0858e371c76302c01a8e1e82171e3c08585631f0a084630189888217003403b805b00ae3ddc8c180358c1e4cda014c05b00ae3732002c9fb042227a47de8a250bc600d469d800d09fe008c01480050e36042c4e9851f048e164c19c42478bc6016c67989bf089a3dc2085c00d042227a47de8a25006a00144fd85e300b63dd402b8e3f09fe158c6799185137d00164fd85e300b63dd402b8e3f09fe28348df88ed0fbe001448a91ab13a500164fd807700f6288400289d30b6a5922002c07900f6001439e868a800b016c02c80050602285a01acfbd144a084400685f7137e042c50687070069042e08589751f7a289410889e9048e1c046708a20848f17dc4df86b3015227ec2f1800d09fe4534123826511d6285c331867d10f62884264872524820cba085cfbd144a1c24085821113d227ec1318265801a13fc2fb915b137e10cc770914c84c708444f48fbd144a1c240858247142e27ec2f1800d004600a433186bf0cfa288439285f701521c6c4df86b310660cbc4e9859319aa0ce2123c05b00b219b432e410b84223ef40068825006b28944fd89e90bc628348df88e3213e23a445188eb10f618844818055004e13fc02d805900ae01e403d849b0992132c8ac843501c2274c48a907f1442285c34587250cca1d2c710810b1dea056c01a42118422003428589bf22ca18144fd85e70bde081e0068077266e3b0a0ccc18b033102ee02d805900ae3de477785631c41012e39d83ff1461003605d8207048e0034131921900ee01d402d805500ae01e403d84f709561424025905910be27a49ff85e51376392c0d690fe8097015402d84f70a1212ac489804b132e24bc35c83f91216381c61f897e8097015402d84f70a1201dc03a807900f618bc1f5804b27fe2884703914113a5098e006820704c6016c02a90c909ee26fc28483ef1265098e10380bb2431003605d82072432091c3bf82070176016c02c8055001a432427b89bf093212ac28486b313d2)))) (q (q (ReplayFast.packedGroup 6 0x142204115800a045217fc00505fd1276002911c88ef00143344453800a43c2227c005219910d600290828807001481f43f9800a1d421efc005210d0cae002832a87b700145f0432d800a0cb2067c005019d0efe0028906877700144e64321800a0c82055c00501550ede00288fe8073001401c4011800a00421d7c0050c850ea60028ccc871f00146654379800a27e21a7c005198d085e00282168673001457f432f800a32ea18bc00512dd0c060028cb085df0014ac742cf800a328a165c005193509960028cb684c700146454247800a4f72108c0052685082e0028c60840f00141bc41e3800a317a0e4c00512c5047e00289e48217001462a40bb800a314204ac005218902460028c4880ff001408f407b800a2e2203cc00515c101de0028a2280eb00144634073800a2872033c0051415016e00284a280b300145004057800a409201bc005006d01560028090806b184c6ca40298e1244c42f183d10f3623a447188a3213e3ff47d288b114ca1a7c25d83e50a720c9c5254027a2f216f424d8020804b166430b402383c6380a006cf8518163dda002cff1004a008c40b8a13001a00a4002400d8046003440b8a1300ee009a014c72912e2019c4a6958111ea3f0c9eb899300f60ff439a91b6804f4cdc03a8922804700940118029004e3eb44aa40278e12009c39a800d102e00a401a80050f56016c02c805500ae01e403d8073130601fc1f283ef0c3e44a4390858d060e0bbc4bf867b0d82157c2b0407f87a22cdc6448979268a261a03dc3fd146101e60068817005200d40118077266e01ec03ac023001a016402a80571efa202435d8d9d0c9638246c581dd1c8900d60118fad0be900a640b80250046001403a8029006a27bc3ed807d139226644ed4035800a008c012881700520c2438483a5006a01e2014c0290d32259a03ac025074a00d40028023001a13fc03a895f00520fac4b386b51fb101d6384830900ea01e6394966e80eb03dc48d4027804a001401187ab001a01dc03c87cf0746009c8db83e500fe0f3404a890900ea247204ac00500b2015c8a48095034200a4495872322a502561e6800500b61f6c49c885d1f6e035c4e5807d2086277203fc025236e003401180050f561f3c013807900ee0e8c02c805700f645241fe892f12aa263c391838d006a358203dcfad121501d6384830900971c8ca48402992be178c2f3895d21862562012c025001a008c00287ab00521f3c013831300961d0403d84528097003400287ab00521f3c50d89f700ea01dc9fd807f139d00960068023000a1eac01487cf004a009e03b805500ae076c99b8f7c804b009c00280290626012c02c805701760e041c380251306042c06b4025804e00a4025800500ee009403e85e32b16263c43c89790d5e04e48568986804b001418980290f561f3c05d807b00b2015c1c0838700ea009c0258095004901ee192807700ae01ec2da855d027208043b9409580520014085891d13ba565c04a89ca82170f345b5402580e6009205dc07506260d947cd4095805201dc00693fb012a4ccc4ea4095805201dc00693fb00fe4ccc4ee407fa246165c04a8ebe80eb009c00280550f5600a43e783250046015c7258e352a32082a013c0050f5600a43e783130096008c02a805707ca441c3db91290e820fbc1f58721004e242c4c7897f28a2191c4c0404b804652c2013c99300e6260c2f18025a6662602011c0250046177c013804b00e6260c86489790bc226049ae871703623d12025d0c1004f009401190c9062e065c4c989790bce260a012c02302f600141f58025009601d493490e511fa420440b802680eb05ec00281ff12e1019e1498924804f0014509896713de03dc2f180268097008c2ef9606804f276c0c6891a804b008c2ef83df004a45944c440258046012c1ee85df07be1c7c006807700ea01e409c81d9018a0c5c2718fd50f16173c999834f055a4fec6c6876f28ed008e013818b031a00940bd80051fe2019c011898103fe2782011c023132615ac40b85f480470fac03f80230c16273a033c9d5130601fc4fb4027804e00940bd80050f5601dc03a805900f201ec03390491222206c48d90d311ea22ac83889230b7a0f6c38b849b237a2432033c17b000a171c0cb890b07d607fc491806721ca23f493187a280cf49a42f98908809701dc03a9412804f01dc03a81db043e076c012817b000a1eac02d805500ae009c2e381971c320f942068f910096001400684ff0c3222942fe8f9d0595012e002898313de07fc84089f711ea3f0c93485f312bd009e0ed802502f601dc03a807900f64124013804b00f201d40ed805700ee015403d899b0f1a0034271862a8097076c00287ab00b2206c02589d513de1ca490291c313ee126c2fd89a28097076c00287ab001a016440d84ff1fb21ad430c90c913b650344d5402787e20012012c17b000a00940138ec10372012c1f88057000a003427f805b01761624033872b00461ec447d91d113a902ee7638ec1001a00143d585f90d821f3c3b68dd280cf001400684ff138259dc45286191385009e033802580ee01d401281ad004e3d8c0f7821e804f00940d58005004e062c1f287ab00b601641f788370e41009e1f783eb120a45b44854025800a009401383e507d6253a013c02502f600143d5805b004e24440cb890b0096) (q (ReplayFast.packedGroup 6 0x69c0dd8e5d1aca039c67d87f5105e523479e854f002e38ac2a292111e8d005e67f853a80033d0c6b2817301f621b40008f4f0476033c0968f40800321b4435880110763d0c6b280e900ea000476b826f022601447a38de9279a38ac1b181a71e72397404b80651e7a12147a094451b5a316c2ae8367002e3b9a032c7f727c100066b28f4300ea00044368f431aca01d47a08065091e04b679e84c12899029608d8f4a80cb3d04331807500ca37a426b87351a1901967a38f431aca03a401d8161025a02942628f4b00ca046e0d68e5c80cb1fdc0328d64816b50446d640a58fee21d47a180e9284a3974a9881ad23ad000643687f701d212242428f471e7a130400080b480a321b4074807508de044c7a38161279a0294715805106ce3b9a089c46f0912123c7a08f3d0846130421c410fabb625a431e4061820218ec13f8cff01f600447a3847b021e37a421a8f1702e60d8411d8f391e820da408d87631cba38ac2b181df22060182087c0111e8e03ec31d827f19fe05b408781110226471c0f18e2b1cba22347a08f4305be0b742b18dad1c96201221ac387005600cc13f8435056610f435f8f42887b359411282430c5a10f23d9c161007a11fc67e413382664b4a29dc53b06bd09e69e9881d0ac6385203bc27900ed1e961f883ed07d22b949338b7a8f4716a4acb478f87fe042c7e446018a4e4d942c686010cd515e62bc873527f51d668ec88b08e8b14bc01b473d87a259048bb8fa68daf031417483590c99133e17e8293080e0aec1ac82e886930d2426746cf8fae4e9a01ac0351b2d19be2508948828319f4363407f9fe223440a087cb00fd17ce85085f48a3b3fc45bc4141a9e614740a0860916b514764b58bad02822d642f388d10f9605045b091f911c6427c87c851d0db6145489588ef0fc223b43ef88e9114625f435986170c3214042f986f915ed17ce1c683d12c821084879827327c905060a088490baa17cc2ae84b322821ecc19b45f38bce2db42cb818fa32247e20a0c84901ae1754069d14116cd01fe2ea8b6f17162de42f0896b1ff62d8a00dc07f155a006c558872703ce050455d818f153a3e9446b8f9d0f62434c1f286d70bea12ac302908d1a2e034c1c78055031a052410a418f956201fc55681411576079c3c5801b0a42063c55c870117a217d42fd86630cca0d14559418f8be6079a0a0c1e71562006c03f8aad1fe22ae40c78a9d1f4a180c46c8ab3216205048fc8aaa831f063c0f3457da0de1be481e41e79562006c03f8aad155e079c54e8fa511b241c485887a307a2156e2f186ce83cf01fc5568ab1155e006c2cb961115721d142f185ad0cc642ec5599191209d01fe3d18ab10a3e079c557855b209e23a4451807f1576006c2be807f0e7a2aea2bed1730afa17d20f3c07f1576149c9b383e50cde23bc3f081e708361cf600d838d0df22a720f3c5270f1e1be40f3466f803647e4ab68aaa8ab701fc55d8ab30ab623b43ef866f0b26147c38d87390f12508c30483190b1519be2f186168ab7178c00d91f924de2aac7e883d1153901fe00d87010e4601fc55793710a2a156c559873d11ee418445196311555156e2ad8a9d00361c8c03f8aaf0aba413c47488e311463e74869866f2a211cf6869957f0be9156e03f8aaf0272156c1328ab28ab7006c391855d209e23a447188a31f3a434ca8886630626156a03fc01b0e461c043c585270e7a23dc47a88a3216247e455591570bd6430c8cf8ab3140e06543a8871f266601fc33347518f1e0eb239ecd4b2891006e55b873d155a56d455c801b11c63e7439087511575006e5588ab700362acc9a287591555006e558873d155a006c82791bf2b7a2aba3a8d0d322411cf655b872115762ac47f88ab900361cf49ba8fe7155d1cf638487070ea1006e55b8721157628a400d8aad0e7a3fc455c94d711ea42c4558875915561e0e2fb8d328e7b1c8455d801b155a1b5c39e872115761cac55887b111ea42c43c187a39fe22ae23c1c75908aa2aaa3acd14d18861c243a8cab319c22a7239ec7210c22006e00d85fd155e1c842068abb0dae1c4428f85a91fe22aec5588ab92b16178c55585f725023a940dd915480371c842068abb0dae341c3908abb0dae1c4428f85a906a6348c00d845106ee24f42fa467b8a3e19ea390c7cb0e2f32e42bd467b8e220c6469142538a2e19ea11ac2530469173e7cc85ce8ddb10342688ea88daf1344888411f852a539a017c02f005602f408f46a3a9ea0752350c16d21d51a660ea8c3703ad1a5614d821717911a0e0b390ea8d0339f4160827706f519a680f8d1f057d1976189871f299a50c460d464b881a4892323c6110b0613da321c74112690b9614982fd080e036c17642cb82ce4cda079c0f305c90ab616582ac8c5f55f436d83f723fd187e1f4858e8c1f08b420b460387a2583c7d245fba0f64a2486945f98e121acc62745d38b5205ac5eb45cf8d724cb22dec309079609aa2d6c5e30e0246c225bd15922e23e92002c005096d130e00284c28b4300143e3422b800a08aa0a0c0050281166600288448af7001446641e5800a0792094c005025115ae00286a2833700140cd4561800a2c6a2afc005208d152e00291ee8a1300148e44507800a16b2269c0051709132e0028f14897f001434144a3800a1a02125c0050495027e002809e8883) (ReplayFast.packedGroup 6 0x3f40818159009e1fac0528f3d023a263200bc0511e8e11d400b40b589ce3d32041c0831e99029624680b4810701447a3808308fe0272041c06f00a213ac7a18e9d23ae07ec0d680ef1cba070c6b280a50106004c6f4800f1c56200c05ac261021e05cc02a40a581de4a72041c00f1c56004c6f481591e7a1304099406f80de003c7158013220237a2037c0511e8e003c71580131bd2040c0278f4d0ac63d0403793e502b501be0078e2b002637a40818159024a204444980511e8e158c7a08f4d0aba33fc03785a51d3a4ebc0418f172b2209c41338eff1dce13b4091809785ae18aa041c1db04c201947a78273059101960b9800f1c56004c6f4810302b215842458f4309e6091c6d68d6503ba29d40524053801e38ac00995e880a33d34028800f1c56004c6f481591d3a50b46d6805303e2519472e4053802637a40078e2b282e03d467b8d6480a33a740288f4301be0394a0b81fb1b5900060e1800080a3014c72e80511d3a003c71580131bd2040c0ac8125100e445c03281c31aca09bc05a406580a6004c0e98065267101460078e2b03ba01447a6406582ea124c0078e2b002637a40ed8c7f00ca3ce40fe8f4c80cb076c24980fd02ea015403c800f1c56004c6f48f172a32067c13f815680a73d3474e80fd1ded00ce0098a091bd1004e74e80f11d3a00cc7a180fd02da503c009401788023d32009ce9d0026003c715810900663d0c07e8f4d00a63d1c2498017027d014e0198f43001e38ac9e9840080273a7440a87f300263d1c2a285411e7a3d2c0dd8d65012e01949fb40138026014c6d6406582263d32029c033008309bc7a140139d3a01040708012808302640078e2b02ba2064400881502123a740198f4301fa05b402793c10586014c77f81e31e9e4f3476b827f00aa12342438f3d1e82010421182791d7a1f4c3248ee70442097a029c00f1c5605744008e9d00663d0c07e816d27d23b9c4058f4f090609cc26d801280673a740808e5d0066037c0778dad00a63d1c0078e2b02ba5192029c1011cba3a7401980ef01ea35946d684ff001e38ac2a28541182e4c82019ce9d037e3d2c74e80331b5a040472e800f1c56511c00940338066003c71581011cba042427f80651d3a06fc7a58f4d03f606ec2a28d651e7a137c60b809701d211e49f080210fe21fcc40f8053030a16dc3d38a1e80a73a740dd8d65007605b40078e2b009e04f40ef87e51e720984178820900aa005424b8eb880673a740df8f4708fe040472e84ff1e96475c029803280cb3a740d38f4d001e38ac72e81090192019479e855d1d3a05b408b81bb1aca025c09681db010504b67a58f47001e38ac04088150fe6044c9fb4117837e3a72064c0651e7a3a742a08f4b1e9a15c47a081a7037639746b28097098e044c16e93f680cb15147a680531aca3d1c2ae8e9d0192045c03280f11d3a003c715815d0212020440a87f3037e13ac7a58dad15aa4b0a08bc60b016d04060d38e9c81933a7406480f1834e3972064c1db1d3a05b40078e2b01070774a0c8dac80cb3a740df91d680c306a472e405383763a72019cd65098a03a488a9424802706ec6b2400f9e9a33fc74e81f702ce4f1c0078f17002621849e78de90066040408b815f0a863d0402980651e8611cc03080830ada3592030cf1704ce09c413a826d021e3b9c77f8f4f1dae018479e408381d21faa032c57527f615e4378890080273a740fb80830026359407480648027020c06480131e8103262798dad00bb03940ad401380ba3cf474e81f7001e3c5c00981c3037639746f48f471e96058c6f0806585963d0a02ece9d001e3c5c0098083038606ec72e8de9020a3d1c02e8eff25e62044449816700ca3d0c8eb80e5290636b47a7849101e101960fb82ca80bb37a402e806b18de03ac032409d89d63d0a041cf471d3a020c6b281bb002639746f48105001e3c5c0b1809d1e82014c23a87eb04e209b477f82b31dad02760098e5d020a3a7407a800f1e2e058c0b384f304f6017c3f5826104ea27ac7a74083801e3c5c7a381630026397474e816703ee020c7a0858304f64b6441581011bd2139c7a1813309823cf4096810f0fd5020e007809d0026020c72e409d8026397404b800f1e2e3a740b3827104ea043c77f8f4f06d2078c7a140839e8e00ec78b89a5172d004e0078f171d3a07dc6368203034e15746f181a91aca020c0d68dad01c20b2c7a58f471e86475c262809c801f0d9c77383631e72104c6d680131cba078404c82cd1d3a07dc1c880c90ffe20e4134805f19fe19ac65f8d65037637a408282111e9e003c40392f328863d1c7a087670aed0e4607182c9a5663bfa108cde90ac20a241088f431e8e03949f242699d3a07dc67f866b0e3e059c1348f4f05924ff2009c4131b5a017c74e81f719fe19ac38f816718da080c0d381a90b060d9c7a38de91aca3d04773816108ea004c130826907461d947a7401381c20e443f5883500264c7a209c2511d390da66ec8f3c85bf13cc6d6410f9e2e09b40878ed685bb1fd4432944c84f711fc0adc4e71e85055e2098014802f055c0ad815900aa3c5c6f48281002d09be2758f4c821f3c5c67f826704e209d47738eff021e3d3a096c05300be13cc7a0411381d20384032cf4300a313ac6d6403fa8ee33a200bced704f63b9c1448f4f011e01d400a803f04c2))) (q (ReplayFast.packedGroup 6 0x1e2c3b0876d18460bc42e5809e81570c6c37b8fc9078214b4055420ba5661e2c1ad87a105e2027c2e485cb0b8618ac10582d8869738043358e9a854308e43b586c684eb080c749424183fa402a11cc50d039f143c03c4119895e12c422540f9881a0a4cab5407b990e3902017cff107ba00bc11c842f062604643c68297239a09d41e286450f9e01ec36480ed0d4203e208ccff107ba00bc11c8241085e0c4c3e781cf023239dca66864b16ea0bf42bf90650542125413e42a18dd203cc80a41199fe2073c017842f0f9e0f7411c8325072e0d2c05a840d040604646f78d0f06d638d429786c92566234c15095188a5f339475440b5a93215fc05a906482330c4c38f840d0406537462b8d0f02320d7a0e7cff1005e10bc3e783dd0e7e073c1cb852f093a19d46b786c28a5f3fc40e7842f0f9e428c65c8268839f1cfc1898e77299a5994814402f87ba1be42b8873b0f8a54743c482390e3e25cc60d9029069614bc38f802f03b2073c2e1898a805f08e4875802f00b115c67f886f9047210bc1ee89730a5e15c499b90eb043e03bc36491f71bae13e22b8c2390e761be4a8e878907ba14bc38f81390a42262c0e7452f8f12028402c442f873232a213bc42f0a5e09da0e9c71f027217bc8e781d28adb0c74a904065863a01922a7c3090efe23dc47a912521621a3a25fc73513b20ea425f4543889a42ec2fb86bb105a580a12cc2590f2914ee7c48b491efd14c63b194da8827234420945098a36010c31b441987ce1062273c60b1d8d136e1f5843b149504967f087b0820b04144d9812489af0a346ad414d830e04c40a644c78c223b1a260c27f25b512fe4808d0d00f1129633195ba8923063423b448f96a610d652e8bc082d705ac21a448b98464082101c06b0405108e2118a4907d22c12243c7cf0e721f1223dc5930bbe184c11481f91eb1007635985e70039043e2f5810e88271cec3e095650f121c7c37c83130732488c2f684130a6a11ea23bc5ef17560c7c18e847688f731d41aa44798c4645f2239c18d283d112e1808baa88831c747f28195060110f63a08ca088730f2c0be83e90b7509f69f7827d0d15079e1f583ef03cd10d639a8c1a88470fac1f88a3888271cd41b1877511aa0c62200c3dd00010ef61eb8000875f3fc454b439187ee05f42ee43838e4e145ca80966886d31c9c382830912ad0d5e02782d286a304e490083358152154a186c49501fa0152178c74113e10b7e184870522490b7609c83dd03ad01fe03f801a85af031459842cd8d665672165c7890c650b260be83cd1932238c85b86930d223ed2126c38d1655008e1268db10046361a152c47f291d06ce0d881b285471f9c32e4279912a456213bc4b1006d03261e680c8849f1c44611873516ba1dda076c0ed04ea1b22076c13924360c54b0f80ed0566073a076d1bb062a587c81082750e3e1e341de80ed06c609e41518ec70b021f6427b824f054a12a49f68276854b1e3438f83150b02418a151c3152c3e0a8c15981d885471e3429880f884f30ef418a8ec706ae43a213ac2a3054a09d4a598279052e3104763427b81c6347213cd4b301fa4cdc805827884eb0a9413a827a854b1cec18a871f0f1a1e3c31442a38f1a18ca150c7cf137509ee85f87ce84f304d48ef4277827245aa13ac3992c3509be35582a30542100a134c395072e0152133cdef066a3b6212fc49d0d91091e28f89d0846b147c37142258e5e1f2cab4422191d223dc8d44211916a461a101c4d12a82296a0f1c297295207860d495ca836706cc04f400b88fa002a0cfc7110c5214d43bb415b99da44dcb418bc282af12743624035806a366209fc60b1a5904f669788f51f861e5c44e862e82671cac28b91a511c61e743468691231504b63088f88823b0c04314411b808a0a940a0411786720682089d07b1106461a087c4a5097e16cc8b141018746432c1a840f98e3e1e8473b40f19afe382a074c7071261037e296843081931acc24d85b8816b03e41d740a58dce3c8a019c0c5006502763c58600812f0f2c30f4083aabe1b5a040c3cd2b8d01460628050807b1c6c01e401784ee005a037c703200500be1ee802e80d70fc48884065852a08d2030c51f0b210176afe850880b7148c863405380f239e2026c04d18dd01462fb8440809f16c42d9805480832c4c5aa8631158900f622584a31fd900ce02d8bc72365005e68f8359044a112c3389016802716a43c48ca50f9612ec1ad830c801f1ccc7b440019d3a01447a3800f1c56004c7a685631e820b7c0288f47001e38ac00985631e823d3402e8000802700040078e2b002e004c6d680e103ba01846b240138002004c0d48d6501d20102009c00100d601447a380131bd239747a68033038613ac8eb93ca806700046b280e90139005e00780331c5500060078e2b002637a40818159024a01447a3800f1c56014c2b18f41002e3d0c7a6847f002637a40ac803d009e33fc406902f00023c5c1c1826704e209d476b8ee71dfe3d3c1128c1d09da025a000c00f1c56013c0098de9007a05640288f47002e3d0c23f880d205e0984403881300a6158c7a0806f1e9a475c74e8001002a09cc7a780652761014e0288f4700de005c8eb8e9d010636b40078e2b002637a40818053100e204c04081dd0235005e00780511e8e38ac05a8f410ac6004c6f480171d3a) (q (ReplayFast.packedGroup 6 0x2d320b0c02516ae0d2c38085fb1699024e5a582210a32024a082c025020a2d5a049c34b004a2d5c2228b53068205840498af486831c8c47488f7234e42da049c8471146024a0b0c025088a041e1ee83c28127292c0128b57069611145a987010e460e34b208fa30cc6120c0499373020b1ae4172801a8127164c0128b57069611145a987010e461a3434886af0f5a2d3c47a871b28ee4c3c83890b1045a49bc2ad83410676177c090810702c24f242a5937f0126041228cc221004a2d5c1a58b4b088a2d4c391843b235e23d48588a07169e099457a838d16d508861108519169508861a5802516ae2d2c2228b530e461c04110886f0792334c1328ff7169e532c35781e720a111160128b570696146429a802107722d3452584db24ae34bc44e88f5216211142ad45358a3200945ab834b088a04ca28cc34b0bc62d32222c3c92652334a1c5c869003500961a5838b004200945a98701169a165c22285d5169511162f18617114e41c48588758804b2d340128225169500961c580210e5e0d2c2f187cb09760ce438883e5169e46fcb3188eb11c623b447788b51176427c3ef87e11162009430b86970b2616546718c450ee20e1c2fa86630836107c3968651298a0f44075895287170e2c0098b5287170e2c5a5878906962d342f1942307ca18cc1a5870115ea334c1c69566871712ac2f7945c867f1c6c1bc42918eee00ac3b842378d0a08dca45428fa33a11141034045808a2cb413784b1030a2dc41e6804508022cb20c2c04507762cb2022c185096201144b283d102b60a3c38883d720ba1bdc30880a91e910a3e0228627030b01141eb84b107a20f0a022cb710a6a0a3456e85d70d022dc429a828d15ba1a4c145830909620f4438487991272465447588a7116a163c1c3838b10822fec02287950f3a2fda022c4b107a21c2429a86930f3223a4423868116e20a3c148830913c6279c33885930b522fbc5e794ff021a14643ea86cf10460cfc0c2804502b6185a3cec71105fa545433194c5045a193415c94c9017a07340e3854a8f2b1c3c33e95148b1f12c41e8858f16e11a0629a869309620f445ff838d216e23bc3f0841b16e214d41468add0baf0f941f490fd01b62a0a29acb71061212c41e887090a6a14e442890e511de1e64503879b0d662fdc2ef8ba7108e0eda29acb7107d20f9c54182e515b90116258822d008a2fdc35780c512ca19345b8959d15b90ee63058d2484df10bc7fb407780ee07742a08f8704de1f2c10e81a71edd09be03b8f8701de03ec07e884283bb144c03b40bf9cde39040ee8dc080ef05b42a280bf282e06f40df81a7037601dc2da949f1c3a122409c813104de0ee41b883c39fee00021dcc3710eca3fdc1a48c170972334c24782b1069509be13783c280ef505c05f83b90eaa55441dc876d009e16c40dd81bd017e14d4415868100ee0dea29ac1bb037a526405f81bd037e069c29a81390b620ee43ca876d0f3a3cd40df8535034e175c09880510f26223a3cec4150bae3ec40f38348882b3c0420a8f1a8f2b05b424e479382b60fbc03846bf8e124dd21dcc5471c9a013a0cfc34f075902fe0de80bf282e07e40fe8303065d02fea0b840b282e06fc0dd81ef03f207f419781390a8a384c83786890b261b1473e8755108613fc34481db033e02fc3158f1909520c0205fc3e507720db497080bf0eca0d2430d88a51f3a1ec4869872b0d7d02fe6b18f491e764b046d540638e221c6c03140398bee04e490980390dea02fc3a2c8f303ad125e24b817700a900163c58745000900ae015876d2665121e7f88486849b3fc412644b99fe212e2020cff100810d267f883488e2b3fc438a43ad9fe20eb23c7cff122311dd67f8879287433fc41d047659fe255ba38ecff121c501c67f8807082b73fc40ad470d9fe24112378cff1143d1ba67f88d3e8dc73fc438646d79fe2582a35fcff125611a867f88fdc8d1f3fc479b46719fe240da335cff1124119767f8891e8c973fc460f46459fe22b6a31ecff115d918ee7f88aa88c5f3fc4567462d9fe228d230fcff117c5184e7f88b8a8c0b3fc45f646019fe22d8a2f6cff1160517ae7f88bfc8bbb3fc454045cd9fe22dba2e5cff1179917267f88bf88b8f3fc459945c59fe230322e1cff1182916ee7f88a9a8b733fc452c45a59fe22a522c8cff11841160e7f88aee8b033fc461345799fe22eba2b8cff115c514be7f88b8e89ef3fc461244d19fe22f0a258cff1180112567f88b4688bf3fc4523444b9fe22c7a21fcff116550f1e7f88b3e878b3fc456243c19fe2299a1cbcff117490dae7f88b1286973fc45aa43239fe22eea178cff117e90b667f88a90859f3fc457442a19fe22ed214fcff1167109d67f88bdc84c73fc45c0424b81ce44d2015c02b0ec21db42f78f45036211da04ec31d2b1256a413185cd059d01ce039967b04960f1c25784b1064600da015c239073a0a8404e802b095e1274302820b88ba13d2015c44b0f1600ac25880ab83ca18aa04ecff1013a0a841ce82390f961e2c3b0876d2566082c05b80ab075a10fc74d85c50b8618ac55f8c2305b20c0414f827485b3127422e84f6813b3fc415087cb0f161d843b681db2566082c05583ad06961d843b687cb03b6082c05592b3073a1e2c3ab88f305b20c040ed92b31d263a6c26885c705fe027c22f809c85b3) (ReplayFast.packedGroup 6 0x2461e8807f022e02440f18221030a05840d08b09162a1c043918faf1f65061603f83bb0442078c08b83d1032602441e881a10e02452c4718f9d022e01fc1e4822b030a1c8cac0916d154108ae04883d103421c048a588e3213e01fc7d6817b21b9078e4b2807e83271c342f285e71645024603f83c9214e08ac03f83c9052e0a8c04894172016087c0b381e30d7a3eb40d482bf0f2a1702048c22b05da1d7c3aa876d079201fc14b82a30442045c3c68fad03260df431483210a0e15bc74a809086431db430883211ba50df618d807e86430c0c02742ed80fe08841e482ed013e02a429a42ed879201fc11082ed0f1a19ec7e543058a1a58b2176c2970f1a31041908ca484570f2403f822104560bb414b82a3009e1c44313809f01521bda176c30319023ac2156c469013d0a8e182911a845708cc0f182fd0d064acc8858fad0ef206a433986691cf508865bb807e82c30eec03f411780fe0f240b0407f879201fc08b81d3827217bc38f85211f2e4ccc18989730fce2eac2da411784420f345b3807f04ca2da43838117229a46fc66b8024822f0f3403f826504422da40e98139022e0f2447588e3116a3e74769801b22be3fdca654221844208ac0e983cd0bee009408b83c920c2434c76985f500360a4ca4c82fd1082070c7fb86c91d623b1c275860b01f20bb2115c3cd044217dc01281d300fe045c83090d31da617d400d82fd04de268400a88e708221ec2110c07f022e09bc11083cd03a601fc13281390e3e0f2469d964d005a00940ea90610ab23e5c7698429071508861e685e32ab21c720e9c117079a2dec1e6811700fe09945c18221237e23b43ef81d28443179c2f1802508aa01120e9c117079a01fc1e4964d004a179c0e98045228e4cca0e9c2651706593401285e70e0e452c471909f11d621ec09c915916ca074c27f850f099210cc1a893c30b5608ac7fb85a10d89074e1328b8302721c7c0e98c69045a3e820e9c43306a24f0c55285ab1fee097a094c78b12e60a8a08fc7890e3e1cec4b9898b074d045e08f83710f1201fc1e683c9022e0094217812901ae2d6c380813922622d9c999852103a617bc8f8857d032207641568fa0825301fc1e68117004a10bc3c483c9025200b40eac1390a4614941be8058823f0b2c03f41178f1201fc1e481170df201fa08bc0c5023e17dc09c874500b1024e1f6801a80ff0f341e88221079201fc1a487650bc6024c57a80c52ab6006c76988f5115642c40bd85f7209e07540eb9113026205b438d8449093a0142049c76500fe0d241e683d104420eb4ac581e705ca108a03fc3cd07a22becb2683cd07a2088408b8789004a01fc898940315ee22dc46c87390e321824a11851f002634b404981a10bea0c6435b864f0e361994889411780d21c0408b45358e221bda28cc71b22b614dc31444db8eda4fd46088ff6847708ec03a84838ac21b1211dc21d02e613ec11d848300ea1b1a241c4fb090a1b1c95981db09f612242a981bb1b7a088c6ba44598376070473b419b8e0619942fd4085811a02142d7819a888b0f3435c844f19b6238c366879a879f24e447a83cf2556437c7e343e39b8e06fc71f434b87c623720c5c45903162d841a58be50c3e068458e844509062f6c3578919159a0a4c17e83eb11862f7c7c890d109d23fdc364448383162d841a58be50c3e111424180210d662464566819d2cba2f7a241c34b17ca062c5b083eb03162d841a58be50c3e0c2422294910e5258145ef445986962f94222818b16c2187c2418acd12321abc22c448383162d841a58be507d60f74222861f267a52645ed80c119122f7c189897325d23e4411d9212888b062c5b083cd0c3d0d2e222834a88b31acc5ed8fd10041111606b818b16c2187c1e685d5179610162f1845886970dc4539418b87ae553c22280d70316187c5e585e30c223fdc7d684c7035a3e220c5c4451796035c30f818b080a52c41a5444596ee065c06b844511c63e745f28ed324ce2b32227c28d07ea1ae43d744458c3e52c458e914d12ca00821a5cb1d0342178c1a588e3229a1e6c01083cf12ca2d821a5cbe51f3a434c5ef829b1da62b320c7d0712162156a076c3d501d904a637c83d1079a0f242f381a123f2238c476909f0fbe04a4110914115ed04a60d084b302c2185c2cb8b17004e05ec09441618bde0d3a049c3d11fee179c049859302c2063c0d042218ea22be20b0c7890c85024e39c8609212501a6384870715f900960668025085e2d4a012c34b004a2d5c0348a4b012603343f3802129ae23d4858831302c22d3c50383c912b617ca0b0c09302c203361a58cd315ea00945ab806909b6292c06680930f162d34110802129ae23dc47a88fd114642c43f08fa5140e1e6c20d8b53169e177c1c3873508ee20b433e8795032a1514227422180d2292c0128b5709b60884b27908122422d4a110c0690696334c57a802516ae136c47a88fd21621f84503841b169e0e1c1c68b53020b16a43ca406981260d2c03483c919a6063421780930fce074a034c0cd004a2d5c04980690e561c8c01087a316a50336049878b06961c043848b53019a2bd2034c34b004a2d5c08287ad11ea42c45038b4f01261e6c2ef806909222d4a034c105004a2d5c3d688f71146024c03481618fce0d1401086630cda05842fa406981262bd403480211f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x117c1d085bd090218b445d82fd052621042d287110a3e16a41b382e905d60ddc1b191e31a450dde1d28423092e0fac1d084811176117c2de862d1082169439485dd06121b4c388851f0b520d9c17483770d6a280c0bf8181287a22d43ca951505b2198c25a84bd8e1614221bbc4970e6a108c46d86530cc60d8c370831886cf1cd412288db0ca6198c1b386e106ed12e621183e507d649342dc44af8c4e16e224bc5dd0846349c24b869f0d2e126c9b083c111ea3f0c211842f12ca117c2dc83eb0a71125e24b8d270bba108c8c586b90d6a18b442085a4892f1bc424b89650b71125e2ee8d270a2e108c39583eb0f6223dc24b842f08bd125e2118d270e561e0418489f3230a0b62249c4b30846177437891f489130ba43164483884e4fcc8bf419f879217bc0cf446f8d6659fa234c7010e1206821efc03708ce0f7a224c58315b22b9ca5b8ac2882b0f5c1e144138ae219143c883c4881715c45698acb22822b02202c07f08091006384854e81930fa4064413d87ee04f21f1c07f11850e8e38d85a2850b1e241424241832609020eac3dd03a90d0603f8340872b01fc644416f82de104a1c9c7890fb10d960ed8a08807b023401e432f80fe42da087c10f232d037e25780de8643355476e42db8bc60c82162c07f07850a963a08ff484f701fc19b4267832e08aa125d09b081907b61f48fb683a70d8c7484015802a00020afc3dd03a504ae2929452824f1c8c395818a81cf0c6c352403b80fe1002019c51d07d6170a00acea901ce0f2400a8033034e06b407d900b2216429481040339d52069c01d8033075a00c4073c1db035207b402fc3651ad500ce6f78015079200cc133833104fe090c78e8ea900ea4e5439a863e806700ec1d6807f006606dc06282411ec900ce01d8def1ad63aa402f8f1d075a005403f807502e606b48758f650482061c019405f802a343c0af8ea9035a3d9402f84b3025620343fb9455072636cc7ad896109ca0b6a02fc3ad00fe090201dc3c91f9500561258015065e35ac0938ea900123d848058ce501de3d6c6d9827b0fea1fc43fc87f3222e221423f805f002a039c01d92c505ea0b1428287b3054a0d9c26283e284970cbc0938ea9043a092c7b34365844636ca125c1db1ad600ec0048f6102e600540f881fb03ee398c02f8db31d5e38d4407815d05ea0b14125846f13e90cbe0938ea902e60d0c0ed81bb1ece07dc1044127824e3c72144c3cb00350a1639d853084ab01fc937424186d610fc2f085c6813b1bec04e42099c6a4ebc6f741df9cde077c720415981ae406c2f585e1157903f620a8f3481eb239478f400981ea03f4249807902b203d4249800925ea0824aa98ff6841303d42b5848282b34ce407ac175041243ac0ac80f50d9508260ac8209048203d4113424182b203d41208e430d950906104821d0b4e09a2104c20925ea056463c423b80fe15e2104c75b02b203d4686821d00f107861f5826283bb1e3c00d83ef0a5d056600481750eda3fdc26d821f2aa601dc82092f5231e0c4c39d955703ee07ec1c283dd21fa347c7d040f585120772004c0090eda1dbc104817501ea05640fe92b5266e1b2a0acc513065d03d614286c48013082400487ab1fee144c1208c81065d002600480f502b23fdc0eec0110d9100260ba93fb2b6200220acc0bb01eb03d438c837123e102ee7fb86c280130024104817501fa124c99b850b048202ec7fb83c302b6071411d40bb82ea0dc499b4009817609040048209072a0cba05dc21d001203ec38f820907320d6c1b2836123e24fd43de8773048e1aa412a400981ea02ec00480fb0029002612080f521ee0d840ac874300f212247798f8d00123dda0acc175043e33141208e43074503d63b684db282e102c7fb40bb85e643dc1e4820902b2022407e80f5272e1d9c3ad835b06c208740ee86fd03c202ea0eec3c923ee4a8ca70840d0f1241cc3338f2e82b30bcc10481750482331410f81db089207741b08dfd1b823904779815916bd11261208cc502ea087c2d483a383de0f240ba904107461d0414082c100ca06ec05e897709a5033625c83cb0199108e08f85ba88270a0471642898512136c24b43bd9fee01fc1de441180fe0002133c26700010f462f782d3099a06c426141b3834e06ca08fc721023e349c05b83af0baa1774b2683c10de23fea1e6d09f114a46b208fc60916ee16e405b878928e60ebc08f85971a4e53cc319862d2a96117a08fc3cd28e60ebc08f870304ca0b6208fd473075e0f343c486331a4e02dc2ea85dd16ee04e41e888d920e245641e085f707ba047a1e8c6331a4e1c9c18984d50e990f361e89473075e2ddc2dc845f0e0a0f3416c94f3071a18b49eb865710a208b445190750c810f36a3983af08be2ddc2dc80b729e60f3431643d1a8e60ebc5bb85b9016e1b7c38f871b0f8a117c16c83cd081218b21e6d3d710a2228c7d2806f1a4e34b42d24073832e01ca1d3d0d31da612f21c5c07f031e01f447a944886fb02dc84d87ab04060c845278445145d0c8603f818f185d01ae035841b064221741d78a5712720682190c72316d6358431642ed945a0a74538422b8bde1c4a110c6b30bce44220f1c8ef11fa3f1a0c2c89f11de156a0b0c07f0d66285447687df0bce46b208bc17b08ed02463e5841280ff078c08b807f07a2061404883bb0e19) (ReplayFast.packedGroup 6 0x178c08b4095812a047e37c8789023300b40ea4095816e001403f818521ca178c04a811787ce251c61a86db0da2327c24d964d14750256a798a27016e001403f818521ca53cc0c7885d0e7600743e283e50a720a2c1c9809500263edc519400f801e001403f8001003a0f7490c83e50232045c51f85bf14fd045e08c800f24320f944688005022e047c2df8a32823f0f9408f41178232003c08b800500fe00041ee8789147a06848a08a3b025312844fe8d7a8233003c00e811724320f94002807f00020f74468873b0f1204640948a3d07b602dc521827b0d5e1c1c5038a3b11d61f6445a82a882530074007873b11a2001403f800107ba045c90c83e50232047c002807f000202dc04a8393054e35ea08fc005128e178c05b4119800a28fc51794a50d5e0f6c53d41178e32003e00e8117019e29245418119001e0c24002807f016e178c8fe88e31ffa30d451b82931f120bf46184119801e001408b80b7003a34ec2f18045147e03561f583ce801f001403f8001038a32bc002807f0002071400e84c7000a01fc0008117039a177c00e85f7019e2924534800f23fa1acc65288e91f06211c08c8a36819f02dc00283eb00fa0f3c51f400f8dce001403f8001022e17dc0e581cd0bbe292453491fd0d6623a47c18847146e0464007822727860e741ae80d5019d04665248a99082e08b432641178076001207fc73b0e6a3fda00ec0ff003a1cec08b83e52b05045e07180b7000a115408b85e7145652943578a63067216fc5324117800a24e446c83090e120c944a3919302f611dcaef85ff0179007622a801d016d012e184870900fe0fac025401d81fe00141d280e304060f3c0028a69003a28da07fc005016e057c2ea84551476179c0028a49088a038c51340bd944e28cc7d28a2c812b00145168a2b066e28ba00cd4770e3608b41238307067500162118005075e1c8c05e80190972417a00cc0950c5a108c00c85b907de0c6c00283af0e462594acc8fcd078205ec2494095803216e43c688f7114600141d7842307f6025422f8c6b0fa2579204ac0192ae216e200cc019012a02f42118005075e1c8c7ca83eb08be03fc3168423000a0ebc39184932abe0f0207fc095084600642ee88f9017a046416c87472c9a0f0200cc095017a00642118005075e1c8c3f38f9508bd038e14988be812b00141d788f7012a198c0718847003248dc2d2866505b2183ca3b40e38032147c2ae8005023e117c189864302723fdc36282010d863b8c0a5850d01fe015204ac8f71146108c00283af012a045c31185a50c420b6400c851f0c8619b461440958032147c2ae8005023e038c316812908be0c4c32181391fee34f46a0820105f6052c2ba81a3012a0d42094c42311ee228c00287b5075d045e3da845e81c7108c47c88bb01c6169446588db11ee0b0c1fa82490032147c0bd83a50aba108c00283af0e461e0408f866b0cba3f4c2ee818102fe045c22f86431fee44f208bc8a30e0a0b7c3a4851b08ea21ca071c8f7114623e481a80bd0032108c00283af0e4604a41fa907f048a413446f80e3254e1ffc00c80b708d6108c00283af0e4619ac32e957f022e0b642ce859f0db209c43f441298032426c31640bd8032108c35c86b50c5a426c2d24019884600141d78d2700321ae435a862d0b4a067497482d90cc61c0c05e88f7114641ec05b41178e7e108c00283af0e461964331866d0e921c0c16c40cb807a128c02a947704fe1b1a00ccd2701960f042118005075e1c8c00c817b0f5a23d483880b90bba456405b40cb884600141d787230f5a23dc443801902f6430c2ee8d27000a0ebc08f80b70c224abc22895fc8033349c00283af017a23e447b88f5206a41c408b82770bba45e49bf89850bbe1a7c34b869b0936127c1e080190e060b6422696208033108c3c08005075e1c8c2dc85dd0a2e228c443866b0cba4494188830f0faa1f5c00c87ff1142206443b81290c921cfc14e866325d2196c3168775048a0b4416a80e301950a763a58749135a166a094c423000a0ebc2d281290bf617a2094c5a5000a0ebc332812884ef045c6938277053a428422f429d9a4e02f408b82770b7223d47e188f71146108c00283af0612137431687d125d109de2d280b708461ad42dc8005075e066c094c2d90233108c00283af0e463e54132845e822f047c1338d27017a045c21185a50d6a23d4838811f0bba3fe49bf85df09360f0433786111a65045e3c68117077e2f4208bc0bd11ee228c6938005075e117c7d280b6817b108c00283af0e4602f42dc90d30f5a169435c829d0c5902f621180052c8a0eba002c377074a047c002840d05d602be3c5811910d100161bb80af08be0bac3c58005070e00ac05e8c710c5a26a417986c4813b045c7ca40058e6a02f44808711017a0ddc00280af08be047c1e482eb0f161cd42119515115a174c693837f0e5602743188c41052618b205ec377000a02bc22f842307d60f2433186730b4a1ca42218631048a1222057c735194e0baa002c377074a0bac3c58735023e0bbc22f8399062624d40949221070214b4814856d040e001413b840d05ce0b8c05e80ae874314841e842ef85d61cd4352837708460c7418f82ef0b7a18b2177c2eb0f160bbc434437786ee16e2073c73501cd0dde39a80e705d7125c257842f08460fac1d284970e6a)) (q (ReplayFast.packedGroup 6 0xaf40db81af055a02c404a819700ae1f2c3b680b70c22374a05bc5a900ad02c61818057052e0a8c02780b10636015c3b080950f961e3461180a9046a027a058c78d00ae1af4997952b049d025614b82a300ae08cc0d3877b0352402ca0b8683057e1e540a340918a4a47aa02bc3bb052e0f5ca3a83d7058a014602b80510e460a5c8478005235e0f5c4b2959b06363f340bd916d11ea41c4209831b0f1a015cacd805107ae259439182971f9a18ac24c8095087a1bfc3a0851f0d7223f43f088f7114605ec7e483e51fee02448e182411f461ed42c986630d8642a4270858681230a5c02b959b1fee1e3431583d700a20c6c7e68fc907ca0934048877d1d8e198c854409591ee228c04a824d087e172c38288f10c09025647a907106363f340bd896526fe00843c88d2a80a30ef402b805111ea41c47d6817b2b3617ac4b28abd0f22035a02bc3bd0b0212544b283d7071a015c7fb809507ae0a5c0588f2b02e60402058c1ad1f5902561de85810b862594268849507ae0f0c0cf84b1096e33047fb8057071a3b0c1eb829705461e3418d908f22da3f2421e8fcd014e15340db81d306410246932877a80d712746e940578bbe0d3c0ad40518636492c1f283d722da0a5c847832912ca0c6c92583e524c63f340bd83d722da0a5c84780052b3230649168448803b17dc06282bd00a20a5414c93070262152c0eb81d9030e4ce200cc019003a0014287850d1902015c025c38f1c3e4ebc6ea4029ab6e012c2b8401d83b600646728ec680331aec11c850b0d8214342878ff70f121ee4aab836125c209a49be8409000a33940798891003206d40d881b91d9600740e488bf13161b94750401d9d8222440d88dd10a1606d46a48e7f1d8a09cc2869481055611b47ea803f00e23ab423e880301e1006600288911d360eb43b280cd131600c48088019290211b46e7853f1d8209042f385e10796173200cc2b90e36212a009ccf1042a0012001c26d0005003e3368344800b001403f8013001e10545bb800f816e003c0098a57003a28e400280190cc601ac0148a4d0c0616b4529810f149d00a6007802914b6007451c801314ae0e34002851f0122095447488a30e9e59042c98725068e17d2035c0190cc6003c0148a5b003a28e40098a57000a0094359873d0ff61c9c3928593149a17d428f83468033003c05b802914b6007451c801314ae0e34002846900fe01ac474884711463e94526801914a633acae64091800a177c2f195a5149d01ae007801314ae001403f8a0724de294c85d86e2805300740078a390026295c002834111461ed433187ab071a01fc7fb857f00d5004e00280b7003a003c03f80910f121f2c25d872f0002004c51c83b5076632943528a3d147e1f6419b8a3a802702441938091000a01fc3e580010f1202dc0078013149a08945278129005102460488711000a02dc00780b1019e29342d480950bbe1b8c2f182050882293a04ac005001e02c4048810b14a61abc0678a4d0b52147c04a88eb11761cd400e8a390e121c4405e82910ce617d41f1836707ca0ba410140bd801e033c5268005017a02da085c00f019e29342d487350e22001405b867d268a0a4437180bc81631c443c6810b0cfa20b49a2831b0e6a189c5d586f70a3214cc32f86110de202c49978df902d24ebc71e410b8122001405b801d0636189c5d5810b148629ec35f8a6e8217001403f8707140e238c7ce90d31da60e9c9ba82ec81231c4400280b7001e01fc52d878d0636189c5d586f714ee011408583370fb229a200ec0b7000a003c1dd811714ae1c040488a5b1fee0c4c00e8a4d02c24dd40128341149e007c45181392142294c2b985f4803b0eec00e800f000a1f9c3198a4f0bc634ea08bc00f0776024452d801d019e34d452640cf812a238c7ce800f0e565604869801b108217d204ac005016e003c03f8a071682294c9a2802481230eec00780950122295a04ac2cb012a001419788ed0fbe02dc00783bb149a1be42908a4f0bc646b204ac3bb001e001435786b314a63f44012401d800a01fc00e8095059602dc2ef800f000a296c2f780bd949e0df41c540958bde003c002807f016e00745268a4f066e17dc012401d87aa00041ea83150f1a04e400e83c30e761ef4085832d205a1eec74d401d8f9602a4245400f812a003c00e8ff7019e045c05e8044822f045c05b800500fa178c354807f031e061445390e50296494c47588e3116a427c2d490f90db630d451b814109fe18620a0c2fd000a57940a0876b0f3a2a4a0a5c0b7000a01f4b268a68822f02dc00285e300fa377453b827b1a6e17dc53440cf801e02547fb80b7003a001403f80cf1506045c652826f14ee292428b81850e120c2464f90e5093230d44348a36822f02dc0028a830bc601fc183831d063e0c4c52491fd11c63ff461a8a3705260c5a067c00f012a007405ec26f019d02563c4802d012a075437c4095800a025400e800f0f9629fc3c48a3f1b0a02f45178409046231ac53e95e519d61c943318a7b0e7a150c52f40bd800a0f9c4a394a50cc21bc4357822d1f9e29ea04ac00f012a047c08b87bb0c1202f428b8a2d029613c487e414b817a145c04a86090f12047c08b8869145902f604a8609001e047c08b800500fe02dc0c788d90f121f2c23480bd193e12644344117816e001403f818521ca) (q (ReplayFast.packedGroup 6 0x95447188ef0fc2593401f804703da00bc591403f96ce00fc012406b881601fc0358116809b1c84001840907fe0f94016873b028e013406b80638bbe0014aac80710e3a018c035c28d0e021dfc29c83092b3a214442a86b3113a2e7c1c18020809b0ffc2f3804d081200b439d814700cb177caac807102b2552c031c241005f0c4c017403f88e22d6a016c07f0f121c64016860928461024696851f01de019401f80f30d5a119436383790e36029a01fc7890e761824a1180610a3e0014182849d1d3606e40e5889112ee0c6429f854900c6317429484e10155002e28f87bc80071c84001800b0f76060cb26800b0c12024439d8147000a047c035400b800a024439d81470f1253cc3c1800b018e00fc0b0806b80d6022422581a1087e00c41b5406b81ae1814695857106d2171a01fd4f30e76051c3c48633011a0fa43c48089025210fc5f9817d23e5002e00594f301221cec0a387830f8a1e24002803f0c66018407783050206022421f817d1c9e06e4035408d8112171a01fc09129e61cec0a387830f1200140448161007d022604484390bd6552c322408986120fa41c685eb0b06040455e403f834210fc22585c70c0e0daa005d4f301221cec3c1800507d2019406e803f0dce1c7c38d800b23e21cdc04684fb0a0602242a98381026e048c87586c6811b143499b823d2c8d002e1d2806529e61cec0a387830f8a1e24005850d0d821aec11e808d299a1e1c2a9408d800a3b0444880191d5a39fc7628071048223cc0d281111d1a0e0417b82f508fa37441ac88031b89002ea7983a50e76051c3c1800509f213ec256850301123b044488ead0482069408883cb0aa6374474d9041201a38340da8e8d070219546a18d530712002a044d4cd0aee154a01fc091000a0fa41d2806501ba53cc39d81470f061f143c4803f011213e427d80ad095212b44488301050a0dcc18c8763183653342298059011a154c759931081131f143c480050a1a1aec4c58891050a0c64a668ed10aa60adc0e8403f874a1e0c8f889df01121aec99b8ce5131604dc85285530aaa04ac1c0842b007e15b468f8059014204bc34c408993be47c427c84fb0d5612a425683010c52016407a808901f6216467394bf0aa605bc2b640f5a016087c1c0808d04b6216206ed4f30e76051c3c48d21187a0e943c18005005a0374351850f1f0e0f2411486051a5615c426b857880cb1cec3e287890a3e01943148319133a0c7c01684d280cb03bc3c4873b0f8a1c6c07a850d01e608f401685290a1a018428780550d7603cc3608005022a019401b8151003222440da8dd2822b09842948d4900ca00dc0a881311d8200646e58d531d5a002e0058ec481eb018439d87c501ea1ab4182849c81eb1c6c696878929e61cec03186c7014f54e405340638e361b9c69684fb09f21b1c182827d00c61a2c0a8828308a503be0308d2d0a3e1e24119933721d6087c232808901de13e436384ad067e1a2a048c73b028e1e2404887c526fa53cc2e6851d0c261e0c01285e10062180431985ed071a03d476087371e5103d6030851f02063a3499b834301ea152418c85f08207147c3d083630a7e162a048c73b028e182402b809081cb112c2cb85c680071c8439d81470e32486c00180918b9a1474300861300620136b2680248063145c2f083cd21f1000e00287210e76051c4688789000605f42f586452a96058421f40038e421cec0a3921b02d21c6446887c10f7e1e2408f802d19725934001804d0062505c10f8e69011a04dc04840319d7e394c83790410062304c4c582431d2214fc2a38e731d8637541998240809b1e243908c532c9a32e40168593009a394c80881a5022a044419081b71d420e7a026c5930e6e087c662808d026e02440268e58812340440d68091034901366c48e051b92040c96f88071026050c2cb85950342160c02689b08007314c65c802d000a1b94291852500b2262c0f28e531b1218aca0b873713be138c2768e691cb215b47028e391cca3954072800282d31cec0a3871911a21e2400280d70c0a34ac2b883690b8e058608c86f88297447c30b414788ae55a2017c13907ba00bcb0f414189fe1b1a094c63306d5045e55185c724862c8a087c51705910406146834b01ad03c6234879a817b19dc33a805480db0f2490f40239f1e3d9c01180a90026070c0df80bd1fee1d0c7518e331cc23d7c6f68d6925be01b44068f550fee40c42428cfb0ce6120c03a8f00817b348c2438f66804703c401180bd1a46033a078ce331cc2042401180050432004c0788117020204a408741018e8638cc7b18f59025204040dd81bd1ad23cd426294f10475045e0098023022e04a603b8ded275e38ca08bc023000a08647198e61021203c47b18f5f08f6043e7af8743021613a47aa410b82ba4f4c23a8563111504067af815d0bb637b2078c023000a555c067cff71ecd02f600287c31a46121a011c0f103b6008c00980bd019e3fda078c013004603bc0ed9417043e05b497d87c4819f03c407780bd282e087c046816d019e1d4c33e867302161bcc053810f02020cd2087c58909de14aa085c8af1d46040681884f52bfa10a2067c0ef2016505c06740f181de02f4a0b900b1fee1aec067d52b26ed02f600281df1ecd02de27286c881634bec2a99063084e47b204ac3d700ae1f2c14b80950162) (ReplayFast.packedGroup 6 0x18ea06ec6130f6a17b2066c1a10796184a05ad1d5000500fe0bd81ab016a2cd45bd8709007d02d62f38ec2815b18bc2de844a80a30e1c1c68f9f00a2184a053cad7123217d2050d05d03cd025e82e801a8127088c6a840259982160439380270b26000c3258703012600147f384b122b2145c44c88871146159c83d806f0049024e66080270b2614bc04984b102b6145c0be814a8127192c0138f8720de1604660852f017214842f7817b0126025c24a805b0cca1cfc27b40978dde1b7c09c8d8d02ee34c2049c5210f1614bc04989350929024e05c8195032205ec32585811982016c331866507a613da02dc30909561e2c381907b11b23f0c45f8869051608bc1f983b0804f3304001802700b6160405c93330bde06cc24a85531e8a4bec38284330e36192c28186b10dae044a02dc02700833f9c1d040278a5e330400184b122b2227c872802703b6010402d842f0929016e9eb82e5045d010600184b122b2226444385170b02165c39385691fee12dca8c8495027237da013c003198212c48ac889f21ca056c258800502fa1844013812d1cde06b4263402782fa0fa4934826f0929009627b84510949008600184b102b609e2005c62f22b21912001c041001613441b880410016000c268400b8016016cacd8024801700b4020815b005a01045d3800b0042025c0024021805a010404988e3213e016c012878d07da2b1c933916d24ba0c6c0bd81ab004e3b0c6528ff6801700b40208bb1012623bc3f088ed0fbe238c84f8ba700b600944dc89bd00fe185c20e841b0c3209c40b180eb08fe0284010800b162a0e3492f40a19f5e45e204bc05b014d002e016805b004a0f5416287330015016e016804100b60e940508d71158e025c0ad89470159025e04b80050922016a050c097000a0284016804100b612445d3815b0a2e024c471909f11621a4434d829b177a1cb44da80ad885e2c52050c021012e00141dc805a812700b4020807f23fa281c0498b14812f016c0168041012e2e9c3c58521014230ac58a40a1874a00b421d80a10082025c5d38bb103b608ac0bd852109561e2c02d870912720f448cc88a70b261abc30d8bb709fe046a050c02d0082025c5ea8ba6812f00b402084051761016e01680411782016c002809d162a0e3404b409d805a028202dc02d00822f0403f805b07ce16fc0838b1480b700b40208ac700b62ec2049c265176d016e0168041042e016c5d3818d0126177c2ec4093805a01045e0802100fe0f0c12a88e911463e941ee8b1480b700b40208bc1042e008403f85e3031e229c8d6402d86e200b2020c05b01260f5c0208fad012a1042049d05d00b501f61f8800480b700941f5805b0042024c04e807d0732041203ec041004a0f3c585809d0126016c01080ab00fa2c22055c70f0a4e1e2c4ce85a90bde0a3c23b409d80b6008401280ab0fce010403f81e321ca571c47a90b1140e027466c40ab808200941e78b0d00fe078c50390e52c66238a049c041004a0f3c0568093161e02ac1ca8b0c8157024c012805b00421d0402083cf0342498c47a90b10e3603340d08723008211a407894910e1a0c1c4f8409386261c7c0208025079e016c01087ab015618cc09c80931fee498c6878c77016a23d48588087190a05441b193cf2426479c1e485df24dd02b60208025079e016c01087ab015a18cc09c8ff71a1e092c05ac1db02a60802056c05b004202b40208025079e2c2c0208d4b0c162c240c9813d000902b602d8d2d004102ae3198ff71a7902861ee82c480b7016c217805b008200941e780a10da210b4055819300c62c22055c0250f1612ac23b8af302f6173c54f40a1808200941e7872b00b61cd43d580ab26ea2c243528307075a524202dc7ab008200941e7872b0f6202ac47b88a311f222ec05081a108d241ec9ba8663161212ac05c8191032a0f4c2e88b0f161a016c38d930f040d02863d58041004a0f3c39587b1015623dc45180a081572c2c21783dd04760f0a050c13901261c04478838707ba39da04ecba90bc62e82049c43501ad01063d5809306d615e402080050156009406680a10b7a225c24783c5072e210419186b50e520272055c31b008202ac7e680950e2d02ae3d5809300a1010602080a7a0ba0092020c0a700421cac049836b074a0f2c1728040814f15e43d5906b0142123c053872920460c8a053d06b004a024c066836b0c62085c1e240a181260dac158802481270c4c19287ab085e3fdc1dd802507d6024c2ae80a112e604a409c92131a1e31dc1b180b5190a0d9420640a1812615740af8397077600943d5842f1fee0c941e4889707c20012049c42f07760094189802107ba15e455e83eb24c623dc451826524260a841c3870311e102463138056811b1cdc7964089893a1b1a035c6f7081901966f886c880c701fc099404d87e20b6a023c2fd069a43f201fc3e9233100b63908003008e015c39d8147005a1f143c4807f000a59340178155009a035c01f83e900c601aa026c02f2c9a013403285e700490136002808d0112024a023c721000600b439d814707ca10241ff804d008e0236002807f2c9a00bc07888ef01121f84012841b086e09ec0c5838d15ed0226202808915b244ec0d04089880a01fc12a88ed11de1f7c3f081ed235a2c5a023c04d0e42000c1ff802d0e76051c03f800501ae)))) (q (q (ReplayFast.packedGroup 6 0x35e0168b8c81ab00b430840d3805a1602067c02d045d03260168cc0816f00b429740af805a13da055c02d096101ce0168494808f00b45c14041805a2baa01fc02d167500f610d821d01e500560d58014806700b40204029807a015200dc01b0e8600a406a80af001d006e014802d0036170c06b800f00662f6401f826717de45043378002807f00b400d803317b200142e1807f0786035c7fb8b7b07d2043c02285ef0a4213340da804700061acc017803e808f17bca784033805a001400d85c31fee003c0198bef00ae2dec064909b003e000a019c005001e55d401680d70036170c03f845500063e9c47787e116f61f9c0f68b34803f17dcb0c8d7b2c420a1c26c401b80ae00b406b801b003e00cc002964f11fa1f8403986051fee003c28e8047112e1bd41e48765242641942bf82650a1a426c9f74033805a003c81d80330c16101c067401f8036035c007807f015640ec00f80030d663e9ca2d88e30d6a3e747fe8081213617d2055c02d01ae0d04451807f078601cc7fb800f000a02542bf83dd0cc61ed408a40738036035c00794ad000a593c47a90b100e601fc7d386dd000501ce06b801b295a0014b2788fd0fc217bc3c5800f008e0fec039404781ae147431985c70eca07b200dc02d01ae006c014800507e2593c47a90711f86011c2f7852104ce133428e817b081e00bc2e34047805a34ac7fb86050c2234f4067804709360b840014047800a003cb3483fb0a3900a6172800e8037035c03f801b00063e9c4718f9d0052593c00240298052035c00d8003001e40ec02340638f0e4bd4109404780fe3e9c4718ffd1f3a0204069402981c6003a00dc02d00fe0f0c2fb801b218606d4a78401b8036007e06b87230682228c2fb80d70e02003caaf80c50b32133a00dc02d00ae17dc06b87010e463fdc00780050c220fc41a08d3d019e228c17e82930afe21a4aaf8599016e03e48298283008e405412c8242801f00a47f3801b01de018c014800f003e566c2fa401f805a303c03f89190d661abc001801f1805003e016801b000a0fb4031807f005202acacd8b7b001e00b4090802d18121abcace8b34801f00b4007801f166a000c38483090d660512055c00507da1ae408d807f2b36047c5b9800f003e2bec00185f90e461cac06b80ab16b5047e38386af294e1cac6a58b5a823701fc48c86b308aa000a00dc02d00c6046ca87801b023e2a8c03f812187ba10bc1e1411f805a0f3c572411bab3600a2077c02901de046cacd801a823700b4077806315ca047c00283f1072a2b7c39486b500fe1ea408d411f805a03bc572872900c601fc82e80972a1e59c41ca908115be100408dcaa307ba33841e140ef805203bca56802900c601fc077800507da00b4ac395b101ea103474940ef805a00a407783e52a1e0fb4195800481df00a47f3802d0052099c01686b700c600a40778b7b005a01fc002828d0956507c0bd955d21ca23bc08d802f1669046e016807f1fd24614166800281df12ac3948395283e05ec0ff8b7304ca2bec8c285f90005039e016826680c7018c28e80570052018c073851c81430c1c1354063805a00a42b883a50b86018c06b83d90eca171c184826a80c700b414683a50b860fbc391927711ea3f0c0af80ee805300b40318ff701ae0254a8780290b8614742b887230d72569c14688f911ee23d481a88a31f8603bc1ee8265027239dc375838725161b642e286630e7e2df2014c02d012a543c03180d70e0201fc1e1802915ca2dec1ee8b3506124f5ca52894710a21abc2ef815b108e0edc6044029805a018c03f83c301ae0254a87872300fe1c041ee80a1294e1ae400d80291545028603f86b30d5e000c8c28b7300522cba03ec0a100f9045e65c80f3993a0ea40ab406380c61d0c1dc80d480c7046c031807f012a1472031c74301aa03cc050811b012a2d6c5b3851d216a045c031411b805a1d0c06a80f3074a046ca87811f024224b422286b30bbe048eaac800282432b2c5698063216a01c447a93452162281c56f411f9a5615c43958631023d046e1d2842f0ec903ce016842f166a00b404a8b7b0b860b94b268ae52a1e056c4a340d581ae035404a800501e6046c3028d2b0a3a0e4408fc42f0b8d046e079800502362f145b394d70fb601fc47a8b232162281c1328be88237324c5ad94d700c601fc08bc8f50e3a42c49a28fe281e700b400285c317de2f645bd807f07d2032464c800311c64d147f440d5805a001406b87110a3e3ad4313842f0eca03545bd85c317de2cd4184934b0e12214c42890e5116a211c477846f000617dc1d19281231a302409084330d5e18d4306833c81ab00143138765022a03540798604822b1d94591889715f503560028627022a03549a280f70e390356002862701a9045638480050c4e045400183a301ab03541f8889716e60e5489040d581aa2d9a08ac6b30f3e238c7ce8ffd022a02045b34115805a1acc3cf88e31f3a427c00288c921f205ec36a87a50f61044e30985ed096e1802088c5e70bc21732083d253207243e2069c0d316b5040e26f8102820b14445834103982e000a080c553038e35b2052c21d00120292047c08f10b2344c42140a58752029204ac29707ae0a8c02b905d06363f3404a857a81f7112c9a5860081eb12ac2fe8fbe81e7225c28e40ef8b8e14e428e40eb8512) (q (ReplayFast.packedGroup 6 0x5ac1bd886900d5007e08f8007803617bc05c81950322459402780950e2e007c0128027006216d40b88007052a0fe202dc01b0bde56fc00280b9032a06440bd802f00e6013c0648095016e213c1e980d30cc619b402d811a805f013c064802f000a3f9c00d814b2c9a017c27f850f0a1a09a425f80d30b2e008202fc14b0d86013c0a5964d0036025402f80cf00c602bc33993530049018e04a80b7051a006c01780051fce02ac02780c92c9a000c8ac889b1a221ac4132811a80bf00bc1728004805f076c017804f812a02dc5ea80ab009e0c9431981390626017c0ed817d085e047c6578c8d0a26402c0d5902080bf157400283b902a6047c100404f8a3e025405b8073009e00141dc82170c1604fc01e80d3023e033c03080af0b4e1c940ab86630ac9013e0398bd50156025405b934b10aa2274b26800317e6006a01ec60b054900e63f385fd2b6203d41d68e9a8063143433f80ba80531c1c384803e803b178400140118bbe00440914013818a0f7438f813905ae00740828075007100461ee85df096604e48af813904ca0f7438f811f197225cc6a78d8d0de60462007d0b1031e281c0228b41000642ec5b483eb00170f3c0ff8b2502f6031416e4009801e00240fe81ad0bee02a4008801303f207d40fe821d0436002c06584fb0a063a8c0278755011d004e10d821d075207d40fe800b0d85003e00481f903ea07f40d6821b023e19e474780a90022018c006825e801301dc0d681c50386177c00d821b03b6004c2fb800301520044004811f028e003ca4f850d001a094402f801705fe01b2007c009023e004c0df81db001e19e40f98fda801f086c12f40098152003c75185b1043608741d48089043617dc054800f1d4600a4052800900ee004c0088003038a070c2ef86c12932006c00b80fc805302a40078ea30e22004c0e281c3005200f43aa86c102dd00a635387350c51003e10d821d0752004c054853d00520e3c24686a70d86093ca95800f0d8d00a61cd853d0436087438883a92a2900460df821d043600441d487110b524f0c1a988bd28ee18e41408e2e802306fc0e281c3043a086c08f8029002200c48b5858708c2055a018c21b0b4e055a008c21b043a00c4294813f011600440bb92e48117087410d855722d6373c2c3814f238e02ca018c4a322b500a608f853d0a9200c425180290c8209fc36240318a06162412886790479004e2fb860b0386004c0e294988027000c0fb81fb00ee06fc0d681c50386177c00d821d0436076c00b812b0036022c03f80310036082408f80ff02960ea407586b91fb213fc36380cb0112004c0b280b383ca0afa018c045025a0324018915f01a5022e6d48ddf1abe389c72d80e127ce4b8c96f4077838a429a011cd67044636ba007c1730ec21b043538077035a43ac37b835f0f42086401180db001d01de03a817321d61b043b0875700ee1a9c314831d01160c7c06c806704160c0203bc07500ee118c3b0875702e643ac0fd86c1011629ac8188550811701d43608629063a0c7c18b855f08ba079203bc07502e643ac230935680e3000c0948071022216f41204053873a0e6c2fb805300aa111cb1040538bee030ca7840518ed60e7465c83a8802f056c03e807f008a0614083833721ca1b6c08a8c35021d003e1f28143001e056a009c01709820e12007c013043a086c1d4800f0e22577c03e807f008a178c0c2818f0fc2229c30c861709fe164ca8a804b870e108400cc2f30d8d002e0068d2300ee1c44004850d071e07e400c804b00161562025cd230a1a3a5402c825719850066873823c801b14341c7821b0a1e012c3888d230752014400c81f900164cbc3bb82d31d461cc409890310019014610d80528097142caef804b0432008c06d81450016047c7c4404b84361434287801903f2014425188c1009608f40df80b280a3047c10d850d02ad012e286821b0a1e128c11e800b0aa5003611e84fd046e019a005c00b01fe04740b4800b01fe143428781db009604ac39a873f0e8203fc37786df015241bc2ab9031001a062c0288e7705f607147644051811603fc028821506f607140e18ff31d2d014639f87412062022c37781db06ea055c02e828303f2233a005c50d2bbe01441098219043607140df81c3071e345c005811f093a055c0bbc2830581002e00c8e7707fa101c05485df0036143c0ed84ff0e22348c25f83a90eee1b042c9861d114e229483890b11f3a002c0b7ce130c51002e36083e50a16000c00d836d02de494c163800a82df006c0968d2f210248a4af740518152143c06c84e509d20474028811f0d761c44a8a85410a7a013c095843109960c042c2405189d2531c028811d8a1a006410a81c5038639f41c7405189d2139406c80a90a1e12fc028853f0a7a527c2188caf0239014628784e9001a01440b4c1bf1d8d014625f818b03b637f45048e25071a01ea016c02d00a102ee01680ba804b00b4012405b805a016a013c02d004d0086016802080d700b40354163805a0e820b0c02d07a1056e01681dc829700b41374147805a0f0a0a2c02d0f2501160168044828700b41014133805a191a097c02d0dd904b60168348813f00b404f4129805a056a054c02d015104860168670823f00b47fb411b805a192a08ac02d16c9043e0168ad081f300b459040f3805a1032077c02d15e1) (ReplayFast.packedGroup 6 0x74024851f0079007629d8f890a160072004c0410002164c00a802f003600242fb80a9000600f4024804f007e0134754404f800e00dc0c440498b96165c2f540418002164c0208779193a073c36140418002164c39a805116a100060178041000a001c1f8804901aa15740278f611d7e144c10f8cc5000205b471d80871bed0006805821f198a3c9c0b68df7066200040e281c129e202c2027ccb9282e013c04a8caf000a04bc1498c30809f001404a82fd025d01267c28ec70a26505a020c01503b600fc024804120d6054c10b8d2d1972001c3478f85213a23dc47a88a31f86016402783c7034201ec0378171053e00c42518156809f001c64b804e80b316bc08b404f819a184c426858280830124020803f002a3d9c026c007080e0ff405686008093006c01780150082182c01f80070b961e5c44e844b2c9a000c43385e10daa34bc47b88a31f461c5c38a40418082011eb268002808300bc003801b0e56005401f8189087e1ec447b88a31f4a1c5c2f5403f805e001c01bc3e500fa036c87e4015802a03b401b803f05ca056a01fc02f0036001c01f842f024e1ec447a907111ee228c47c8037002a03b4b2680030e2a01048ac826502720c4c00382f10e06066c83d88f10b92198c1c392e124263ffc1aa4041800e172c300849b04ca0b9413a95d90c5d00de017803701aa00fe00a871f062632bc21e40379d8e00560178007002a00dc0029619000600fc09a817302ea319c0208779206617ac30981591251010601b8005000e005401f813507e205d4017871f00360354042802711f61f7c02084ff0c32177c8f34041802a1b0a01fd33721d61b2a01bc02f00120054003801b2c32000c01b803f00223d940fe8f88807f001c1f283eb240e173201bc1db0bc23e240fd81f103ee07f46df8e6d1c7e3d9404c83eb07de22e49bc80d0802b001c01b800507e200fc0208f67002a010e76686c8802b343c00a800518a6392a020c04302ce0102021c513043d010609a817302ea319c0799223062611644b98e752a0607149818102807f00dc119830d07ba25ca01bc01b005e002410e821b094602f41d48037007e07f4903804100223d92020c00707d607843098601033617d201fc21d04360ea4a1a802f0036002429d8313061a04e417d4037843a086c1d480bd0946001c305906b0e82085c189815304fa19e40fc81e71ecd00be003878b17aa12ac7f380b9000a039c1f8801510d203ca00ac0151d5100a6ad19062804f001c86987b1245a498c2c8872b0dd1009621780250036011433e876b0d0e1a2435e8027007e001c02285e300fe00a43cd88e31ffa0254023840527ae0014020838f2af6101c26781cd1281009e003801b0bc61d743b486bd0d76198c63d913f086608b401381370752009c09880c103d60aec0e581e50a461542013c5570152154a012c42f0049008616d804d0716008403e40258cc61af433e8673004a006c34480950716009c1e385f5079616f41f588970c7a001414995ed06b2193482982b90182000c0e681c710ce14541ab4027803619cc33187690cfa1d4c012809507161dac34486bb0242434c47c88fb117620a446d8245004e17b4131802f05d200dc2038004806f0ba41f295eb018e0a4c0f4813b04b20e0437a831f062d00be00d90d311f222ec46d82451196114447d8829012a0e2c03e802f000a03cc17c92b702760c7418f81e9018e157a017c2450036434c47a9071005e1b6c1839151041a57f4001402f8e16094c9ab8600804f198c86988f91176236c47a8fc3116a23dc394867d0ea61dac34486bd07d6009c017926927ae0f2c184818102fe0b3ca1e84bd13e500be45d88db048a232c22887290c760a7c3a38003018a01241e48897257e0014183820d2bf9009e1f5866321a623e445d88db048a23ec41486bd2bd6031c01396550009009e14995d0804b025401283e507d601f404194af0b9a17d40348c73079230ca012c095003e0bc42e4843f0b9a1ad4394844321024a3c38583cb061218c47ca869d0da623d4a1e8425021a21bc7e186370756026c021401f804a007c84083950d2623d459291b516d1009603f8b2717e217d435780f70fb6029c34a8004804340ec002401f8e521ad403f94a7072a4a0a009c5f70025001e00f811f0036007c003804f01920254b2680270b2616c42d98769004212740a0401f803e1c5c069401f805e01cc382804f0192001c0558095016e0c2400f80af2c9a000c23c801a803f00bc0398705009e032439380070156145c04a80b706121e1400f92e1253e19b4228811b0c421fbc44492af0035007e01780730e0a013c0648727000e02ac04a80b7061209740678957000a345402780c90e4e025405b802f00e61c1400380ab061209740678957000a096c02c814d04b600dc01780730e0a013c0648727000e02ac28b8095016e0c243c283df00ce0f4c23380030cc619b4201811b0866188435887ed230d001e0178073012a02dc2f780b92b7e05ec0c88195000a007c0128717000e034c1e9825d04b60f7c3318c1d0cda033c103800301be046c1f9862508661ac41088852804b047c00d85ef009e1484adf8005017205ec04a80b7005e01cc0b0812d0b26103c1f488551ffa1f7c42d861b083a13fc1798064803f17bcadf84ab0a421e2c027805b000e007c38881610056))) (q (ReplayFast.packedGroup 6 0x16cc2d8861b05fe0502008c009001a03540088783000500460058095000e003400283f10012006c0098bd30036001c004800b012a003400283f1002603cc06a86450b7a10fc00b80111ec5005e004800d01aa001c00283f11a0e000408f80a91855003604a8009000e006c0058015001a17dc00182e502b6004c00b80ad031216f43224017887e0624225400d85ca005c00a80950012006c0058001023e00943a1815b003a027caac800300e2007c7c08f6303de07e40fa800d1cd636f471e8f7b02ba1404a32401f843a086c0ed81f103fa07ec0fb8e5f1eba008c71881bb0212154c085823f1ea5007604a800b02b6005c00a81db0012006c000811f0e220094aac8071003a007c010820f2a2a08e43638035056a024a010ca111a0a138c27582af0045007e0ed81c103fa07ec011401d8012006c0058095002a5564038800302b6005c000811f0e2200947b18d3701fe545411c836106b61e841148101014614940fc805c802f000408f85b10b66164c00a82e5093a0254005815b0012001c00d8001023e0094abc86c7000601c427f8615114a50347ce925b0b9500561ee81390002457c08f40138b9a0624300400b812a002400d800b0006179c03f925311c63e74009801d002d004e000801b0016000c2f3807f24a6238c7ce80150012001c08f925b0041002e03f8001023e014c000811f000e002400a93450bee009c005802d00522104009801e805b1ae44968b5901d22da2014c0150002047c0048025000e006c564800f11ea496a005c5f70002047c9a280150012001c357800b16d1009e000811f0012009438895150b6216cc003807d05fe55e200ac001023e0024012800700360b6c00a807c80433b4c8698ac910822f2200ec0070002047c1f588412891005697480208013000408f8009000600cc61c85b30b621272004c001023e1244000801b0012057c0cf811f02c6164c11040098002047c00487110a42005437b8600802b057c0cf80070002047c5d584ab01420074317400982be001cacd8fe7000a0fc492d88fb0fbe0eb400d872b0002047c01985930ed2049430d82f30281001e000811f000e01fc00d964d0006179c92988ed0fbe0024022827b002a009c0148199022900a600d800704f600042f3807f24a623b43ef8009004a1acc0148007085e579407c8f83021d00a600080070036179c03f925311da1f7c00480250e2213fc287850d00f254542c98cf2804f005400083b9023d005600d964d0006001c000811f0bce01fc92988ed0fbe0024022827b004a23bc3f088e3213e1acc3888005080a454476d851509fe00540258e88802b1bdc08a400980362f548a38032800300242f78027003600040048015095602e42398197028603cc7b2402781c6002200ec78b10d100562ef85e70245002638b8027003a02540048001003601fc01b82e505b6005456c8b6d089e238a013c01d012a000403f801b001201142f18717007603c486f80d703420b949eb80ee803b025400d80010012001400e8045080a1c5c06b401d80fe0fc40f187e1083a0bcc6bd80030bce1acc25384ff0d91005603f8b41008d00263a18057003600040048d7b0d9213fc3808003229a23b43ef85e70c3100263a18009003a04b40a38001003632e417982a705fa0c0c45f80450bc649bc47787e1005a00a402a80310a1a423405d92e5002a27ac9ab80f9071a009a016c5e324de23bc3f08143083900a6004801d025a000400d8743028e0a9c45f80450bc649bc47787e111c6427c17e82f30292086c014850b0006456401680270c160182016c387071a05e407c402984360524004801d025a000400d8743028e0a9c45f80450bc649bc47787e111d2228c17e82f30e0202ec331907b00520e1c016838d01f100b610d81788053139c013c10f0832045200ec743013a000200ac07f0bc649bc47488a30e0209ec83d80030cc65862004c00100fe1d0c0a387230002006c004868d0d661eb400188f711ea586428588a32162198c93791050bbe164c1cf81c129e100263a181470002006cad7945b0d6a00240de81c103560714a7880030bce08847c48dfb1aee39b42ce85970b3e4b4c4038871222e116c9628f7509e636fa004c0010e021e644718f9d24c63ff4ad7800907e2020404b800480131c043cc88e31f3a498c1f28ec7195e0552000c01b005e00040208009003a182c0248015000e00dc3cb889d012a5934001871502260ac4072401d808200540178007003a10fc2f582b100ae173200ec009005e035400280410002164c00a800700360fc401388f7114600742ef813d00525864331809501b900a6004801b000e00141f88797113a000c3c8817b005e00042c980d5003a02a43ef85df0c3213fc4148741005a3aa401e80c709e600a201eccaf01aa00147be815106de0c641b981330d92152422982b3061500b6004802f01aa1d0400d8007000a0fc43cb889d00061e440bd80150002164c020801d01521f7c2ef861909fe04f439b80430b1a13cc76a8fad005a17b200ec01b0f2e2274b2680030bc2219c3c88f651d8614540bd87410a2633148f18926801301040008593002a001c00d8009007a007400283f11d8e3d9c2898737035a07140df81c3198a02fc3568d78807b00bc0048041002a10fc2f58ec7071a0232004c0410002164c017801b0012) (q (ReplayFast.packedGroup 3 0x47c1fb807f1f82078c626817b21ca238c9558b4119b223d400185df23960094007400b801600240038001023e0fc40068011189a216c0098025002f49cc744401397aa0022008c3ad079610fa006c00b001200e42e6400b8036001c1f887970fbe000408f85b7004a0024744838700a6000c2f08d2f11fa18643f084ff0032107a004c0070002047c00d8009004a1c440058095001a00141f88011002e1e5c3ef88410d421ec447a8fc3002a03ec0c480130005005e004801b0016001c006800507e2172c92d8001023e23ec3ef8711004a005c27f82392342186a00bc001023e004400480252bc9004e02995150b26) (ReplayFast.packedGroup 2 0x2404880150002047c001800507720022001c00b00fe0034001800b000e000408f801b07e2003c35d867d0ce601a42fa90850169003e000811f001a00ac7448008801b002c00380090002047c01283f103c61f8400b40038016006c00380090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38869 : (runProg 6 (evenMask 217) (s38869,get4 s38869 0) p38869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h64 h78 h86 h91 h96 h103 h106 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z743,Z4682,Z743,Z743⟩,⟨Z1593,Z5837,Z1593,Z1593⟩,⟨Z2440,(R Z7173 u16 16),Z2440,Z2440⟩⟩,⟨⟨(R u68 Z166 68),Z3691,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),Z5034,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),(R Z6222 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2705 120),(R (R Z7433 u16 16) u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z387,Z3967,Z387,Z387⟩,⟨(R u120 Z1218 120),Z5337,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2045,Z6570,Z2045,Z2045⟩,⟨(R u57 Z2947 57),(R Z7657 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z619,Z4392,Z619,Z619⟩,⟨(R u91 Z1391 91),Z5575,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2232,(R Z6914 u47 47),Z2232,Z2232⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7843 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4728,Z811,Z811⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5866,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7226 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3745,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),Z5200,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6326 u16 16),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2736 53),(R Z7455 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,⟨(R u121 Z1279 121),Z5389,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6630,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2999,(R Z7711 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z641,(R Z4486 u112 112),Z641,Z641⟩,⟨Z1436,Z5681,Z1436,Z1436⟩,⟨(R Z2264 u42 42),(R Z6958 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3200⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3540,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z908 86),(R Z4945 u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u106 Z1743 106),Z6006,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2608 u118 118),(R (R Z7291 u47 47) u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3803,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z5251 u112 112),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z1937,(R Z6398 u64 64),Z1937,Z1937⟩,⟨(R u120 Z2905 120),(R (R Z7483 u16 16) u47 47),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z515,Z4230,Z515,Z515⟩,⟨Z1314,Z5411,Z1314,Z1314⟩,⟨(R u106 Z2175 106),(R Z6712 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7753 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4592,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1496,Z5706,Z1496,Z1496⟩,⟨(R Z2321 u47 47),(R (R Z7035 u47 47) u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3259 u119 119)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3618,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z970,(R Z4995 u112 112),Z970,Z970⟩,⟨(R u103 Z1796 103),(R Z6098 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2665 u119 119),(R Z7367 u47 47),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R Z5295 u112 112),Z1163,Z1163⟩,⟨(R u103 Z2004 103),Z6494,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2931 121),Z7586,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1372 91),Z5556,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2193,Z6842,Z2193,Z2193⟩,⟨Z3091,(R Z7790 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z719,Z4644,Z719,Z719⟩,⟨(R u78 Z1545 78),Z5809,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2350,Z7129,Z2350,Z2350⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z748,Z4688,Z748,Z748⟩,⟨(R u91 Z1597 91),(R Z5842 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u103 Z2444 103),(R Z7189 u16 16),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u68 Z170 68),Z3722,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R Z5039 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z6262,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2710 120),(R Z7439 u16 16),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5355,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),Z6594,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2953 57),(R Z7677 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4402,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1405 32),Z5580,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2237,(R Z6931 u64 64),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7850 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4923,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5946,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7254 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3760,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1105 86),Z5206,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z6340 u16 16) u47 47),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2750 117),(R (R Z7460 u16 16) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4190,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1293,Z5394,Z1293,Z1293⟩,⟨(R u121 Z2123 121),(R Z6652 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z7727 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4494,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1452,(R Z5687 u112 112),Z1452,Z1452⟩,⟨(R u106 Z2271 106),Z6992,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z930,Z4951,Z930,Z930⟩,⟨Z1750,(R Z6026 u64 64),Z1750,Z1750⟩,⟨Z2613,(R Z7298 u16 16),Z2613,Z2613⟩⟩,⟨⟨Z302,Z3830,Z302,Z302⟩,⟨Z1137,Z5277,Z1137,Z1137⟩,⟨Z1945,Z6412,Z1945,Z1945⟩,⟨(R u120 (R (R Z2909 u118 118) u119 119) 120),(R (R Z7488 u16 16) u64 64),(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u91 Z525 91),Z4243,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1326,Z5523,Z1326,Z1326⟩,⟨(R u106 Z2179 106),(R Z6781 u16 16),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3073 u64 64),(R Z7763 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4604,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1500,Z5791,Z1500,Z1500⟩,⟨Z2326,(R Z7067 u64 64),Z2326,Z2326⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),Z5001,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨(R Z2691 u56 56),(R Z7391 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1177 u119 119),Z5301,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u103 Z2010 103),Z6526,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2935 121),(R Z7604 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4302,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1376 91),Z5560,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2212 u47 47),(R Z6853 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3095,(R Z7796 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z4648,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u32 Z1556 32),(R Z5817 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7136 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z752,Z4702,Z752,Z752⟩,⟨(R u32 Z1608 32),(R Z5850 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2450 u112 112),(R Z7193 u16 16),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3729,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),Z5045,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R Z6298 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R (R Z7443 u16 16) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z5360,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2068 120),Z6602,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7688,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4414,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1413 32),Z5672,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2241,(R Z6937 u16 16),Z2241,Z2241⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u22 22),(R Z4930 u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1706,(R Z5970 u16 16),Z1706,Z1706⟩,⟨Z2579,Z7261,Z2579,Z2579⟩⟩,⟨⟨Z228,Z3776,Z228,Z228⟩,⟨(R u86 Z1113 86),(R Z5228 u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1917 117),Z6350,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),(R (R Z7467 u16 16) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4206,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1300,(R Z5400 u112 112),Z1300,Z1300⟩,⟨(R u106 Z2163 106),Z6682,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3027 121),Z7735,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4505,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1473,(R Z5692 u112 112),Z1473,Z1473⟩,⟨(R u106 Z2282 106),(R Z7006 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u27 27),(R Z4972 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,(R Z6042 u16 16),Z1765,Z1765⟩,⟨Z2635,(R Z7305 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R Z307 u39 39),Z3840,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1151,Z5284,Z1151,Z1151⟩,⟨Z1961,Z6442,Z1961,Z1961⟩,⟨(R u57 Z2918 57),Z7520,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4252,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1336,Z5527,Z1336,Z1336⟩,⟨(R u106 Z2183 106),(R Z6789 u16 16),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3078 u64 64),(R Z7775 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4618,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1513 32),(R Z5796 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2336,(R (R Z7079 u16 16) u47 47),Z2336,Z2336⟩,Z3317⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z5024,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z6146,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2695,(R Z7400 u16 16),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1181 u119 119),Z5311,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u103 Z2018 103),Z6538,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2939 121),(R Z7629 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4308,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1381 91),Z5565,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2220,(R Z6871 u47 47),Z2220,Z2220⟩,⟨Z3099,(R Z7814 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z735,(R Z4662 u112 112),Z735,Z735⟩,⟨(R u32 Z1563 32),Z5823,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u78 Z2383 78),Z7147,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z757,Z4722,Z757,Z757⟩,⟨(R (R u32 Z1628 32) u64 64),Z5855,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z7198 u16 16),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3737,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5055,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1871,(R Z6314 u16 16),Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R Z7449 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4102,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5383 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),(R Z6618 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2979 121),Z7697,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z637,Z4478,Z637,Z637⟩,⟨(R u91 Z1424 91),Z5677,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2249,(R Z6942 u16 16),Z2249,Z2249⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u86 Z895 86),Z4938,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1735,Z5986,Z1735,Z1735⟩,⟨Z2585,(R Z7282 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3787,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5233,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z1928,Z6366,Z1928,Z1928⟩,⟨(R u53 Z2821 53),(R (R Z7476 u16 16) u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4222,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1309,Z5406,Z1309,Z1309⟩,⟨(R u106 Z2169 106),Z6694,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3037 121),(R Z7740 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4509,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1484,Z5699,Z1484,Z1484⟩,⟨(R Z2316 u47 47),(R Z7026 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3244⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z954 91),Z4977,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R Z2660 u119 119),(R Z7352 u64 64),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u103 Z322 103),Z3859,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1157,Z5289,Z1157,Z1157⟩,⟨(R Z1973 u118 118),Z6462,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2927 57),(R Z7538 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4268,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,Z5551,Z1340,Z1340⟩,⟨(R u106 Z2187 106),(R Z6828 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3086,(R Z7784 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z704 78),Z4628,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u86 Z1535 86),(R Z5801 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2345,(R Z7092 u47 47),Z2345,Z2345⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3671,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R Z5029 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z6174 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,(R Z7423 u16 16),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5332,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R (R u103 Z2027 103) u119 119),Z6562,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u121 Z2943 121),(R Z7642 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,Z4376,Z595,Z595⟩,⟨(R u91 Z1387 91),(R Z5570 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2225,(R (R Z6882 u47 47) u64 64),Z2225,Z2225⟩,⟨Z3103,(R Z7832 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z739,(R Z4670 u112 112),Z739,Z739⟩,⟨Z1573,Z5830,Z1573,Z1573⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7167 u47 47),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z744,Z4683,Z744,Z744⟩,⟨Z1594,(R Z5838 u112 112),Z1594,Z1594⟩,⟨(R u103 Z2441 103),(R Z7185 u47 47),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u68 Z167 68),Z3692,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),Z5035,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z6226,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,(R Z7435 u16 16),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z389 1),Z3970,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5338,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R Z2052 u39 39),Z6585,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2948 57),(R Z7659 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4396 u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1392 91),Z5576,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2233,(R Z6916 u64 64),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7845 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3445,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5867,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3756,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R Z5201 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z6330 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z7456 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4116,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5390 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6634,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7720 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z644,(R Z4488 u112 112),Z644,Z644⟩,⟨(R Z1446 u96 96),Z5684,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2266 u42 42),(R Z6970 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3205 u118 118)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,Z4946,Z914,Z914⟩,⟨Z1744,Z6010,Z1744,Z1744⟩,⟨(R Z2609 u118 118),(R Z7292 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨(R u78 Z269 78),Z3806,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1129,Z5255,Z1129,Z1129⟩,⟨Z1938,(R Z6400 u64 64),Z1938,Z1938⟩,⟨(R u120 (R (R Z2906 u118 118) u119 119) 120),(R (R Z7485 u16 16) u64 64),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩⟩,⟨⟨(R Z517 u27 27),Z4232,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1316,Z5415,Z1316,Z1316⟩,⟨(R u106 Z2176 106),(R Z6716 u16 16),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3052,(R Z7758 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z693 78),(R Z4596 u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1497,Z5707,Z1497,Z1497⟩,⟨Z2322,(R Z7036 u64 64),Z2322,Z2322⟩,Z3260⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3619,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z973 4),Z4996,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1797 103),(R Z6100 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,(R Z7369 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3873,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1166,(R Z5296 u112 112),Z1166,Z1166⟩,⟨(R u103 Z2005 103),Z6502,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2932 121),(R Z7587 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4291,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1373 91),Z5557,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2198,(R Z6845 u47 47),Z2198,Z2198⟩,⟨Z3092,(R Z7791 u47 47),Z3092,Z3092⟩⟩,⟨⟨Z722,Z4645,Z722,Z722⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5814,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2351,Z7132,Z2351,Z2351⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3415,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z749,Z4690,Z749,Z749⟩,⟨(R u91 Z1598 91),(R Z5844 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u103 Z2445 103),(R Z7190 u16 16),(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨(R u68 Z171 68),Z3725,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1023,(R Z5040 u112 112),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6266,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2716,(R Z7440 u16 16),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z401 1),Z4068,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1244 57),(R Z5356 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6597 u64 64),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u57 Z2955 57),(R Z7681 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4404,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1406 32),Z5584,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2238,(R Z6933 u16 16),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7851 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z4925,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7256 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3762,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1107 86),Z5223,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6342 u16 16),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2751 117),(R Z7461 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4192,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1294,Z5395,Z1294,Z1294⟩,⟨(R u121 Z2125 121),Z6666,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),(R Z7729 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4496,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1469,(R Z5688 u112 112),Z1469,Z1469⟩,⟨(R u106 Z2272 106),(R Z6998 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3211⟩⟩,⟨⟨⟨Z88,Z3586,Z88,Z88⟩,⟨(R Z938 u27 27),Z4967,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1752 106),(R Z6028 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2623,(R Z7300 u16 16),Z2623,Z2623⟩⟩,⟨⟨(R Z303 u39 39),Z3833,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1141,(R Z5278 u112 112),Z1141,Z1141⟩,⟨Z1948,Z6418,Z1948,Z1948⟩,⟨(R u120 (R Z2911 u118 118) 120),Z7501,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u91 Z529 91),Z4246,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1328,Z5524,Z1328,Z1328⟩,⟨(R u106 Z2180 106),(R Z6782 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3074 u64 64),(R Z7765 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4612,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1501 32),Z5793,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2328,(R Z7071 u16 16),Z2328,Z2328⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z5021,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1808 103),Z6130,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2692 u56 56),(R Z7392 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1178 u119 119),Z5302,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u103 Z2012 103),(R Z6530 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2936 121),(R Z7611 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4303,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),Z5561,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2215 u47 47),(R Z6855 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3096,(R Z7805 u47 47),Z3096,Z3096⟩⟩,⟨⟨Z732,(R Z4650 u112 112),Z732,Z732⟩,⟨(R u32 Z1557 32),(R Z5820 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 Z2379 106),Z7137,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z753,Z4704,Z753,Z753⟩,⟨(R u32 Z1611 32),(R Z5851 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2465,(R Z7194 u16 16),Z2465,Z2465⟩⟩,⟨⟨Z175,Z3732,Z175,Z175⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5046,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1862 68),(R Z6302 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),(R Z7444 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4096 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5361,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u120 Z2072 120),Z6606,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2976 121),Z7693,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4416,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1418 u27 27),(R Z5673 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2242,(R Z6939 u16 16),Z2242,Z2242⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u22 22),Z4934,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨Z2580,(R Z7262 u47 47),Z2580,Z2580⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3778,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1114 86),Z5229,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1924,Z6354,Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R (R Z7471 u16 16) u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4208,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1302,(R Z5401 u112 112),Z1302,Z1302⟩,⟨(R u106 Z2164 106),(R Z6686 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3028 121),Z7736,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4506,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1474,Z5695,Z1474,Z1474⟩,⟨(R u106 Z2284 106),(R Z7008 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z945 91),Z4973,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1773,(R Z6043 u16 16),Z1773,Z1773⟩,⟨Z2639,(R (R Z7306 u16 16) u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u103 Z316 103),Z3841,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1153,(R Z5285 u112 112),Z1153,Z1153⟩,⟨Z1963,(R Z6446 u64 64),Z1963,Z1963⟩,⟨(R u57 Z2920 57),Z7522,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4258,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1337,Z5529,Z1337,Z1337⟩,⟨(R u106 Z2184 106),(R (R Z6790 u16 16) u47 47),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3083,Z7778,Z3083,Z3083⟩⟩,⟨⟨(R u78 Z701 78),Z4620,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u86 Z1531 86),(R Z5797 u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2339,(R Z7080 u16 16),Z2339,Z2339⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3644,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z989 4),Z5026,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z6162,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2697 120),(R (R Z7410 u16 16) u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u103 Z2021 103),Z6544,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2940 121),(R (R Z7631 u47 47) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4310,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1384 91),(R Z5566 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2221,(R Z6873 u64 64),Z2221,Z2221⟩,⟨Z3100,(R Z7826 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z736,(R Z4664 u112 112),Z736,Z736⟩,⟨Z1567,Z5825,Z1567,Z1567⟩,⟨(R u78 Z2384 78),(R Z7151 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z785 78),Z4724,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5856,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R Z7199 u16 16) u47 47),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z192 1),Z3738,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1062 117),Z5056,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R Z6318 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R (R Z7450 u16 16) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4104,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5384,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2100 57),Z6622,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7702 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z638,Z4480,Z638,Z638⟩,⟨(R u91 Z1429 91),Z5678,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2250,(R (R Z6943 u16 16) u47 47),Z2250,Z2250⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z897 86),Z4940,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1736 u42 42),Z5994,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2601,(R Z7286 u64 64),Z2601,Z2601⟩⟩,⟨⟨(R u86 Z257 86),Z3789,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5234,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1929,Z6370,Z1929,Z1929⟩,⟨(R u120 Z2902 120),(R (R Z7478 u16 16) u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z493,Z4224,Z493,Z493⟩,⟨Z1310,Z5407,Z1310,Z1310⟩,⟨(R u106 Z2171 106),(R Z6700 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7745 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4510,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1485,Z5700,Z1485,Z1485⟩,⟨(R Z2318 u47 47),(R Z7030 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3247⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3614,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z958 91),Z4978,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1790 u39 39),Z6086,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2661 u119 119),Z7353,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u103 Z327 103),Z3860,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1158,Z5290,Z1158,Z1158⟩,⟨(R Z1974 u118 118),Z6474,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2928 57),Z7567,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4278,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1368 91),(R Z5552 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2188 106),(R Z6836 u47 47),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3088,(R Z7786 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z705,Z4632,Z705,Z705⟩,⟨(R u78 Z1536 78),Z5804,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2346,(R Z7117 u64 64),Z2346,Z2346⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3675,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),Z5030,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z6202,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,(R Z7425 u16 16),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u86 Z1211 86),(R Z5333 u112 112),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u103 Z2028 103) u119 119),Z6564,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u121 Z2944 121),Z7648,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,Z4386,Z599,Z599⟩,⟨(R u91 Z1388 91),(R Z5571 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2226,(R Z6886 u16 16),Z2226,Z2226⟩,⟨Z3104,(R Z7837 u47 47),Z3104,Z3104⟩⟩,⟨⟨Z740,(R Z4672 u112 112),Z740,Z740⟩,⟨(R u91 Z1590 91),Z5831,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u78 Z2394 78),(R Z7169 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z745,Z4684,Z745,Z745⟩,⟨Z1595,(R Z5840 u112 112),Z1595,Z1595⟩,⟨(R u103 Z2442 103),(R Z7187 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u68 Z168 68),Z3696,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R Z5036 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z6232 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,(R Z7436 u16 16),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z392 1),Z4056,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z5339,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6588,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2950 57),(R Z7666 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4398,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1393 91),Z5578,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2235,(R Z6917 u16 16),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7847 u47 47) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),Z5868,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3758,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1103 86),Z5202,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1905 117),(R Z6334 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z7457 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4118,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1288,Z5391,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6642 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),(R Z7722 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z651,Z4490,Z651,Z651⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨(R Z2268 u42 42),(R Z6981 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3206 u118 118)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,Z4949,Z917,Z917⟩,⟨(R u106 Z1746 106),(R Z6018 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2610,(R Z7294 u16 16),Z2610,Z2610⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3808,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1134,Z5256,Z1134,Z1134⟩,⟨Z1939,Z6402,Z1939,Z1939⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),(R (R Z7486 u16 16) u47 47),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩⟩,⟨⟨(R Z519 u27 27),Z4234,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1317,Z5416,Z1317,Z1317⟩,⟨(R u106 Z2177 106),(R Z6730 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3061,(R Z7760 u47 47),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z694 78),Z4598,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1498,(R Z5789 u112 112),Z1498,Z1498⟩,⟨Z2323,(R Z7038 u16 16),Z2323,Z2323⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3620,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z976 4),Z4999,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1802 103),(R Z6110 u16 16),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2668,(R Z7382 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z341 4),Z3874,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1169,(R Z5297 u112 112),Z1169,Z1169⟩,⟨(R u103 Z2007 103),Z6514,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2933 121),(R Z7594 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4294,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1374 91),Z5558,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2204,(R Z6847 u64 64),Z2204,Z2204⟩,⟨Z3093,(R Z7793 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4646,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1553,Z5815,Z1553,Z1553⟩,⟨Z2356,(R Z7134 u47 47),Z2356,Z2356⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z750,Z4692,Z750,Z750⟩,⟨(R Z1603 u96 96),(R Z5845 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2446,(R Z7191 u16 16),Z2446,Z2446⟩⟩,⟨⟨(R u68 Z172 68),Z3726,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R Z5041 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),(R Z6292 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R (R Z7441 u16 16) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z405 1),Z4076,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),Z5357,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6598 u64 64),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u121 Z2973 121),(R Z7684 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4410,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1407 32),Z5585,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2239,(R Z6934 u16 16),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7852 u47 47) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z4928,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7257,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1108 86),Z5226,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z6346 u16 16) u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R Z7465 u16 16) u47 47),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩⟩,⟨⟨(R u106 Z470 106),Z4198,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1296,Z5396,Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R Z6672 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),(R (R Z7731 u47 47) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4502,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1470,(R Z5690 u112 112),Z1470,Z1470⟩,⟨Z2276,(R Z7000 u64 64),Z2276,Z2276⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,Z4970,Z940,Z940⟩,⟨(R u106 Z1755 106),Z6030,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2633,(R Z7303 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R Z304 u39 39),Z3835,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1146,Z5282,Z1146,Z1146⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u57 Z2914 57),Z7510,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4248,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1331,(R Z5525 u112 112),Z1331,Z1331⟩,⟨(R u106 Z2181 106),(R Z6784 u16 16),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3075 u64 64),(R (R Z7767 u47 47) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4614,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1504 32),Z5794,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2330,(R Z7074 u16 16),Z2330,Z2330⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R Z5022 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6138,Z1815,Z1815⟩,⟨(R u120 Z2693 120),(R Z7394 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1179 u119 119),Z5305,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u103 Z2014 103),(R Z6532 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2937 121),(R Z7622 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4304,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1378 91),Z5563,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2216,(R Z6860 u47 47),Z2216,Z2216⟩,⟨Z3097,(R Z7807 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z733,(R Z4652 u112 112),Z733,Z733⟩,⟨(R u32 Z1561 32),(R Z5821 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u106 Z2380 106),(R Z7142 u47 47),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z754,Z4706,Z754,Z754⟩,⟨(R u32 Z1617 32),(R Z5852 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7195 u16 16),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3733,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5049,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1863 68),(R Z6306 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),(R Z7447 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4098,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5362,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,⟨(R u121 Z2977 121),Z7695,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4418,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1422 91),Z5674,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2247,(R Z6940 u16 16),Z2247,Z2247⟩,Z3177⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z891 86),Z4935,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1724,Z5978,Z1724,Z1724⟩,⟨Z2581,(R Z7264 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R Z250 u14 14),Z3780,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1116 86),Z5230,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1925,Z6358,Z1925,Z1925⟩,⟨(R u53 Z2817 53),(R Z7472 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4218,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1305,(R Z5402 u112 112),Z1305,Z1305⟩,⟨(R u106 Z2166 106),(R Z6688 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7738 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4507,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1475,Z5696,Z1475,Z1475⟩,⟨(R Z2293 u112 112),(R Z7015 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z948 91),Z4974,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1787 u39 39),Z6050,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,(R Z7319 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u103 Z317 103),Z3854,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1155,Z5286,Z1155,Z1155⟩,⟨Z1968,(R Z6448 u64 64),Z1968,Z1968⟩,⟨(R u57 Z2921 57),(R Z7528 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z541,Z4260,Z541,Z541⟩,⟨Z1338,Z5530,Z1338,Z1338⟩,⟨(R u106 Z2185 106),(R (R Z6792 u16 16) u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3084,(R Z7779 u47 47),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z702 78),(R Z4624 u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1532 78),(R Z5799 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2342,(R (R Z7081 u16 16) u64 64),Z2342,Z2342⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3647,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),Z5027,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R Z6166 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2698 120),(R (R Z7420 u16 16) u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1187 32),Z5328,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u103 Z2024 103) u119 119),Z6550,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u121 Z2941 121),(R Z7632 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4312,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1385 91),(R Z5567 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,(R Z6878 u47 47),Z2222,Z2222⟩,⟨Z3101,(R Z7829 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z737,(R Z4666 u112 112),Z737,Z737⟩,⟨Z1568,Z5826,Z1568,Z1568⟩,⟨(R u106 Z2391 106),(R Z7162 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z786 78),Z4726,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5861,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7200 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3739,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),Z5194,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z6319 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2732 53),(R (R Z7452 u16 16) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4112,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5387,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2102 57),(R Z6626 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),(R Z7704 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,Z4482,Z639,Z639⟩,⟨(R u91 Z1430 91),Z5679,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2259,(R Z6944 u16 16),Z2259,Z2259⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z901 86),Z4943,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1738 u42 42),Z5998,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2602,(R Z7287 u47 47),Z2602,Z2602⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3793,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5249,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z1931,Z6374,Z1931,Z1931⟩,⟨(R u120 Z2903 120),(R (R Z7480 u16 16) u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z500,(R Z4226 u112 112),Z500,Z500⟩,⟨Z1311,Z5409,Z1311,Z1311⟩,⟨(R u106 Z2173 106),(R (R Z6708 u47 47) u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3039 121),(R Z7747 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4511,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1487,Z5701,Z1487,Z1487⟩,⟨(R Z2319 u47 47),(R Z7031 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3256⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3615,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z961 91),Z4993,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z1792 103),(R Z6090 u47 47),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2662 u119 119),(R Z7361 u64 64),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨Z1160,Z5291,Z1160,Z1160⟩,⟨(R Z1975 u118 118),(R Z6484 u47 47),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2929 57),Z7576,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4284,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1369 91),Z5553,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2189,(R Z6838 u64 64),Z2189,Z2189⟩,⟨Z3089,Z7787,Z3089,Z3089⟩⟩,⟨⟨Z716,Z4640,Z716,Z716⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5805,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2347,Z7118,Z2347,Z2347⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),Z5031,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z6206,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2703 120),(R Z7430 u16 16),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5334,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R (R u103 Z2029 103) u119 119),(R Z6566 u64 64),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u121 Z2945 121),(R Z7649 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z615,Z4387,Z615,Z615⟩,⟨(R u91 Z1389 91),Z5572,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2228,(R Z6900 u64 64),Z2228,Z2228⟩,⟨Z3105,(R Z7839 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z741,Z4674,Z741,Z741⟩,⟨(R u91 Z1591 91),Z5835,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u103 Z2438 103),(R (R Z7171 u47 47) u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z747,Z4686,Z747,Z747⟩,⟨(R u91 Z1596 91),(R Z5841 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,(R Z7188 u16 16),Z2443,Z2443⟩⟩,⟨⟨(R u68 Z169 68),Z3719,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R Z5037 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R Z6234 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2709 120),(R Z7438 u16 16),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4058,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,Z5354,Z1235,Z1235⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6592 u47 47),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z2951 57),(R Z7672 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4400,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1394,Z5579,Z1394,Z1394⟩,⟨Z2236,(R Z6929 u47 47),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7848 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5872,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7248,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3759,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1104 86),Z5205,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1907 117),(R (R Z6338 u16 16) u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R (R Z7458 u16 16) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4120,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1290,Z5392,Z1290,Z1290⟩,⟨(R u121 Z2121 121),(R Z6650 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3002 57),(R Z7726 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4492,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1450,Z5686,Z1450,Z1450⟩,⟨(R u106 Z2270 106),(R Z6991 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3208 u118 118)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,Z4950,Z924,Z924⟩,⟨(R u106 Z1749 106),Z6022,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2611 u118 118),(R Z7297 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1135,Z5257,Z1135,Z1135⟩,⟨Z1942,Z6406,Z1942,Z1942⟩,⟨(R u120 (R (R Z2908 u118 118) u119 119) 120),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u91 Z522 91),Z4242,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1325,Z5417,Z1325,Z1325⟩,⟨(R u106 Z2178 106),(R Z6747 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3072,(R Z7762 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z695 78),Z4600,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1499,Z5790,Z1499,Z1499⟩,⟨Z2325,(R Z7052 u64 64),Z2325,Z2325⟩,Z3291⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),Z5000,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1803 103),Z6114,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2675,(R Z7387 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,Z5300,Z1172,Z1172⟩,⟨(R u103 Z2008 103),(R Z6524 u47 47),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2934 121),(R Z7596 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4296,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1375 91),(R Z5559 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2210 u47 47),Z6852,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3094,(R (R Z7795 u47 47) u64 64),Z3094,Z3094⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4647,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u32 Z1555 32),Z5816,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2362,Z7135,Z2362,Z2362⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z751,Z4700,Z751,Z751⟩,⟨(R u32 Z1607 32),(R Z5846 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u103 Z2447 103),(R Z7192 u16 16),(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u68 Z173 68),Z3727,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),Z5044,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R Z6294 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z7442 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),Z5358,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6600 u64 64),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z2974 121),(R (R Z7686 u47 47) u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4412,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1412 32),Z5586,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2240,(R Z6935 u16 16),Z2240,Z2240⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z879,Z4929,Z879,Z879⟩,⟨(R u65 Z1703 65),Z5966,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z7259,Z2576,Z2576⟩⟩,⟨⟨Z225,Z3775,Z225,Z225⟩,⟨(R u86 Z1110 86),Z5227,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1914 117),(R (R Z6348 u16 16) u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z7466 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4200,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1299,(R Z5397 u112 112),Z1299,Z1299⟩,⟨(R u121 Z2128 121),(R Z6678 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3026 121),Z7733,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4504,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1471,(R Z5691 u112 112),Z1471,Z1471⟩,⟨Z2278,Z7005,Z2278,Z2278⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),Z4971,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,Z6034,Z1761,Z1761⟩,⟨Z2634,(R (R Z7304 u16 16) u47 47),Z2634,Z2634⟩⟩,⟨⟨(R Z306 u39 39),Z3837,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1148,Z5283,Z1148,Z1148⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,⟨(R u57 Z2917 57),(R Z7511 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z532,Z4250,Z532,Z532⟩,⟨Z1335,Z5526,Z1335,Z1335⟩,⟨(R u106 Z2182 106),(R Z6787 u16 16),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3077 u64 64),(R Z7768 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4616,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1507,Z5795,Z1507,Z1507⟩,⟨Z2334,(R Z7077 u16 16),Z2334,Z2334⟩,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z986 4),Z5023,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨Z2694,(R (R Z7396 u47 47) u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1180 u119 119),Z5310,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u103 Z2016 103),Z6534,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2938 121),(R Z7626 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4306,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1379 91),Z5564,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2219,(R Z6862 u64 64),Z2219,Z2219⟩,⟨Z3098,(R Z7812 u47 47),Z3098,Z3098⟩⟩,⟨⟨Z734,(R Z4656 u112 112),Z734,Z734⟩,⟨(R u32 Z1562 32),(R Z5822 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7144 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z756,Z4708,Z756,Z756⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5854,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z7197 u16 16),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3735,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5054,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1864 68),(R Z6310 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R Z7448 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4100,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5382,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7696 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1423 91),Z5675,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2248,(R Z6941 u16 16),Z2248,Z2248⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,Z4936,Z894,Z894⟩,⟨(R Z1734 u42 42),Z5982,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2582,(R Z7277 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3786,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1119 86),Z5232,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1926,Z6362,Z1926,Z1926⟩,⟨(R u53 Z2819 53),(R (R Z7473 u16 16) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4220,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨(R u106 Z2167 106),(R Z6692 u47 47),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3036 121),Z7739,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4508,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1476,Z5697,Z1476,Z1476⟩,⟨Z2295,(R Z7021 u64 64),Z2295,Z2295⟩,Z3243⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z952 91),Z4976,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1788 u39 39),Z6070,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,(R Z7342 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z321,Z3858,Z321,Z321⟩,⟨Z1156,Z5287,Z1156,Z1156⟩,⟨(R Z1971 u118 118),Z6450,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2922 57),(R Z7530 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z546,Z4266,Z546,Z546⟩,⟨Z1339,Z5531,Z1339,Z1339⟩,⟨(R u106 Z2186 106),(R Z6817 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3085,(R Z7781 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z703 78),Z4626,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5800 u112 112),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2344,Z7085,Z2344,Z2344⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),Z5028,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R Z6168 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2699 120),(R (R Z7422 u16 16) u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1190 32),Z5331,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6560 u47 47),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u121 Z2942 121),Z7641,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4374,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1386 91),(R Z5569 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2224,(R Z6880 u64 64),Z2224,Z2224⟩,⟨Z3102,(R (R Z7831 u47 47) u64 64),Z3102,Z3102⟩⟩,⟨⟨Z738,(R Z4668 u112 112),Z738,Z738⟩,⟨Z1569,Z5827,Z1569,Z1569⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7166 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4727,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5862,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2507,(R (R Z7201 u16 16) u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z206 65),Z3741,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),Z5196,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R Z6322 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2735 53),(R Z7453 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z436,Z4113,Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5388,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6628 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7709 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z640,Z4484,Z640,Z640⟩,⟨Z1435,(R Z5680 u112 112),Z1435,Z1435⟩,⟨Z2261,(R (R Z6945 u16 16) u64 64),Z2261,Z2261⟩,Z3183⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3538,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z903 86),Z4944,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u106 Z1740 106),Z6002,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2607 u118 118),(R Z7289 u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u78 Z263 78),Z3794,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5250,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z1935,Z6394,Z1935,Z1935⟩,⟨(R u120 Z2904 120),(R (R Z7482 u16 16) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4228 u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1313,Z5410,Z1313,Z1313⟩,⟨(R u106 Z2174 106),(R Z6710 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7751 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4512,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1495,Z5705,Z1495,Z1495⟩,⟨Z2320,(R Z7033 u64 64),Z2320,Z2320⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3616,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z966,Z4994,Z966,Z966⟩,⟨Z1793,Z6094,Z1793,Z1793⟩,⟨Z2663,Z7366,Z2663,Z2663⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1161,(R Z5292 u112 112),Z1161,Z1161⟩,⟨(R Z1976 u118 118),(R Z6492 u64 64),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2930 121),(R Z7577 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4288 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1370 91),Z5554,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2191,Z6839,Z2191,Z2191⟩,⟨Z3090,(R Z7788 u47 47),Z3090,Z3090⟩⟩,⟨⟨Z717,Z4642,Z717,Z717⟩,⟨(R u86 Z1544 86),Z5808,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2348,Z7128,Z2348,Z2348⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),Z5033,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z6210,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2704 120),(R (R Z7431 u16 16) u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3911,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1215 120),Z5335,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2030,(R Z6568 u64 64),Z2030,Z2030⟩,⟨Z2946,(R Z7651 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4388,Z618,Z618⟩,⟨(R u91 Z1390 91),Z5574,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2230,(R Z6902 u16 16),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7841 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z742,Z4676,Z742,Z742⟩,⟨(R u91 Z1592 91),Z5836,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2439,(R Z7172 u64 64),Z2439,Z2439⟩,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38869 ok38869)

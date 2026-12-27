import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s24613 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506539) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 9372081023002843512934) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 7010483408616565243930) (lf 127008023109831) (lf 127008023109831)) (lf 7584194605)) (node (node (lf 1812062219) (lf 1135024762902249558) (lf 1812062219) (lf 1812062219)) (node (lf 1071953479747289230) (lf 792710506405560332) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071978770998050958) (lf 891800692518862880) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121131061)) (node (node (lf 83418980840614172431630340) (lf 9371909858729212428340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 8560081961807954444302) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 882806687403638840) (lf 122609976631447) (lf 122609976631447)) (lf 1040497)) (node (node (lf 103364831690892) (lf 963882478497087564) (lf 103364831690892) (lf 103364831690892)) (node (lf 12685058221) (lf 6789095455934860443670) (lf 12685058221) (lf 12685058221)) (lf 14899937440) (lf 3506491))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 137999447457824) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 7969822186842263846938) (lf 7047159881) (lf 7047159881)) (lf 7449927759)) (node (node (lf 9731940491) (lf 1144052852743716988) (lf 9731940491) (lf 9731940491)) (node (lf 3959857203) (lf 891789698207891468) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 792724799251415078) (lf 14295916691) (lf 14295916691)) (lf 8523800663)) (node (node (lf 963870386017198214) (lf 918834387595395126) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 891790797719519246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 8191210156016643063868) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 4228079631) (lf 954876378753957966) (lf 4228079631) (lf 4228079631)) (node (lf 17114325179) (lf 8191075027137100775446) (lf 17114325179) (lf 17114325179)) (lf 129757942939812) (lf 3342663))) (node (node (node (lf 319495) (lf 954863185486839862) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 972880880249536572) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 972862188082102298) (lf 14698537163) (lf 14698537163)) (lf 7583965233)) (node (node (lf 5435957263) (lf 963864886311043116) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 6493929531958414721038) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726246480931749908) (lf 7305757426680649449520) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1024123)) (node (node (lf 14563877015) (lf 1135007169977974838) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 6051252713483388846100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294605) (lf 1044938474623041596) (lf 51133398294605) (lf 51133398294605)) (lf 3277079)) (node (node (lf 12013838499) (lf 8855419056655101018196) (lf 12013838499) (lf 12013838499)) (node (lf 3825606689) (lf 6936804516513626652694) (lf 3825606689) (lf 3825606689)) (lf 1108016365720617126) (lf 3490135))) (node (node (node (lf 1253511) (lf 1035940073541779532) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 6936651388628737638412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049612) (lf 7969822190140798730272) (lf 129756131049612) (lf 129756131049612)) (lf 679987)) (node (node (lf 1812111379) (lf 9371765743541136310324) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 8559982882616152113166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1044931877553176624) (lf 52232775720983) (lf 52232775720983)) (lf 139105000128700)) (node (node (lf 14698373275) (lf 981886981401952314) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 8560081965106489327636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604055) (lf 127550328897616) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 1368103) (lf 1080981566367072342) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 7969849206241004863510) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 909387) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 1144052852273938552) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 8191075029336124031002) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1974509)) (node (node (lf 13624254603) (lf 1135026961925505114) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 7231952416195958210572) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1044923081460252704) (lf 62127843418129) (lf 62127843418129)) (lf 2072821)) (node (node (lf 14295408787) (lf 9298194940028278063156) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 828740402130911246) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 7969885253729721565240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 991345)) (node (node (lf 2214813711) (lf 981896877006602316) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 693636811356061718) (lf 1564735) (lf 1564735)) (lf 843875) (lf 3547567))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 1130506872374657072) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 7010609509406131847194) (lf 14564270277) (lf 14564270277)) (lf 16175194319)) (node (node (lf 13758734477) (lf 819749698234925100) (lf 13758734477) (lf 13758734477)) (node (lf 12148170915) (lf 5534689832924518449166) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 8560118003799113007142) (lf 14698569923) (lf 14698569923)) (lf 7986667575)) (node (node (lf 2214797335) (lf 9298086854736732602422) (lf 2214797335) (lf 2214797335)) (node (lf 8120639543) (lf 1044913185855602702) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357961290) (lf 8560172059089269456956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244301)) (node (node (lf 6375530511) (lf 981897976518230094) (lf 6375530511) (lf 6375530511)) (node (lf 4228358177) (lf 738672808435154966) (lf 4228358177) (lf 4228358177)) (lf 57731273252903) (lf 3490127))) (node (node (node (lf 1368199) (lf 100064618807350) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 138001460723774) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 8560027928508030550048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1085498367919587504)) (node (node (lf 3288604689) (lf 1035922480349102124) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 7231799294908138962958) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 8191201142220318539824) (lf 134704738771141) (lf 134704738771141)) (lf 2072827)) (node (node (lf 12416458905) (lf 918836586618650682) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 7010483405318030360596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567303803656110156) (lf 891820484533469252) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3408159)) (node (node (lf 29140078370853) (lf 9298194957620464107604) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806195463340117327904) (lf 828744800982728726) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 13282160193960348811304) (lf 3227993))) (node (node (node (lf 1253509) (lf 1080977169192976462) (lf 1253509) (lf 1253509)) (node (lf 12819243179) (lf 6789095450437302304780) (lf 12819243179) (lf 12819243179)) (node (lf 44535523106831) (lf 7010609512704666730528) (lf 44535523106831) (lf 44535523106831)) (lf 2007251)) (node (node (lf 12013707411) (lf 9297996781644673400884) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 7010483402019495477262) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 7305757431078695960632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523800687)) (node (node (lf 10805797013) (lf 1080966173204283450) (lf 10805797013) (lf 10805797013)) (node (lf 8389107771) (lf 7969822183543728963604) (lf 8389107771) (lf 8389107771)) (lf 17114587355) (lf 3391797)) (node (node (lf 10847144912192706764806) (lf 9372081014206750490710) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13758931139) (lf 882787995705966614) (lf 13758931139) (lf 13758931139)) (lf 614443) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 846758100450377748) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 7010555466210603302938) (lf 5436416071) (lf 5436416071)) (lf 2072813)) (node (node (lf 11476885643) (lf 131950456012912) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 846753701128798220) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226405969936) (lf 792723699739787300) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007221)) (node (node (lf 7822230218758660702340) (lf 1144013269855305780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 8560117990604973473806) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691760790363645214744) (lf 1044936275599687736) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3416479)) (node (node (lf 4228128791) (lf 9298194953222417596492) (lf 4228128791) (lf 4228128791)) (node (lf 516151) (lf 8559982887014198624278) (lf 516151) (lf 516151)) (lf 15906709701) (lf 3260741))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 855785090914435128) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 8560136011600552755226) (lf 5302231115) (lf 5302231115)) (lf 1958119)) (node (node (lf 9731956875) (lf 7600977387255553949740) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 6789068429939049660430) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076883) (lf 855775194034716710) (lf 51133264076883) (lf 51133264076883)) (lf 16577781975)) (node (node (lf 3825410069) (lf 9298122883533751631926) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 6789077440436839301140) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825607806998102042) (lf 8191246184813662093372) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178773)) (node (node (lf 10551960982613844508686) (lf 9298239990318203011150) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228259873) (lf 747680006884605974) (lf 4228259873) (lf 4228259873)) (lf 131407277777063) (lf 3260753))) (node (node (node (lf 204817) (lf 918836587625283642) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 639588118269378572) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 7010555469509138186272) (lf 51132727140365) (lf 51132727140365)) (lf 132506990739632)) (node (node (lf 10805715087) (lf 1144008871808794668) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 5903651735997144842254) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070630109380) (lf 882802289357127728) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2072701)) (node (node (lf 1269787) (lf 9298086856935755857978) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 738671708118220820) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 999906875724759108) (lf 52232909938767) (lf 52232909938767)) (lf 3195173)) (node (node (lf 11342749859) (lf 1135023662652391508) (lf 11342749859) (lf 11342749859)) (node (lf 13624713411) (lf 7305757412386998288406) (lf 13624713411) (lf 13624713411)) (lf 132506789404873) (lf 3359067))) (node (node (node (lf 1384593) (lf 1135020364855738446) (lf 1384593) (lf 1384593)) (node (lf 12819243151) (lf 720652911562194956) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644899552838074382) (lf 7305766425083811184672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023603)) (node (node (lf 14161207443) (lf 9298086853637220974644) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8560009904213916385294) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 8191201146618365050936) (lf 119311441748119) (lf 119311441748119)) (lf 140203773386943)) (node (node (lf 12684845205) (lf 9372080998813587701818) (lf 12684845205) (lf 12684845205)) (node (lf 4094074925) (lf 846758099175309332) (lf 4094074925) (lf 4094074925)) (lf 122610245099727) (lf 3424567)) (node (node (lf 12282290339) (lf 9298239996915272777818) (lf 12282290339) (lf 12282290339)) (node (lf 14295867589) (lf 82469546754070) (lf 14295867589) (lf 14295867589)) (lf 1941675) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 855766399216762902) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 6936804518712649908250) (lf 5973286981) (lf 5973286981)) (lf 16980484269)) (node (node (lf 9887652990688889487364) (lf 138547525812344) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 7231979437793722482700) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 1044925280483409956) (lf 6107619411) (lf 6107619411)) (lf 8121147495)) (node (node (lf 118209782145171) (lf 9297996782744185028662) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 8560136005003482988558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 8560289150480558047288) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 6375858209) (lf 1135019264605880396) (lf 6375858209) (lf 6375858209)) (node (lf 8523341883) (lf 7010483406417541988374) (lf 8523341883) (lf 8523341883)) (lf 15637979301) (lf 3211591))) (node (node (node (lf 1351813) (lf 837768495797583924) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 855787289937690684) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 7969876230037792391194) (lf 13758980291) (lf 13758980291)) (lf 1974385)) (node (node (lf 1187857) (lf 918828890037256236) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 5682272792713718054926) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 828759094633889840) (lf 48933972254741) (lf 48933972254741)) (lf 8121032761)) (node (node (lf 5973155865) (lf 1035927977907241014) (lf 5973155865) (lf 5973155865)) (node (lf 833265998702641304) (lf 7969669061156398088212) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331868826) (lf 972880879779774524) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293461)) (node (node (lf 1319057) (lf 8043744303011894837332) (lf 1319057) (lf 1319057)) (node (lf 4094107681) (lf 792716003158392854) (lf 4094107681) (lf 4094107681)) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 598041) (lf 102263507845178) (lf 598041) (lf 598041)) (node (lf 130304812884133) (lf 666609716033650700) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 8560081971703559094304) (lf 112713566560397) (lf 112713566560397)) (lf 974947)) (node (node (lf 11879587985) (lf 7896026217641687826484) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 7010456380421731205134) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 8560181059691454447664) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389369917)) (node (node (lf 12550627475) (lf 8043744288718243676218) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 7305703368091958116372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087631) (lf 8560262136579375169606) (lf 6376087631) (lf 6376087631)) (lf 3162407)) (node (node (lf 11611218085) (lf 9298140915524447191126) (lf 11611218085) (lf 11611218085)) (node (lf 14161633475) (lf 8191201127926667378710) (lf 14161633475) (lf 14161633475)) (lf 893027) (lf 3490139))) (node (node (node (lf 1646761) (lf 1144030862511161428) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 6936768482219049484300) (lf 12819161231) (lf 12819161231)) (node (lf 131406606491791) (lf 8560145022098342395936) (lf 131406606491791) (lf 131406606491791)) (lf 1126035163149123762)) (node (node (lf 1220629) (lf 8043744285419708792884) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 6936768483318561112078) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 7969849224932702535736) (lf 135804250415303) (lf 135804250415303)) (lf 1148555359906676926)) (node (node (lf 12684894349) (lf 8855392030659290234956) (lf 12684894349) (lf 12684894349)) (node (lf 139100906021045) (lf 8560136008302017871892) (lf 139100906021045) (lf 139100906021045)) (lf 1144036915530088654) (lf 3359035)) (node (node (lf 8486322021408760414342) (lf 1080990362460094566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 1044917583902113814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056363) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 1135039055815180400) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 7231844337501482516506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389501005)) (node (node (lf 9597722763) (lf 1035947770123173978) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731369614) (lf 8560081960708442816524) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1071978770998018190) (lf 8560181050895361425440) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389566549)) (node (node (lf 10182981059645083369476) (lf 981883682867068980) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505339063) (lf 6936804512115580141582) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 7969876246530466807864) (lf 135804653068487) (lf 135804653068487)) (lf 8389599345)) (node (node (lf 103364428988556) (lf 9298122895628379537484) (lf 103364428988556) (lf 103364428988556)) (node (lf 16980091061) (lf 6936669408524805292054) (lf 16980091061) (lf 16980091061)) (lf 1818784) (lf 3522875))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 846766896543399972) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 828747000005984282) (lf 13490512069) (lf 13490512069)) (lf 8523735119)) (node (node (lf 13758472331) (lf 1144052852877934716) (lf 13758472331) (lf 13758472331)) (node (lf 3959873587) (lf 999876089399083020) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 8560081975002093977638) (lf 14698602707) (lf 14698602707)) (lf 8523800631)) (node (node (lf 963870385950048390) (lf 9298077847537477845046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 78071500242958) (lf 3825655861) (lf 3825655861)) (node (lf 977398781112287384) (lf 7969876248729490063420) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326217)) (node (node (lf 6375563279) (lf 9298113889528636407886) (lf 6375563279) (lf 6375563279)) (node (lf 17114325175) (lf 8560009908611962896406) (lf 17114325175) (lf 17114325175)) (lf 134155989450916) (lf 3440973))) (node (node (node (lf 581639) (lf 963870384741597238) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 103360737542204) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 6125057710773940551712) (lf 13893197963) (lf 13893197963)) (lf 132507192074417)) (node (node (lf 2214731789) (lf 9298122878036193493036) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 6789077437138304417806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 846773492338098224) (lf 119311307530437) (lf 119311307530437)) (lf 1040507)) (node (node (lf 10805780629) (lf 1144014369366933558) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 6493974571253223391252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 8560289152679581302844) (lf 68725718605909) (lf 68725718605909)) (lf 3326231)) (node (node (lf 12013854883) (lf 981901275053113428) (lf 12013854883) (lf 12013854883)) (node (lf 466993) (lf 7010591492808599076886) (lf 466993) (lf 466993)) (lf 1908841) (lf 3539287))) (node (node (node (lf 1384583) (lf 112159112495180) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 7010438364923710062604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756131000460) (lf 828750298540867616) (lf 129756131000460) (lf 129756131000460)) (lf 111830139851395718072385586)) (node (node (lf 1812127763) (lf 7527109350565335220276) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 6493974567954688507918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1044931877553274928) (lf 48934106488855) (lf 48934106488855)) (lf 139105000063164)) (node (node (lf 120409073868947) (lf 9298140900131284402234) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 6936804515414115024916) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 1044957166320730192) (lf 8523604047) (lf 8523604047)) (lf 3326247)) (node (node (lf 10846928731713944436742) (lf 9298239994716249522262) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 11953868501719538221060) (lf 855766398747000854) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 909355) (lf 3342685)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 138001326563388) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 8560009910810986151962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980517101)) (node (node (lf 10403045515) (lf 126452897874022) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 828739302619283468) (lf 7583703085) (lf 7583703085)) (node (lf 12396576851988690042896) (lf 747687703466000420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16980549845)) (node (node (lf 12147957909) (lf 1080962874669400116) (lf 12147957909) (lf 12147957909)) (node (lf 105015642841239) (lf 7969822180245194080270) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 8191246182614638837816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 4228128795) (lf 9298140910026889052236) (lf 4228128795) (lf 4228128795)) (node (lf 4228341815) (lf 7969687076654419230742) (lf 4228341815) (lf 4228341815)) (lf 811075) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417387) (lf 846777891659677752) (lf 1417387) (lf 1417387)) (node (lf 15638012101) (lf 846761397710192666) (lf 15638012101) (lf 15638012101)) (lf 1974511)) (node (node (lf 7527046280383705464964) (lf 9297978762848117375020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 5682263785514463297550) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 7010609516003201613862) (lf 14698569875) (lf 14698569875)) (lf 17114783975)) (node (node (lf 3825410071) (lf 954863184614424630) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 5682272796012252938260) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 891816085681651772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260685)) (node (node (lf 6375858199) (lf 9298140911126400680014) (lf 6375858199) (lf 6375858199)) (node (lf 4228325425) (lf 8560027923010472411158) (lf 4228325425) (lf 4228325425)) (lf 108203214782563847118798918) (lf 3178833))) (node (node (node (lf 1630343) (lf 1135007170581987382) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 5903597691702104670220) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 8560036935707285307424) (lf 1679437) (lf 1679437)) (lf 1085498367919587504)) (node (node (lf 5436088337) (lf 9298194935630231552044) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 7305586271203111387150) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307415701) (lf 8560136023695180660784) (lf 119311307415701) (lf 119311307415701)) (lf 2089211)) (node (node (lf 14563942553) (lf 9298077849736501100602) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559987) (lf 720657309608706068) (lf 105016045559987) (lf 105016045559987)) (node (lf 1567320846287716436) (lf 8560181070686570725444) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3490079)) (node (node (lf 10773132748219717271556) (lf 1080980466855444564) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1597507) (lf 8191183113528157863958) (lf 1597507) (lf 1597507)) (lf 13282196222757367775272) (lf 3277145))) (node (node (node (lf 1384581) (lf 1080977169327194190) (lf 1384581) (lf 1384581)) (node (lf 11879669903) (lf 6493974566855176880140) (lf 11879669903) (lf 11879669903)) (node (lf 52232238784527) (lf 846764696245076000) (lf 52232238784527) (lf 52232238784527)) (lf 2007219)) (node (node (lf 14161191059) (lf 9371783757939645825076) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 7231844330904412749838) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215052822) (lf 846777890384609336) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457101795695841518534718)) (node (node (lf 10805797005) (lf 9298239979323086733370) (lf 10805797005) (lf 10805797005)) (node (lf 33539064504365) (lf 828743701471100948) (lf 33539064504365) (lf 33539064504365)) (lf 14967038159) (lf 3424565)) (node (node (lf 10847144912192639614982) (lf 1035947769116541018) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295802051) (lf 7969876227838769135638) (lf 14295802051) (lf 14295802051)) (lf 109412288176133264657432618) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 828744801452490774) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 792718202181648410) (lf 5973286983) (lf 5973286983)) (lf 1941709)) (node (node (lf 13624369291) (lf 1135039056553410672) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 7969840193544191967244) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 828752496758816804) (lf 1728595) (lf 1728595)) (lf 16443416757)) (node (node (lf 1237015) (lf 9372080995515052818484) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 7010609502809062080526) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048106303450790821912) (lf 972878680756518968) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3514795)) (node (node (lf 6375612439) (lf 1080976068808933452) (lf 6375612439) (lf 6375612439)) (node (lf 1040447) (lf 6493974572352735019030) (lf 1040447) (lf 1040447)) (lf 15906709669) (lf 3293509))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 1400995) (lf 101161714286648) (lf 1400995) (lf 1400995)) (node (lf 6107537483) (lf 855768597770256410) (lf 6107537483) (lf 6107537483)) (lf 17114718415)) (node (node (lf 13892722831) (lf 7896125292435443646508) (lf 13892722831) (lf 13892722831)) (node (lf 12550824099) (lf 6936642382528994508814) (lf 12550824099) (lf 12550824099)) (node (lf 51132995624981) (lf 6936804530807277813808) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943)) (node (node (lf 5972893717) (lf 8855419040162426601526) (lf 5972893717) (lf 5972893717)) (node (lf 833265998702641304) (lf 6936651393026784149524) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 972880879511273532) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 10551960982613441822734) (lf 1135020364117508174) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 516145) (lf 6789194535126662774806) (lf 516145) (lf 516145)) (lf 135805324288199) (lf 3342673))) (node (node (node (lf 335889) (lf 954865384510095418) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 8559928838321111941132) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 7231916398394055458848) (lf 51132458639373) (lf 51132458639373)) (lf 958547)) (node (node (lf 11879456911) (lf 9372080991117006307372) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 6493947546356924235790) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 882802290162434096) (lf 972894631594852500) (lf 972894631594852500)) (lf 8389566557)) (node (node (lf 6107127819) (lf 8855392020763685584954) (lf 6107127819) (lf 6107127819)) (node (lf 103916399583387) (lf 8560027921910960783380) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 972886377069412422) (lf 69825364451415) (lf 69825364451415)) (lf 3260709)) (node (node (lf 99517413499043) (lf 1144030862041350228) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 846759198686937110) (lf 14161584323) (lf 14161584323)) (lf 16175145161) (lf 3391835))) (node (node (node (lf 1646737) (lf 963886877416013908) (lf 1646737) (lf 1646737)) (node (lf 16040583345) (lf 720652912367501324) (lf 16040583345) (lf 16040583345)) (node (lf 122609439695047) (lf 855771895499833376) (lf 122609439695047) (lf 122609439695047)) (lf 2056403)) (node (node (lf 12013756563) (lf 954862085102796852) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 6789140487533087719438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 8560136028093227171896) (lf 122610110881991) (lf 122610110881991)) (lf 1148555360443678942)) (node (node (lf 12684845197) (lf 927853681478058060) (lf 12684845197) (lf 12684845197)) (node (lf 8389107765) (lf 7969840197942238478356) (lf 8389107765) (lf 8389107765)) (lf 140202699612375) (lf 3473719)) (node (node (lf 15503515811) (lf 1135026961187274842) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 1044917583902015510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958091) (lf 3260777)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 846761398985261082) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 7010591495007622332442) (lf 7047028805) (lf 7047028805)) (lf 15906480301)) (node (node (lf 9887797105876965343236) (lf 139646903238776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961228892078224) (lf 7305793435686459179020) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430150867) (lf 1044925280483508260) (lf 14430150867) (lf 14430150867)) (lf 8121147479)) (node (node (lf 819738705199775878) (lf 9371783759039157452854) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 7231979438893234110478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 855787288662622268) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 1812127759) (lf 1144026463994839116) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 7231844335302459260950) (lf 8523341879) (lf 8523341879)) (lf 16443285669) (lf 3227975))) (node (node (node (lf 1613957) (lf 1135006071204577332) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 882808887701962812) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 891797393983979546) (lf 14698520779) (lf 14698520779)) (lf 7584161873)) (node (node (lf 1140973581) (lf 927836089292013612) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 5903633721598635327502) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 8560118009296671146032) (lf 51132995510293) (lf 51132995510293)) (lf 8120901689)) (node (node (lf 10268893333) (lf 9298194941127789690934) (lf 10268893333) (lf 10268893333)) (node (lf 101717040758936) (lf 5903651739295679725588) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126021967331803290) (lf 8191327249606954909756) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326229)) (node (node (lf 2617548835) (lf 8855401042256591503444) (lf 2617548835) (lf 2617548835)) (node (lf 499769) (lf 7969786155846221561878) (lf 499769) (lf 499769)) (lf 135805189808295) (lf 3408215))) (node (node (node (lf 598057) (lf 102263642062906) (lf 598057) (lf 598057)) (node (lf 130304812884109) (lf 6051207673089068548108) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 6936804522011184791584) (lf 130305886822541) (lf 130305886822541)) (lf 974931)) (node (node (lf 792721505079378060) (lf 8043600170231632674868) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 6936804533563976614036) (lf 7231817309306648477710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070629994644) (lf 972874282441506864) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 114852565098911132447113276)) (node (node (lf 14698111123) (lf 963872582892437562) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 792714903646765076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604059) (lf 999907975236386886) (lf 8523604059) (lf 8523604059)) (lf 3211559)) (node (node (lf 12148088997) (lf 9371927891819419615318) (lf 12148088997) (lf 12148088997)) (node (lf 945866985711370435) (lf 7231979443291280621590) (lf 945866985711370435) (lf 945866985711370435)) (lf 893003) (lf 3539291))) (node (node (node (lf 7379454317793767374980) (lf 117656670634070) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040583311) (lf 7231916387398939181068) (lf 16040583311) (lf 16040583311)) (node (lf 1071978770998051014) (lf 882793493264105504) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2007157)) (node (node (lf 46732801155093) (lf 8855401024664405458996) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 792711605111881742) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 855785090444673080) (lf 119311441649815) (lf 119311441649815)) (lf 9408965512754617893054)) (node (node (lf 846764701211852940) (lf 954875279242330188) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685107373) (lf 1044916484390387732) (lf 12685107373) (lf 12685107373)) (lf 14967054497) (lf 3391803)) (node (node (lf 1384489) (lf 9298240003512342544486) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 6493974574551758274586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1663147) (lf 3391851))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 1144046255204139120) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 720660608143589402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389500973)) (node (node (lf 10403029131) (lf 119855693889626) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731336846) (lf 6936804511016068513804) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434573) (lf 87967104892960) (lf 62127843434573) (lf 62127843434573)) (lf 8389566517)) (node (node (lf 10182981059645284720644) (lf 9298140896832749518900) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 7010591488410552565774) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 882806688208945208) (lf 122609976533143) (lf 122609976533143)) (lf 1024121)) (node (node (lf 103364831641740) (lf 9371909871923351961676) (lf 103364831641740) (lf 103364831641740)) (node (lf 16980091053) (lf 7010456384819777716246) (lf 16980091053) (lf 16980091053)) (lf 14899937440) (lf 3350935))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 846767996055027750) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 8191183115727181119514) (lf 14564270279) (lf 14564270279)) (lf 16175194343)) (node (node (lf 11611021453) (lf 6862999537914772619308) (lf 11611021453) (lf 11611021453)) (node (lf 12282405043) (lf 1044912086343876620) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 6936804525309719674918) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 1253401) (lf 7896134305132256542774) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 1044913185855504398) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 882808887232200764) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 6375858203) (lf 963883578008715342) (lf 6375858203) (lf 6375858203)) (node (lf 139650796044470) (lf 6789140491931134230550) (lf 139650796044470) (lf 139650796044470)) (lf 134156257886372) (lf 3440975))) (node (node (node (lf 1171591) (lf 981884783251111990) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 999902478013808700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 6789140497428692369440) (lf 14698504387) (lf 14698504387)) (lf 132507057856689)) (node (node (lf 3288473613) (lf 981879284820557868) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 6936651389728249266190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 7969840213335401267248) (lf 119311307530389) (lf 119311307530389)) (lf 1007707)) (node (node (lf 12416393365) (lf 9372080996614564446262) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 6789122476433113088020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 1044939574134571070) (lf 68725718605901) (lf 68725718605901)) (lf 3162395)) (node (node (lf 801734203301724323) (lf 9298140914424935563348) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 466977) (lf 828744800177422358) (lf 466977) (lf 466977)) (lf 66528037642343) (lf 3178841))) (node (node (node (lf 1646727) (lf 112159246712908) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 7231799293808627335180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 8191183119025716002848) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 10134659219) (lf 8855274923874838855732) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 6789122473134578204686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 8560289146082511536176) (lf 52232641372183) (lf 52232641372183)) (lf 1139548161054703804)) (node (node (lf 120409073868939) (lf 1035930176930496570) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124085) (lf 7231952420594004721684) (lf 4094124085) (lf 4094124085)) (lf 14967070935) (lf 3375405)) (node (node (lf 10847144904496058220550) (lf 1135024762164019286) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953868503918762827780) (lf 8191210135125922136086) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 811083) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 846753702403866636) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 6789140494130157486106) (lf 1646665) (lf 1646665)) (lf 16175177933)) (node (node (lf 11476787339) (lf 1135033558995271782) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 828739303424589836) (lf 11879686313) (lf 11879686313)) (node (lf 101553901283135817486237712) (lf 6789194542823244169252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16980549813)) (node (node (lf 14295441557) (lf 9298239976024551850036) (lf 14295441557) (lf 14295441557)) (node (lf 100617327796375) (lf 828740402936217614) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 101161244426296) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 6375612443) (lf 9371927886321861476428) (lf 6375612443) (lf 6375612443)) (node (lf 516155) (lf 693636812161368086) (lf 516155) (lf 516155)) (lf 811043) (lf 3195205))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 846777893270290488) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 846761398515499034) (lf 15638143177) (lf 15638143177)) (lf 17114718439)) (node (node (lf 1171471) (lf 837764096744439852) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 5903624714399380570126) (lf 12550856883) (lf 12550856883)) (node (lf 8043744303020015894674) (lf 846767995585265702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114783959)) (node (node (lf 5972893719) (lf 8043744286519220420662) (lf 5972893719) (lf 5972893719)) (node (lf 8120639541) (lf 5903633724897170210836) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357895706) (lf 7969885255928744820796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221)) (node (node (lf 6375858191) (lf 1035941172046774350) (lf 6375858191) (lf 6375858191)) (node (lf 4228325409) (lf 6936723451720333836310) (lf 4228325409) (lf 4228325409)) (lf 108203214782563847118798886) (lf 3211601))) (node (node (node (lf 204807) (lf 1135007170716205110) (lf 204807) (lf 204807)) (node (lf 95119232770189) (lf 6493893502061884063756) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 6789194540624220913696) (lf 51132727140421) (lf 51132727140421)) (lf 132507124990128)) (node (node (lf 5436219409) (lf 1080958476622889004) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 675618014800035854) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 855780691592855600) (lf 134704738771093) (lf 134704738771093)) (lf 2056411)) (node (node (lf 14564139161) (lf 7896134307331279798330) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 8560009907512451268628) (lf 105016045559979) (lf 105016045559979)) (node (lf 1567320846287667276) (lf 999906875724660804) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3522847)) (node (node (lf 95119098552483) (lf 9298239993616737894484) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 8560117995003019984918) (lf 4765294659) (lf 4765294659)) (lf 16175145191) (lf 3293529))) (node (node (node (lf 1646725) (lf 113258758340686) (lf 1646725) (lf 1646725)) (node (lf 12819243175) (lf 6789122472035066576908) (lf 12819243175) (lf 12819243175)) (node (lf 52232104501263) (lf 846764697050382368) (lf 52232104501263) (lf 52232104501263)) (lf 2056439)) (node (node (lf 10403111059) (lf 918833288083767348) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 720654011073822734) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 7969840217733447778360) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204310388959)) (node (node (lf 12684894363) (lf 1135009369001230394) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860085) (lf 8560117993903508357140) (lf 68723570860085) (lf 68723570860085)) (lf 17114587351) (lf 3522869)) (node (node (lf 11342766243) (lf 9298194960918998990938) (lf 11342766243) (lf 11342766243)) (node (lf 117111747322053) (lf 891795194960723990) (lf 117111747322053) (lf 117111747322053)) (lf 1958125) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 828744803063103510) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 792718202986954778) (lf 7047028807) (lf 7047028807)) (lf 1941677)) (node (node (lf 7453250302387237781643) (lf 1144046255808168048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 8191201122429109239820) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 828752497564123172) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 5838921751) (lf 7527109351664846848054) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 846754800640425998) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900403601495359512) (lf 999900278654992440) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3547567)) (node (node (lf 4228128783) (lf 9298239989218691383372) (lf 4228128783) (lf 4228128783)) (node (lf 4228341815) (lf 6789122477532624715798) (lf 4228341815) (lf 4228341815)) (lf 16443580613) (lf 3342661))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 1532075) (lf 101163324899384) (lf 1532075) (lf 1532075)) (node (lf 6107553867) (lf 8191210137324945391642) (lf 6107553867) (lf 6107553867)) (lf 2089199)) (node (node (lf 13892706443) (lf 8043699245025388494892) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 7010429358823966933006) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 7010591507102250238000) (lf 51133264076869) (lf 51133264076869)) (lf 16577650871)) (node (node (lf 3825475609) (lf 981884782378696758) (lf 3825475609) (lf 3825475609)) (node (lf 101717040857256) (lf 7010438369321756573716) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610245001371) (lf 999902477678149692) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 1318945) (lf 1144027563506466894) (lf 1318945) (lf 1318945)) (node (lf 516129) (lf 6936768487716607623190) (lf 516129) (lf 516129)) (lf 135805324288167) (lf 3375445))) (node (node (node (lf 598033) (lf 963872583764852794) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 6493920523659648335884) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 792721500716531744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958515)) (node (node (lf 10805715085) (lf 7600878312461798129716) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 6789095451536813932558) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109332) (lf 8560172052492199690288) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8389566525)) (node (node (lf 6107389979) (lf 954865383637680186) (lf 6107389979) (lf 6107389979)) (node (lf 105015911276699) (lf 6789194534027151147028) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 108857825820742) (lf 6376087639) (lf 6376087639)) (lf 3309861)) (node (node (lf 11611185315) (lf 9372081013107238862932) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 7969840199041750106134) (lf 13624729795) (lf 13624729795)) (lf 16175145129) (lf 3440987))) (node (node (node (lf 1384601) (lf 981901275925528660) (lf 1384601) (lf 1384601)) (node (lf 16040468623) (lf 8560009903114404757516) (lf 16040468623) (lf 16040468623)) (node (lf 122609439694991) (lf 855771896305139744) (lf 122609439694991) (lf 122609439694991)) (lf 2056371)) (node (node (lf 14161240211) (lf 9298113875234985246772) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 6936714440123032567822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 7305766438277950718008) (lf 135804653084887) (lf 135804653084887)) (lf 1148555360443678910)) (node (node (lf 10805747853) (lf 9298086866831360507980) (lf 10805747853) (lf 10805747853)) (node (lf 8389107757) (lf 846758099980615700) (lf 8389107757) (lf 8389107757)) (lf 140202699612367) (lf 3506487)) (node (node (lf 127005875298467) (lf 1144034160576233562) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 972859989058846742) (lf 1630279) (lf 1630279)) (lf 1958059) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 137999044804634) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 7305739400187512029210) (lf 5973352521) (lf 5973352521)) (lf 7584211023)) (node (node (lf 81000834017446539126980612) (lf 139647037456504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8191237151226128269324) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 6789194543922755797030) (lf 14698586323) (lf 14698586323)) (lf 8121147447)) (node (node (lf 963853893275631750) (lf 7896125297933001785398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 855761999895183374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 7969849227131725791292) (lf 14564384921) (lf 14564384921)) (lf 3227913)) (node (node (lf 4228079639) (lf 9372081008709192351820) (lf 4228079639) (lf 4228079639)) (node (lf 12819325111) (lf 720658409120333846) (lf 12819325111) (lf 12819325111)) (lf 134156258181316) (lf 3260743))) (node (node (node (lf 122887) (lf 837769595174993974) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 891816086956720188) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8560181047596826542106) (lf 13758980235) (lf 13758980235)) (lf 7584161841)) (node (node (lf 2214731791) (lf 9298086849239174463532) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 6051207674188580175886) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632900) (lf 7010609521500759752752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66527500640313)) (node (node (lf 10805780631) (lf 1080963974181027894) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 6789095454835348815892) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020317460381850) (lf 8560262131081817030716) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162391)) (node (node (lf 11208532131) (lf 963886876543598676) (lf 11208532131) (lf 11208532131)) (node (lf 499761) (lf 792716003963699222) (lf 499761) (lf 499761)) (lf 1108016365787996358) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 1135009369739460666) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 6493929530858903093260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756131049668) (lf 7010591498306157215776) (lf 129756131049668) (lf 129756131049668)) (lf 974899)) (node (node (lf 1204243) (lf 819754096281436212) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 693632413309550606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 96763197915184) (lf 1761367) (lf 1761367)) (lf 139105000128748)) (node (node (lf 12550627467) (lf 9298122885732774887482) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 7969786154746709934100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 1044953867785797712) (lf 69825364418639) (lf 69825364418639)) (lf 3227943)) (node (node (lf 12148121765) (lf 1035945570093285462) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 7305766419586253045782) (lf 1613893) (lf 1613893)) (lf 892971) (lf 3178845))) (node (node (node (lf 1006739467) (lf 117656804851798) (lf 1006739467) (lf 1006739467)) (node (lf 855780697633505422) (lf 792710505600253964) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 999912930287337614) (lf 882793494069411872) (lf 999912930287337614) (lf 999912930287337614)) (lf 8389599349)) (node (node (lf 10182836929063844724740) (lf 963869284357554228) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 7969786151448175050766) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 8191210153817619808312) (lf 135804250415255) (lf 135804250415255)) (lf 1040509)) (node (node (lf 87971266199692) (lf 9298113888429124780108) (lf 87971266199692) (lf 87971266199692)) (node (lf 139100906021037) (lf 5903651740395191353366) (lf 139100906021037) (lf 139100906021037)) (lf 1818840) (lf 3440955)) (node (node (lf 2751782949) (lf 1135033558257041510) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 6789122479731647971354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1126030764565676202) (lf 3441003))))) (node (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 9372081028500401651824) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 720660608948895770) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315497005)) (node (node (lf 11476770955) (lf 119855828107354) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176328683662) (lf 7010591487311040937996) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418185) (lf 1044923081460154400) (lf 62127843418185) (lf 62127843418185)) (lf 7852433461)) (node (node (lf 12147925139) (lf 1035926878395613236) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 7305739393590442262542) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 891813886658396216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1024113)) (node (node (lf 2214813719) (lf 8855419052257054507084) (lf 2214813719) (lf 2214813719)) (node (lf 1135011022429913260) (lf 7231817313704694988822) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1769632) (lf 3522881))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 846773493613166640) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 8560117997202043240474) (lf 15638012103) (lf 15638012103)) (lf 17114734831)) (node (node (lf 13758505101) (lf 9297969755648862617644) (lf 13758505101) (lf 13758505101)) (node (lf 12550840499) (lf 999876089399181324) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 828753596270444582) (lf 14430134419) (lf 14430134419)) (lf 7986798647)) (node (node (lf 1677910037) (lf 927841586850152502) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 999877188910809102) (lf 66524279136309) (lf 66524279136309)) (node (lf 52233044189211) (lf 8191237177614407335996) (lf 52233044189211) (lf 52233044189211)) (lf 3195149)) (node (node (lf 4228046863) (lf 9298122896727891165262) (lf 4228046863) (lf 4228046863)) (node (lf 4228358201) (lf 6936714444521079078934) (lf 4228358201) (lf 4228358201)) (lf 1892455) (lf 3457359))) (node (node (node (lf 1237127) (lf 100064484589622) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 1044938474623098940) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 6936714450018637217824) (lf 14698504331) (lf 14698504331)) (lf 132507124990184)) (node (node (lf 5435957261) (lf 9298140892434703007788) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 7010438366023221690382) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 846773493143404592) (lf 117112149942421) (lf 117112149942421)) (lf 1007675)) (node (node (lf 14563877013) (lf 7896125300132025040954) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 6936696429023057936404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718556749) (lf 8560262132181328658494) (lf 68725718556749) (lf 68725718556749)) (lf 3359007)) (node (node (lf 1351717) (lf 1035944470581657684) (lf 1351717) (lf 1351717)) (node (lf 401441) (lf 7969822184643240591382) (lf 401441) (lf 401441)) (lf 66528037642281) (lf 3211609))) (node (node (node (lf 1187973) (lf 954876379626373198) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 675616915288408076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 8560118000500578123808) (lf 52232238784583) (lf 52232238784583)) (lf 2056437)) (node (node (lf 10403094675) (lf 837768494790950964) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 6936696425724523053070) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 7010609525898806263864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089087)) (node (node (lf 981886983751221386) (lf 9298194943326812946490) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124077) (lf 828743700665794580) (lf 4094124077) (lf 4094124077)) (lf 14967070927) (lf 3375413)) (node (node (lf 88859811120682653817520134) (lf 1144031961552978006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289283) (lf 8560145016600784257046) (lf 117111747289283) (lf 117111747289283)) (lf 811051) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 846754801915494414) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 6936768489915630878746) (lf 4899528773) (lf 4899528773)) (lf 16175177901)) (node (node (lf 13624270987) (lf 131950321795184) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 8191183108030599725068) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226540187664) (lf 6936768495413189017636) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2007253)) (node (node (lf 14295670933) (lf 1135006070466347060) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 8191183109130111352846) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 999900278654894136) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 2214780943) (lf 1035940072535146572) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 8191048005539336503318) (lf 8523341883) (lf 8523341883)) (lf 16443613417) (lf 3227973))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 1130506872911527992) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8191201130125690634266) (lf 1663051) (lf 1663051)) (lf 16040911055)) (node (node (lf 9961593089371192508422) (lf 9297996777246626889772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 6493920524759159963662) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 8560136018197622521894) (lf 1744981) (lf 1744981)) (lf 17114783927)) (node (node (lf 2214797333) (lf 963870383869182006) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119913) (lf 6493929535256949604372) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584816600607743361050) (lf 891816086486958140) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535)) (node (node (lf 10551960982613844508694) (lf 1080977168320561230) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 516153) (lf 7305658333195195957270) (lf 516153) (lf 516153)) (lf 108203214782563297027211302) (lf 3244369))) (node (node (node (lf 204805) (lf 1144014369836744758) (lf 204805) (lf 204805)) (node (lf 103915728511141) (lf 6789041407241773760524) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 6936768493214165762080) (lf 44535388872717) (lf 44535388872717)) (lf 132507124957360)) (node (node (lf 9731956877) (lf 1135001672419835948) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 675618015605342222) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 8560145030894435418160) (lf 134704470204565) (lf 134704470204565)) (lf 2056379)) (node (node (lf 7969822190145161576596) (lf 927843785873408058) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559963) (lf 6493992585651732906004) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 1044942872669454404) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 99517145063587) (lf 9372026969911710318676) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277955) (lf 7010609507207108591638) (lf 13356277955) (lf 13356277955)) (lf 15638257833) (lf 3342681))) (node (node (node (lf 1253521) (lf 1135020364721520718) (lf 1253521) (lf 1253521)) (node (lf 11879637135) (lf 7231844329804901122060) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 7231979448788838760480) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023635)) (node (node (lf 12013723795) (lf 927840487338524724) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 720654011879129102) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 846777891189915704) (lf 122610110882003) (lf 122610110882003)) (lf 140204310257855)) (node (node (lf 10403094669) (lf 1144016568390189114) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860077) (lf 7231970434992514236436) (lf 68723570860077) (lf 68723570860077)) (lf 17114587343) (lf 3408183)) (node (node (lf 100616656707747) (lf 1080983765390327898) (lf 100616656707747) (lf 100616656707747)) (node (lf 14295834821) (lf 8191246163922941165590) (lf 14295834821) (lf 14295834821)) (lf 1941707) (lf 3506535)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 846759199962005526) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 8560081968405024210970) (lf 5436416069) (lf 5436416069)) (lf 16980484301)) (node (node (lf 42334217707533) (lf 138547391594616) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030833321) (lf 8560136003903971360780) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107603027) (lf 846766895268331556) (lf 6107603027) (lf 6107603027)) (lf 8523817079)) (node (node (lf 84023517546404981246148614) (lf 837769594302578742) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 846754801445732366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601361141784) (lf 1044936275599786040) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3383707)) (node (node (lf 6375612431) (lf 9372026965513663807564) (lf 6375612431) (lf 6375612431)) (node (lf 69823216705591) (lf 6936696430122569564182) (lf 69823216705591) (lf 69823216705591)) (lf 16443580581) (lf 3162439))) (node (node (node (lf 1220741) (lf 1135001673158066220) (lf 1220741) (lf 1220741)) (node (lf 1400971) (lf 999900278990553144) (lf 1400971) (lf 1400971)) (node (lf 13893214411) (lf 8560145018799807512602) (lf 13893214411) (lf 13893214411)) (lf 1958095)) (node (node (lf 927820697673220230) (lf 8486421102795223040044) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6863008549520194945170) (lf 666610815545278478) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076821) (lf 828759093828583472) (lf 51133264076821) (lf 51133264076821)) (lf 8121032793)) (node (node (lf 5972959257) (lf 9298140897932261146678) (lf 5972959257) (lf 5972959257)) (node (lf 101717040857240) (lf 675621313334919188) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126021967331868874) (lf 1044938474622943292) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277077)) (node (node (lf 1319065) (lf 9372081009808703979598) (lf 1319065) (lf 1319065)) (node (lf 4094107697) (lf 7010555464011580047382) (lf 4094107697) (lf 4094107697)) (lf 128108608413863) (lf 3424597))) (node (node (node (lf 335897) (lf 963872583899070522) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 6789068428839538032652) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 792721501521838112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1007735)) (node (node (lf 11879456909) (lf 7822239241346715402292) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 6936669404126758780942) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 891809488611885104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389501021)) (node (node (lf 10404369013426299748362) (lf 9298113878533520130106) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015911211163) (lf 6936768486617095995412) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1044943972181082182) (lf 69825364451407) (lf 69825364451407)) (lf 3326245)) (node (node (lf 12148056227) (lf 981902374564741206) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 846759199492243478) (lf 14161600707) (lf 14161600707)) (lf 1080992019110232232) (lf 3473755))) (node (node (node (lf 1646745) (lf 116557159006292) (lf 1646745) (lf 1646745)) (node (lf 12819193999) (lf 738667310071709708) (lf 12819193999) (lf 12819193999)) (node (lf 122609439662223) (lf 8191210140623480274976) (lf 122609439662223) (lf 122609439662223)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 9371900851529957670964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 6789149494732342476814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 855785089639366712) (lf 122610110881943) (lf 122610110881943)) (lf 1148555360443547838)) (node (node (lf 12684894357) (lf 7896161338824648720460) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 8191201126827155750932) (lf 12685107381) (lf 12685107381)) (lf 140202699579599) (lf 3522871)) (node (node (lf 15503646887) (lf 9372081016405773746266) (lf 15503646887) (lf 15503646887)) (node (lf 56630687948871) (lf 999881586957320214) (lf 56630687948871) (lf 56630687948871)) (lf 2056395) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 846764697520144416) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 828746999200677914) (lf 7047094345) (lf 7047094345)) (lf 8523735143)) (node (node (lf 9887797121270329483268) (lf 1144052852273938437) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 8560172032700990390284) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 6936768496512700645414) (lf 14295916739) (lf 14295916739)) (lf 8523800679)) (node (node (lf 7896026202252887867526) (lf 8043699250522946633782) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 855762000700489742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 855787289467928636) (lf 14564368585) (lf 14564368585)) (lf 3260681)) (node (node (lf 6375563287) (lf 7896161339924160348238) (lf 6375563287) (lf 6375563287)) (node (lf 140200551866551) (lf 720658409925640214) (lf 140200551866551) (lf 140200551866551)) (lf 134156258181284) (lf 3293511))) (node (node (node (lf 188423) (lf 918834388602028086) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 103360737443900) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 1044919782925271066) (lf 13893198019) (lf 13893198019)) (lf 62129454063665)) (node (node (lf 3288473615) (lf 954857687056285740) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 6124994650483552600078) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 7231970450385677025328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643491687329514818043960)) (node (node (lf 12416393367) (lf 9298239977124063477814) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 7969687075554907602964) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 999902477678247996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543)) (node (node (lf 11476967587) (lf 9298122900026426048596) (lf 11476967587) (lf 11476967587)) (node (lf 499745) (lf 8560081966206000955414) (lf 499745) (lf 499745)) (lf 1108016365787996326) (lf 3473751))) (node (node (node (lf 1187975) (lf 1144016568860000314) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 6789077436038792790028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713499443340) (lf 828750297735561248) (lf 112713499443340) (lf 112713499443340)) (lf 811059)) (node (node (lf 1543675923) (lf 9297978767246163886132) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 693632414114856974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 999895880608383024) (lf 52232775721031) (lf 52232775721031)) (lf 1139548161054703804)) (node (node (lf 14698111115) (lf 8855419042361449857082) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 792714904452071444) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376054863) (lf 122052099670096) (lf 6376054863) (lf 6376054863)) (lf 3260711)) (node (node (lf 6641602578041397330052) (lf 9298194958719975735382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 855766397941694486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 909411) (lf 3244381))) (node (node (node (lf 1812045835) (lf 1135024762768031830) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731369638) (lf 7969786150348663422988) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1071970524325265550) (lf 8560172043696106668064) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131093)) (node (node (lf 10182981044251920580612) (lf 9298122882434240004148) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 792711605917188110) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 8560145035292481929272) (lf 122609976631495) (lf 122609976631495)) (lf 1040505)) (node (node (lf 103364831690900) (lf 8855401037858544992332) (lf 103364831690900) (lf 103364831690900)) (node (lf 16980091067) (lf 6493947550754970746902) (lf 16980091067) (lf 16980091067)) (lf 14899937440) (lf 3473723)) (node (node (lf 3288670247) (lf 1144040757646000230) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 6936696432321592819738) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941613) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p24613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c205440580961012201c04b0805102602584089acf012c6b346f78d961bda37ac6cb0de91be636586f88de71b2c37946fb8d961bea29dc6cd0a7514e6366853886c31b3c1b0453f8d9a14fa29bc6cd0a6d14f6366853c9c2b1b3470a46e18d921b8208ec0470239047e023811e8247011c0914121808e048205bc045016d02ae01a80aa822300dc088411b808e046a0efc03903bd0fce01d83f286b31b3c1ac435b8d9e0d6a1aec6cf06b90d7e367835e8dc71b2437146df8d921b7a36ec6c90db939a63608e689ccf1b047334e8382aa194c6b74e818d963a02385c70b001d3a062b786f29c5b1044716408f811e17f273fc05d01fa1ccc38d4e7d8c762ee273dc40707ae19e273cc23b047239de33c8e75894a129c0154e73993e32cc1778bb49ce339c462d83c3189d39c61e283c7196539be013801f089134be0c2817f010a02aa656cd2f0b5232b2736c3d5080939ae04780b69cd31b1436389629ccf1b1436189f69ccb0f1462b4e63829a0cca730c62918e310dc2404c0398e22ba42348c729737011c024832095d72bac5cd819b1805397e6038b9f03362bba6b8c4351ae139765ca8ae503362ff2123c2470bf9396e314864c9cb30e7c72447a7900e1e9a72bc16702f9395615082c29ca708a41b38db89ca30a7c19182f29c9f17d43264d839b06198a71fce3f00b9393602e8e3f013d392e3158235073a0a1a724c6270de9391e31486468fd71fac40c87a4815f00f4057471d90261c7402e4e2d891e38b402e4e4587ea11fa39ec81d0e79202e412880b0cc5390e3e38733903e1cca720c4190a2d38fe393871a9c7b011402482809c77050408d4e3985420a8c46f477190321dc2406c819101a198a3b4c8250ed138a671c8e2913b138e62a9855d135538de35284e71b7616aa71ac541133938ce3d68727903e1c9a718c14b01b201ea717c36706ca20dc0ee883a9c5b38b438e47c98f9238b640987ae9c57053403d4e298aae269a713c22906de0d12712c62b05051b9636486e49c470d1470d85309c43128c1eb840289b70c8418c80ed027e0472269c4d30cd2136a70fc3d7079e134270ec2b5056637226e9c6cb0c6a374a70dc7830f121f6a70cc6cb0d5618b437a42f98d520be26dbc6c91b6d37e66fc86f49c2f1f5427687bd90321ef270ac49d0a6d1ea63f387a89c233844308890e9c271e243c147ed900e1fb2708c6090e0e242a707cd7f104136e6363838b1b713626363838d02aa38341a185e91b1138361c68d6e9b7b16246de4e0b81a602da17cc11505f138261fb85aa87cf0f9c0154e0786fe1b3c3714d659aca381610f833c9c0710dc22e4dcb885601ea6b6c6cf1ad60d7c6b682b3056a372a3a2c81d0e891c7e38f805c9ad71b3c2fd8239047635aa700c21d0bad37fe24c84e89bfb1b3c1d086f89bf718343234df98ce20d623ffc7ff0bd537de31386f29bb3183c2208dd89beb18ac13f4df38dfa2442411c6cf0a7219dc1b047118e22208a6f8c60f08c137be11a85fc9bdb0fc422e4deb8cd619dc26a4de98c3602a413147d190561f426f3c4011ad1379634586e09bc7189c37c4de1815a06c26efc0ed0245377624f84a10055376e36786f29bb318a42fe4dd7888610fc01545af8b1216ba6eac6ad0de5374e1d086f48ff3085c108859e8e2f1c5c3fc85ea8fb317ac410882b0ff11c4e38987d89ba3148403d4dcf815209926e6c8250fa5372e2238dca82c7024c0b18dcb888a00aa6e4c43d087200aa6becd7d0fa5371e04983d901ea00aa6e2cdbf105d370e24b85410a51370611a82829b7f20643f54337866e17aa6dec3f70b5d36ee3f688070f7d36e615183409b6f1a2c36e4ce58c8218ec6724db58fa220ac4104db38c6207e26d8c0e502211c7e402871e9b5f0f3c20242e58076022422c80aa85b70b6c33582e49b5b128c29c4dab81d603a433c4da9854e0d626d3c11b0d6a04726b4c6b31ad1369627784f50cf1319e6338c4d041e3162633c20b041a319a6d1c0f5098614cc25645b98b7217f26d0c69105bd106e20d8c7f082e321a239c47307aa100a20dc41f083631ea6cfcd9f1b42101c1e7845c9b43108c22e4d9f88e6359a625c14d085a3672624c4370bf9310e6218c4b03fa3122621c2030412310a6cec049042a01ea6cdc63507493666115861b0a0710ec2fe44ff8a0613fc33c4d978096109c03d4d958c7a19046434d938d961aac33c4d9182d205b41714751903e1d4200ac0490029363e1088049037a07e26c6cd8b183205ac5424d8b82f205b453447978092085400ac1f9002a01ea3bcc81d0f2d195636086530a5a0d0c3e886550e2e208436d46538d821de43c087170e2620843ec852b0a5a194c2ed86da9b1319842974d878d92184434486de9b0b1b0c351839b0dd517662ec86db10421c5c3bc88090682179c33145d98bb2177433183411b07203440c877c9b0312746bac6cd0ace35d26bfc82b0ef135f6388882c9af71ad433c4245838e0a2412247878c2e1b8a38ac7150f0d35e60aa83489aef04540d745718d9a128c2b88d75888214da6b9c3f10b491dee412877a8ff710ac2eb4337904a1fea19ac33700ea0cd26b8c6c5092e150c2944d6f8d8a05541a246e58d161b926b6c53d0cee0d7a6b5c53d095212ac0154d698c6207dc2e04d6787aa102a37dc6af0df5359603780750535) (q (ReplayFast.packedGroup 6 0x3fa7b6c5971b553dae18482fd0cf13da679b80fe9ecf038407f4f658e6603fa7b1c1cb1ec3079c3ac874e8e731d5439c472f8e4e1cba7afc6150bfa09342cf4f5d9e6e026a002c2bf01fa1cdc3958753013600140e540af80fa02ba7adc083019e02da161c29f06460b0a6e5c03b1b953d6638f805d0e821e8408b800b07f13d5636788a50d9e1b247aa8f5791d20d9c4534f558d9e1b24457c37106ca22ba7a4c08301553d1e7a38f489e870da47a140bf817e02f462a4f53828a0b4419e4f51819603045714f4f828a0b8a7a6c30102413d2e7a388cf1e930da44564f4786ea0d9c4b64f458ce219dc2844819884620627a1c367118522961ba836906e62292799c2ad1e653d0609e812095d3066c5744f2f87223cba79fc361056a048a79ec2090e3d3c0e3418f029e770e8411a8dd30ce20d8279cc4951e013a263418e889e4f0ab41cf8f271e513cde39587369e6b0a841b283429e670e74798c23506c1115e21984569e5f04543548f2a9dd30e847744f2d81da0472795c323053e0bd2794c6af073e1bd2793c5f506c13c9614f880c9e4717a41a44f218d1a1b7a78fc5dd0db53c7611582629e371a4433c4f19845617f278bc6af07463c5631a86f49e2705541a34f11892e14aa6edc6351bb53c3e3828a049e1b07741714f0b86ee3c261538ec69dbb043c76e4ef785460e5477b4f079bae17f2331c7770cc539e673c835e9d8710dc3178ec28d4f1a9c34e89f89e0b188c6c24f038c061b6a780c11509d3143c2744eff8d521a744f04efd8c063a2a77dc11507ee13b277cc13b02353bde3ed87131c2620cc3ff85e31b093bd60ee859e847708ec1ae4dff822a37fa779c5fb04c53bc608a86a91bfd3bbe15183429ddb194c1a14eeb828204823b6c76d0cc53ba631a823510053b9e349810f09a93b9634784d49dc717a42984ee18a323b7e24d84d49dbb1a4c16f4edb82920cea76cc2a705bd3a9e1bd8ea684b309642fe4ed7827a046a757c4951d5d3b560ee8ed38c2a1692768c43b1d7d0d161b3822906893b3e31b85fc9d9b0d3c1d24ecb887614f2764c2a70cf13b1e11a835e9d8b10ec29b4ec3880211ea760c6ab0c5a1bca75fc61b0152118275ec7890f5d3aee21d8dec9d7305846b641c18382077a75bc3cf08050f9e08782a907ce136275ac62d0d56109421685bc9d6706e42c34eb181da369a757c50f09cd3ab638887ba8fa71c4c3e94eab84360cea754c0ed027e046a753c22f06bd3a9611185d69d470ddc1af4ea1927a1c1474fcd9f127d1ea621a84990fd21fbc6e687a90f8214c4238819b09d93a76332866f09a93a6e1418285046607e274cc4e70f7a1f5274bc2030e393a5611a83588d870e64361865c9d2719bc29b4e91905a3a3e6e687e69d1b17cc29b4e8b9b6a1b6a744c6050db53a1e08b873d0e1d3a0621b8ded8c2637b272cc08b1c15393604580b69c6f10dc23d4e2f8c6a3752716c6350df1389e309868f07e21672711c6111b6d382622085369bf318cc6ea4dcf8c2e1b72294c4990a8a10cc2944dc38c663a026d1c5f30de5367e30886890db935e624b8b9b886a14a2415c0ed023520962b284a30a6d207e11085d6903b18cc37947a58f4a1ef4273447d8be611f240cc3cf080d1f9e21987e69027010c7164811805a3932407c6c71c45176636085d89013162471b44db9736136a403c6a51c1120161b48e2e90071b2c6fc48018096367a3ffc6c71af11ff63658e588fef1b1c71347f38c36373a3f3c6c51b8513be2778da2868b1b1c1a240fd805e03f22d5c5890b55072e01881ca87c300cc1f043df80660f7a1f1c03307c50276016809c813300b404c409b805a026a04fc02d013d045e01f8116820300bc08041e5808207920f3c04103cd078e02081e283d701040f54105805e04121f2c03307c907a602081e8820700bc08140ff805e03fa1fdc04307f50ff602183fc87f3010c1fc43ff80860ffa2d6c5890b591e0e41587828f7320ac3dc474790561d1a007c805001d1e4640287908ebf20143af4753900a1d4a395c8050e551ec640287f28f3b20143d8479b900a1e723c7c8130f1d1d76409875c8e6b204c39a478990261e6a3bbc7890eed1db63c4876c8e9b1e243a647c18fce1f023a5c7e70e951f8e40387fe8ed720643b547b790321eda3c2c7850fc51e563c287948feb1e143fb47cf8f0a1f3a3d9c7850f651e863c287a08fcb1f943fa47618fca1d823aac7e50ea91c3640f870c8f1b207c3c6470b903a1c2a3acc81d0eb1198e40886628fa7203c33147839012198a2f5c8030bd51c8e40085ea8e431ff42f5405d8e46017238dc72100b91c6638d805c8e1f1c6402e400f8e1e003a386c70d001d1b0e3c18789106a1baa32ec55b073205541a186610d860d142f4865d0bc61bac41688250fa614c21a0c6c706810d26363834886871b1c1a143478d8e0d1a36dc6c10db51bae36186ea8a5b1b1429645318d8a14c2294c6c50a5114ae362852a8a5f1b142974e6d809639b2735c0451cd538ee0238e3a9c931b2c7244e0b808a382a742c60d1cb538860258e209bc71b2c6f14df78d9637da6fec6351bf937563658dd49b4f011c6d34db3809236ca6f2c6c91bc936c601b8db09b5f012c6d74ddf808e377a3c3c6c90f0d36b63668dac9b531b3c6d44473809611ca0fcc04903f1101e02584068817) (ReplayFast.packedGroup 6 0x32cc09f9058a0bf1de41fe84dd0241416682c8338a0bb07ec0128a290402081c1078c9f191e332c0fc85b520a9416651490590d223e8282dc0b715f1416607280ef03f6199416f813f06120cea82bc44d198d41562cb8fa0a0a707e464f5051831e06245da80ed181d3c6e1528f1aa09f0f3c21183f2a09b01f40408a79209705ac607504981a22be40b490478336303a81fd03f198d4116063844f0135410e228809aa07f05d40b48a79181e40f60638451206f01fc04d4ff988220fe27cbc49d0a791f762288cc68ebb11347bf4313829a0cea185c30b062619e2181c4250805001e3ee8cc9000e14642908303176a40c408e80e502fd0c0e6638cc31ff232fc22684170066001c62780cb0eba147c28c8521095e00fc0c3818f181e2be4022830314f206143c28037021e1c640fd903700f50c0e0b78f9716ae1cd41814ff9800e313c3ee8cc91986032c3ae851f0a321484257803b09962d5c0c2817f005e40c45da803f01be03fc0c7873315f20114067900900f633040fd8ff8a06f3ff47384f4d8196330a3a2c4e507f10c0e07f808901be1d1217dc30305f619e23eec519000e313c0c681930e891e16393878d20791d760038c4f0a321484514812f026a04a45ab8cb3176a131426680e5207d1d165da902b181d152e24e8538879718cc37c4007998615ec6648cc71bca147c28c8521095e06e40038b570eba1d143ee81fb044608546658c9f083e01047a68bb501be049c7b280ff018e1cec53c878502d6303c29383cb0a953d36664902b1e9a303c0d28cbc8fbb332419e903906761a4c152811d05c62ed401c807b008a1e760d48af88e8b2d5c6618cb302621f743a282d5207204745da80df01fe1cdc3ce872b206e410653c816b033e303a81bc451018e026c81b807d19822be402580b71b96119465f841709151f766618ccb0c9e18ec35c89e10aaa27ba3a2ccb316ae04c410e8217191e0b6c15f81050e621cf43a28527181e40ac5da8e7301be155408b475d837215ec6648519093a360429b85391cd640ac57c81a917691d163a28904800f147c28c84af02d2132c6078007197d1d1638289028a93088c19e43cb9986332c327863b02af1c144f740078af6332466385271986105c22685490fbe1f743f0875d0f1e1d143ce83df0796001c005800d079a055c66081a5033e0cfc2018407197a2ed4232876d0b4e0e9424582e7061e014c0f38c9e8a9315ec2a48527199140fe7b5811ea07b114c1ef8007013540ee10081fd19660b4c6474f7d80863df281cc013003201ea16ac011002e01ea163c2d5058e19e281bc41108ce122a81ac45301350b2608882c905ae19e2819c3cf1032100c317c62f0b7d21be438886f1c6102260978f66810f021c04485fca06313dc8154fd984223f627b2c02f1ec940be0178133083a3d92816c3cd0b520fea04ec07d089e0272815c1411e5940a601a80d500f5409e3c687989bf310dc31b847a8aef15dc6fc4e359c6a27da812c6091c8d408e13582750bf9408607084bb1efd407e07082bf01f940760a084f70239406e0709019826612dc80bc0ff1c87390c28845018a0203c408e501588ea39aa809c0ed1c75404623b8402a01f07f40dd81caa01b088c10d859ea01711dc7265009884611dc75b5007860a07e2802c73701fd400e03f80989e9f0cd47a7833aa0031c6439981049fff1f8c3bf83469ffb01c4037833c9ff71f3c28b481388ce204a7fcc4110e313fde3c887409feb053419e4ff38bd214ba7f8c1f904fd3fbe14886489fdb1f6c70983429fd7057c0ad802a9deb1a4477a4fe98bda17c41414fe788260f3425c83fd0a261e6c3e54fe58c2a16727f1c14109f6047a7f0c14109f63f7e21285229fbb16ec0fc4fdb842a07e26d8c13b1b613f660de81de8d171a2c6e74fd7856608e41ac4fd58b4a08742ce43e98c260fa42d24fd3887614ea77ec4990a61194629485451df9193e32885ed0c9d201e2c488069fa304f408e4fcf8cee14cc6b583609f9b1ab437b4fcb98aa31cc1d58c5e9f9304fc09045078946141a722ce4509d93f1e20086b10a0d35b62998d6c9ae71a3c6b94fc58aca36b27e1c5651d893f061558dab05c539561968e549f7f1ac42de4fbd855a0d627ddc5cd0c4a191a7dcc6271ba91db62b78ec085870b0c14f876c9f6f15a43794fb5853e1e0a7d9c1551e6920261fb88089f631b2c3578faf854a19e27d6c22906813eae1cd8d7685b30fc430985a505b213627d4c1dd0c2a097a7d3c2ab020e0b7a7d2c49d1dcd3e8e08784d29deb185477a4fa181e203bc33c47898182026c394878908d20fe27cfc025027a07c408d4f9d828213ec08e44638972037c080445f88c617bc22f4f9b856608e41af4f7f881e0f3407f8f7f07bd3e6630a859e9f2f032c3d7848b08ca3d6a7cac5a903ca0ffc3d0876298930fcc3098c489f2700b4063870e9f2316cc27c84069f1f030c016803f01be3d967b287189f1b17c42fd84609f1705240688dca9f130b4c08844838d22169223ec47d09051d3e7b9874e9f0f01e403b833a9f0b3dfc07f4f83884e10227c0c5ed0be611827bfc7950e753df620a871c9ef71acc31881f70b7d0c7e2f785fb04bd0c5e18f8671062d3de609980df09c6045a7bbc4c3099219e27bac2b105560ce27b9c75903c93d260678f489ee303cc33c4f6f81be))) (q (ReplayFast.packedGroup 6 0x2d5c5da8127007e053c0178263004a19c427c86b109ea1ad41718cc103f2332473184111ce6119c7ac473f82823e8427e852284cf10b481d425d84ba17c413342d788ca11a482d414f96ae053c2cc906d197d053e5ab814f176a390c2c7873f189e04f416b826301ba004c2cc8f65197e02e46cb8cc11986415c7bf4e43945204cc0988cc5196641543a1c4fd0a25163e0128027008601042c78cc1193e046421385b7080d1cfe0a78bb501da06d40bf458f8086010466085b3193d0c9657c907719910b5e2cc82c7197d053e2cc8cbf029e0b1e20b8cc2829f0c946608599197e109c5ab8127007e00bc1318019004a009c0a78f910e7e01bc05c871d0e520b1c2c78c4f2052034453c8cc315f2027411e8e4303bd0b1e00f80190026009451482d70a260b9c73a82c706711cfe0098d970b63052c627858f884e009c0c98cc909e613fe8088311a0a22be20a7c3251982166465f8b570226004c66284b9062213fc6cb81b7029d13fe25c8127007e098c06e80b91ec90c46093803f04c603741888f6488c701bc81484fe8623004c05c8d9702920c42197c0c719850c965ab812701ba16642d88cbe86233d3462742d7885a00fc13180dd029a40e428980b909ba3a1a131c05b20b22ed416b8cb3041e332c1318427085a10ac6608cc5197e0c445ab8463064a0cba188d059176a0b5c659820f1996098c2138cc1085a3314271842b197e0f340398207191e080464f805b00ae07ec06e801f004a28a47b685b503f20b9c1888117197a1d040d3879b15f20fe423280b684c70b5c659820f1996081c6478201193e41645da81fb004a28a413180e71eda303c2da81f90622067465e44ff94f2113c661426385ae32cc1078ccb040e323c1008c9f00ae07ec06e802514522d5c2cc8cbf0b2e098c0fc82b109fe1cfc00f8019002600940138f911cee1d0a27fc1fb05ae32cc1008c9f004a07e415882e7041e332c82c8bb500b6007c00c8013004e28a4662832f19821d0c73a86b509fe1422197c4b9079a3de47fb83e284c70b5c6598207191e083c6658599197e2d5c1008c9f20b22ed402b85a70b6e33041318cc508c6138c1978fe684c70b5c6598207191e083c665858f0402327c7fd85b50b2e41645da8a2904c6148c0a58c4f1f8241645da80f31b55098e16b8cb3041e332c1038c8f004a07ec2c9859703be41645da801f0032004c5148e75045619e413180f3181e061c627903b829640a27fdc2d71c870aac6d0473f998216c666384bb20ea3dfa2c7c0190026009400f8ddd05ae32cc1078ccb040e323c2cb8599000e135a1f2c5b10c56175a183c19319910b5e1839059176a07ec1f28cc11ff60ae4155873f05ae2d5c2c782e30b3232fc231904685af1cfc7fd82ab060e07ec0128a2901d60b5c81d8679193e16d40fc446389c6016c02b84630972390a823c31319891cfe18381fb0676009418383e50e7e07ec6658203193e07e43558ffb055641643378209191e0b4c07b8149189e41645da8159074a064465e4ffb860e0cd27eec3fd204e0f8a39fc1fb1996080c64f81f91b6616f22ddcffb0e7516ce2db81f887cb0c1c82c8bb503f6009451483e5198a163c39f8b571db60cd419d8c4f05720aac17180770b66332c1018c9f03f216ec7e0c67901ea36ae0c38c0e8b6741645da805b00ae166465f84b908c61cec3e7851120b22ed40138a2909ba13843a18cc90b66404433c8af901ea411a39fc30703f6009451481451b560ce481d8fdd193d163e183869106690f9618381fb06250c1e00f8019002600940138a2905620f9464781fd0412327c66583070e7e16dc21384050e8639d433c8ea50b1e396a39fc3e5191e07f464f83070412332c00f801900260094514873f029a144c73a8f1b0a911cfe6608cc501ba41645da82e700ae138c08b873f0f1a0f9464781fd193e0bfc65e83070412332c1588fc120ba32fc1e6906b16ae05142a4506b80b641a625c83e2a0bb41645da8a290b2a41a433c4fc187ca323c0fe8c9f060e28a43488fc087cb0b9c82c8bb500ae037401383e50d660c1c35a8c9f0406332c2898cc50e86330427181170e7e1e3402d8599197e0f348384743884e101a289c00720c90f9615882e720b22ed402b81fb01ba28a482e8ccb20d60b1c33c859b197e0f9426e81171fea1d0c3e784dd00b6015c6628cc7096a1adc28943e594520ac482e906b0cf2166c65f868f1996080c64f82ff197a0b9c82c8bb500b6015c06e801f20de33148398cc107ca045c2708191034e33246278af901a241de23b80b687cb166c65f805b0e7e1e3466384b507ca41d62268cc2a0e70f3427181170e7e1e34838c3e3096a331a837ccbd029a148c2128cc319820f34837873f0f1a415c1f0506f822e13940c88cc90af6313a836c4bb198d41ae6658203193e0bfc65e9059176a41a607a819d181d419e7f281dea0c312dc663505da0c24172832c14d20c541865148f6d16ae0b9c15c82c70662129c25080f50b32303c65f9061198a418e2168522a0c341645da805701ba009c23187310e7a045c7bc84e11982066c664842720222be282eca29056241645da85970cf203d4607905d0292061c627505d83f60cf282cca2920b2417465983050612327c10181fd19964154647505da0b228a41008207041e327c6478ccb062a415282cc1fb20ba) (q (ReplayFast.packedGroup 6 0x13fc62744f588a205ee03e817a89e7045c2708cc909c63304013800500f21374808819b15f1078e3098d7282f702ec04d41179986045c093812b16ae32cc0bd8107066905ee08b812d198a001403c8075024e2d5c00384f3189e039c60780eb022601c400f86b502f615ec285411783c62d5c0738c0f022e0014038801f0336416a08bc1e316ae119408b8cbf01ce303c0028079004e28a40cd819f033a2be46648cbd08f209dc0848c48822f13d40f18b5701ce303c01f826301ba00cc19287410b1e045a27ac1e316ae13cc62780c702ea29e20f1c1e309ea031c0608a791eb62be22d3c4671ff113d60f1802f007e001413180dd09ea169c10a8211042e32cc6478ccb057e107c73f44f589ea1d022d3c02f007e044c002826301ba045c2d38e730e52088c38e841f199513d6017826309ea1c7a2d3c1e309e6313c0028071003e02dc57c819b209a303c0b58a792086331a27ac00500f2009c20f8411199633042e7840483c700bc01f800504c613d43a981e30e3e107c6658217043a088c64f8c8f196606ec188c2bf0395078e2798c4f018e29e482584f50f361d7c23280c115f20154002807104c6007c0ce817b197a330413c83111ff2327c00681e289eb13cc627800500f203740138a290e6e1d0427a80c7018229e457c816b0c6e03fc6078cc7095e12ec0ce8cbf197a09dc62444f581ba045c232802f0b1e303c07a80f309e9163e01f800500e2098c00f819b02f62be46608411065e0c4227ac0f9005e00fc0898263004e03dc183871d0f5e13d227fccc702d629e4228807d013513d623284f3189e122c0b587dd14f10c4608983ff0b4e0c4464f8e730b52088c665431185ce01d403880790f2e09e418844f3807e044c002807104c6037400f80270252061c60780f501e6039c5ab802f1986032c183871f0e1e1d043bc8117032606448288cc9197a2be413c80b72016327c73984651982088c1ff85a919950c9601984170e3d053e212807a800b00140a78c4f01ca2ed40738daa860f103420f8411199633045148417083a32fc1928cc4829f00140a1814f060e40e2192c5951f2219e2183c0e520922ed20a7ccc3000a10340a78cc5084a10a46608cbf079a05d481f8cc714f21ca4228878f07c1053e039800501ca2ed40738c0f003e053c660817b833e066c192414f800a03945da812d081a01cc66180e7181e037400f802509c605ec65f842b1996053c3bc873d022e066c1738af9060e02dc23283fe82f703945da84e3081a01cc00f83cd029e1de416b83f8829f1c9481f400582f633145ab9061000a332c0bd8cc50842053c5ab80dd01fe1cec3e7848d8d6e145a1efccc3018e030453c8af908ee3d6a197c7a100b90c4665e82ed19650c1e2d385a920a505ee1978c4f07be33042128027060e100c2468bb5028240e40bd8310891b3304013819309fe3322183c4fb09e60c1c5da417b819e313c23b8cc903262ed4076817a87bf330c0a7800519962d5c0178263065e313c06584150086037438f873701fa0ae47fa8e70865f0cbc2bd8cc8865f0f7c660832f176a00fc0028ccb1986107c0a5814f04c61394233848d085232fc1e683f90ef23e4c820448d8032004c03d80d10f390f7e1978bb502960064009842500f6034457c857b03523322197c14b0032004c1978cc1084a06e403d432f81da303c0028ccb1986107c0a5814f16ae00bc13180dd0032004c0138043065e32fc214902900f629e405c807f1efa3d9439484af0136112c1f9432f81da303c82b9021198d053e5ab812500b2049c0998131176a331465980ed181e053c53c807f07be32fc2318cc1079a0cbc6614463884a13ec00343df81de28a421483df1f423ddc291869102320ce21efc4fd000d0cbe22790450e521e3c83683de829f2d5c0938bb5026232cc0998cc5025e313c0288059024a0014665801f0032009406a9029084a10a46608cbf19860b5c82b814f0ef21eac31d848c829f0f3481683fb193e169c803400596ae0064002814f025e04cc62782671989053e00280190026053c662842d04ce313c197807b019e0c42197c01904ce0534738414f96ae053c830832f01ba098c661902f0196313c6638463084e10ac660875d197d118e0db9038865f098c06e8462858f08ac12f400596ae053c53c80050b1e0b1c66280dd04c60cbc27a4463817213d2163c14f04c6037400c8013085a165465f8463176a049c2d8807b01720b1c7b245b1824e098c0a585b1189e33042078f8e800f001c2914463885a053c13180dd0032004c0a0807b0172118c7b2840f1982144e0038fe088c703b4607807f002610b400c814100f601640978131189e32cc23180d10a26330c57c84dd09f633041e687888b1f2d5c514858f024e04cc0988bb5198a32cc3a18fa08b1f29e41978b5714f200142c787dd1985163e0a780dd04c63d9420680ff0e6e1cac0138a29013601fc60780f501e619e42c78cc51f2233042088cc28b1f037413184f5a05e330a002cb57000a4184662414f807e163c5da4005895e2d5c013842d198e12ec65f859507e6112c216814f191e2d5c13180dd14521cfc5da812709ea052c0a68c4f1966030c00244f596ae28a4216873f176a049c225814f191e007c00c8013004a40e429180b91cea330c27a867901e63dd46078cb300fe3d7480f44f589ba) (ReplayFast.packedGroup 6 0x39c0884ff78d8e1f543ed880d1c26179c1a44d0388520fca397c5410e5d203e0aa880e8f530fdc3d4880696d715a47a84b659a062d945b54c9f8c2a327c7fb903e8cb310dc32c848083e708cc0f981c49f173e2c0b3504382ce039c0c246fb8c6a0e8c37d47dd892e05542a084330fba35ba820c5691fa540ee241903b0b3d13a634d84e8a07f327c77a903b88560fca819c43708c140b601381669e1b13cc0b34d0d8d223c32546cd0d089e2a32281c60d0a053c9634e8f24a053035c055501f8a1e27a27d5c6070fc5074e0e9826487a30f442244d0396d612dc25d8d0296d33eac6104af995f2407a5b2cb65096a2da280fcc65172a06a45724af995f22f2c0cb8ac2a02f2ff4632819f17293036606818915e5404624b8559086a14c2805c07100de0cea7c4cf89121e0c8c4a04f8986523e22803c23506b9116e337853e88b3116422d85fc9fff0e847984ffb8ede0bd2397c497086614ba057c72f015d3fde1e885fc9fd717cc22e4fe7843e0cea7f0c18501ae34ba7eacb1718da063c5eb4fc383ae00aa1fcc39d07f13f061e883f29f7b1ecc2454fbb9f76244419189429a27051c0884a35828204723c1ca3514661e0a5b5cd1316d612e46824fbb865a0ca44704fad892e14ba1ecc3d90959208e41185fb0a753eae61184b716793e5613f8e0b050d3e467ea85d70b393e3e22f8461007637227c5c02309593e2619688de9eff167c3fd85a49efb1854127859f0b4a10ac40f4f7986760b827bac7c109d93dc62d28fd503bd3dbe307864c9edb1c1437e89d29ebb04fc08e4f5981ca04727a7c2a302aa1264790cd831ddd38be2b68e2e9c4308cc0f881c4863f3dec6b484271c4211cc29e41ed9ea208b415481d3038a0e8c13681ed063e3c8429b86691e9d3d4679c8feb0a7214ec2558f4d888e00aa7a3c1f503893ce625484450a6d3a9e1538ea69e433c8433b85369e4314ec29b866909520b740e98fea9e3b18a42b384809e0b182c72486650dbd3c063638ffe94f33ca42fa8a789def0c8c1c58ce69dab08ac30785fc9d9335a47bd8eb7884e100a743c4371d7d39fe2518fc29cf30a841b58fac976b1b3c73c42c98bee2ed20a2c14505911ea62ac87a89cf71aa47804e77809639ea118c38104611e1606187849cc315847d542d98d220b6272ac6a91e71390e3688f468d87156c3614e2b8262407a1f2c21707c936be2119032813b030404e4dab825e03fa6b9c2231f1533262ad8ef68ebf035c3af475d82821d72663c3831e4133161118e628b67085c2d94cc1828a3e22403c621100d32fe3048fba815f02ec05740bf818202fa65ec0cd1ea113be2b18f0487a70f4c27747fd8d5e1ff264fc6911da9313e2118eb6981f108c6d74bb589e6024c0b34af9831e064c5874a79873e3ef2317c2ab0c5d28a66e48e1d02b20d7a3eec7810e2614ba3d5c6811ca91e7609990168f370a4478e43e9870a1b8a118c69103ba1fcc1f48231045a00ac155810705c51e5e82785bc8f13087c715475f8432094414d475d89fa047a3a7c80b0ede0bca3a2c68f0b451d0e26384cf0cf11d0631b8f5a8237012401581f502351cfe307864a8e7b024c04885fc8e1f08cc015465984ee17f232bc1bb0e9e403a317c2a9005517ae31484370c1a17f22d8c6ad1c9116a63678ec8850b183421b90231cc109f614285f504f9163e32c86570bd5144e41a8d8488c707540e243ff8c2611821fcc2ad1d290f7e0688e4c860f1404796853c85af128c2b9853684c718341108dcb08b9084631285bc83d3105c1e684670e89045e0938f6e800f0fcc82783d108f50016002807900ea001c26e858f022e2ed40728b5703d2418408b8bb507be03945ab80dd01fe1cec3e780050a2e1adc35d8ccb044632ca006c727206d001e0038cc5022e2ed40728b5720c2001c66281e907be045c5da80e516ae037480b4007800e003466041e9804e045c5da80f101de0c1c661400d822e144c5da4007822e2ed4002807500f228a40068413081e10546628cbf1996165400384fd1f41003608b8bb501ca2d5c1ef800503d2327c1088c8f042a32cc0768c0f203e01c400f82d7022e2ed40728b5704c61cdc3a987310ef200140f48c9f042a32cc1088c8f057e0fe400681ca83d316c465983df022e2ed40728b5701da303c00281e9043a323c80f800503d208746478117176a03945ab85b119660afc39b8753201d07a62d88cb308c62be40028071003e02dc23283df022e2ed40728b5704c6037466585a907fe1e643cf87330ec21f940f480fd0b9f0c9c2e545b188c62be400f800500e202dc23282630436088c6478ccb03763e52231c00500e2007c23182d785ae330a231c04307be045c5da80e516ae00bc0768c0f000a098c2d883ff0b52332c10e8223191e32cc231871f0e6e407a2d8c117176a010c1ef80e516ae00bc13187790e1e118e0608cc287bf045c5da80e516ae03b4607800500ea01c403c8263003e01640998131198a32cc10a84630436088c64f8cc1191e332c0dd800709ba13dc66483df03462be21efc0b708ca3e5208bc00500ea01e408b84dd07be04b42c743df822e1374002807500f20f7c2c7c007198913fe201862f080d13ce07a8f7087bf045c26e803f000a01e4131802709c613846608cc907be404457c8cc3083a13cc60780e716ae00bc38e872920a2)))) (q (q (ReplayFast.packedGroup 6 0xd8c1ca815514623c82880c63d144d426e35f85c320df18ac6fd48fb8e12281a47cc4290a45185e38286168f7315a43dc4617a0de185c33f869d05460cfc17390f9221a23ec48288f90f0e0ca41c58495022a0d8c84d8ffa91f70b9c19f906f221a19fc257869d11f643168758d838a9e360a47dc2e7067e41bc88686170cfe1a7488590c711f541be30b86ff1cf7367c48942638c1a191c131864c8f7337dc3378ec48c2f1c1430b867f095e1a7419f82e720de443488084950a1e440c31390eb1bf6153c2e18e7b0f720ca486251038e12440a87cc43b0ad243e429b51038a4a125433f89f1071604542b48ec1220d149633f869d0e1214942aa9102a21b15b435690f6a0df185c33f86ff067e0b9c1d2838b0e12281c85089f71cfe3dec768910111a6125408a8a19943241ba850c60d0dfe228c33f84af0d3a360c850854f136e43ac2c1857d086e391c742851d0372098a885c709121913a62f384e8a1d7160c2be81b721d5442638489f0a20f1a7415186c713f60ca42c491058cc60bd2480c54f1cf523ee37f89010cfe1a746e786650e1223ec3138df71f6e153c6c188f8a207360c4f851018c2e43fe382867f0dfe1a744f4888110fe1c244f186270c1a37ec326822121fa15bc2b489a72142276287ec5830afa3a4471850fb8ad23b1287cc66f21ef1bcc6cd86f6a1eb189c6fd46118c2239d22c2c50d0b0943ce1ca852e9e8715ac2bf41ed86d20d941b18f43110221fc0f688fea193183c148864c9f7315b47dc50a1892e43227d4c2911f511b7e2b284a321421b7a791c77b1b9a3c8a878c68f1fc93fbe307862b1fdd43be314847e9e0f18a47834dd18d1e136426a83ef1ba13c8e7918530a1db06dc22085670c5215c423d857d1b023f7a875ce910a453fae21484d89d23183421684291fd637ea6bece910dd5155e86985571af943a628f8586a1cf04544ec50e58446193a871c56b0af943862b089d8a1bf126c28c8ee6a1bb384c41a87810e2612642a986eb0bc214c286dc2911cb53f1e24d85191f8d43663148dfaa1af153c2c150d58b120792869c6230aae1baa2aec6230aba1baa868c14702f9433e2b38582a19b08ac14050cb81ce344a761c56b1d85430e051843d08c13a3e09d811e9cab39542aa8e8f0f7516a630486910b511dde3bb82f4a14319942844ff3a1861b7272ac69d0a1e15546ff452f85461b140aa8ff70a5e3fca22dc5750882116c8504e0f8a9e39521a0c3411c1e1b6a864cff71ee9431e2aa8d829ef7048c6ef8f7aa18b205435f50c38cd214da860c21704f942fe7d08122a17b09f410b8e9aa1773d6c2304fa984563ea27f9cff3069142e63b382c49f571b1c11484311f55360e1ca82a30d8e125c0aa8ff70a6217962f485e51b061ffa7fbc395054605547fb468d8d1a1b8285bc0ad050d42d634683830dc11c3e31586cd0c1a1c3a3fbc36f0fee3a22414c1550a8635bc3c08e130e2620a436d85db1f5942ce304859c9e9b3ce47a68536a163057c223853ea15f07c47ca47178b121c5a2d7c61f0b5d3c4e6bf8f12a15b05fc0c2808502cd42ae06880b69a130fdc684505b855e416a83ec5c320fa12f22b9c5731b364272854c60b0db91fde70787f69b4714e429d866f1b45179e17a87770f8516a673a85a885970b2c33c43378ef6179c19b42d785ae17cc84e4f5982763d623cbc6250f2d077630a81dc8f2f17343cb859ca0e30e34838509b8d8e1dec84d4d7d9afa2e6a853c22b070d42963158dee9dab18ac76a4285850a3a12851c6cb0c6a37ba2b9c6ad0ae61bda6ccc6cb0c6a3662850c5751039427e1bb8a788c2f185c663509d8ae6375284dc5e710153ece1c68fb2a1330e341a0470f88763b2c25484ab0e1e17f2819c60d2065425e15383772119425658f8be3031e31d2835c29120d5424e0aa872ea123007c03780aaa11f0dfc1fc508d87423a527dac69d1f690cc6152810b06620b7a828c62d0b793c6630c8f18a07718442d247dd84520d9c1c687dc9f87125c8284e75807600e42d245a99f8640ea252c5a9054e12945da903b02ba075c73a508b83522e0257cd01315f13dee2558eca82c73e540f881629a1b1834325c43b08c113060b08f0a894f046425380f6890717347bd42458c12192c122859e83bb077424184c11a19422639a87ae9bd308bc1488de8931b151c2a1898ca10b0a8c34190848cbf1a0c360849520950c7e764831f1e71179e2f3865f0681421624a9084a10f15446b84f118a863c427d6c5431f593a8e1538ea2a10b1aa42ec50839afe1f441b485431b114206024804b0b8109862fd8260a0ff170c83e4d798a8635e283ec3dd0b41376e356856d1bb535e62ac8d78a0f738cc245507986f63ae283bc6150b4141d60b08fc49eeb055480847238d4a162421a855107ee3dd4391504b8b12412a710c2af1c4141ce22085670a7541c60aa872f1c363cd2387c2370e1d41be36382a31ca61aa46c1481b903628043f68806a0db1a642d5506b81523e346f4506187163bba2d6c1e10b591f8e2c486210fc5417625186788e2f188438b44578a82115a82dc2b100551eae1b287aaa0b31acc0fb831c89830f7407c84c095172a2c2268a88a0af085413e50559e9205f2297c77d0a5e414e2f2880ca0a33fdc397504d86ca3bda825c6a51019412631686ab0b7d411e3198c70a07f) (q (ReplayFast.packedGroup 6 0x27844fc8d670a7224f41fb8ddf20bb157c828c11517dd413e2b485370cde413631a8fb68def15b437b502797260f0c5ca4553a04e0ff21a4c553093243747918349105a178c3754dbd8d4a36f27f9c69f0dd53f1e1e282f49f8719bc29986f29f6b151436d4fa98b8216fc1ea8eb68673088c19c4239856608e41b04b33800a3be47394ab39666063c5594f7988721e8a634cb1318d2063c5e742df8d220b8c16f821b1db53d1e581818f17813cde1f584d89b7b18846de4f258d9a4172691c3990ac61baa01cc69100d600e401b80691ef12dce5b984bb1a453c86384896a9e333c644984f1d927e07b44b54f1983da2572786c49902aa14c2757c5310fb61d340d9479b8c1e1e6a749c43b08b93a362fd845c9ccf1a6c7574e0f8876183422e4de992e207b44a24d098ab227da519c62908f528b62208f1c92cf156444f49658c560a44518489f9ae2150c745481b9c363dd240bc6a9218d1ea635287a88a53155429448158c56140a409c6450bf91f0e3138fb68f6b19a433285691d1a3eda3d1c60d13bd1e0e87690ce87e7367c1f947778c6611ea3b3c47b0d7f10942034575888215d429b461986520bd22c2c73d1e1912ce06c829a88af3cdc08b44558116059a1f9c9670e0a25921bec37d0c310b0e15a83608393035c14d40fb822a2f0a04bcd9f0e0a025c17383350652240434e89711142228c489829f11f603ec4fb8e9302c241cc7e289b713d20b0c287867f095e07241f942c39f8a27a4194869d05861f0c1c881150eed0fce30486690cde12a42ce879707e6413c50084291a110b0e7e289e91c1e14e20e4c5c30b9a206c35f40fb92e20d8c07d88a311420ca4161850d0d6e182422a899d0a8228cc68b81c90baa174c0dc81b700f511562c381b902f206dc7c0845f1bf617546e542c38d8a19fc161899d08aa162465f8a0088ab0ca434e8fb5102a426a161c6c5053e19fc194869d0a821e0c51987b5102a0b0c30484bd0d7e071c83f41c98d8a19fc194869d1f6a3c9416187b5102a1f540e387e70a9e161483e86be81f7125c24a89f720ea27a204bcd870e0a244c47d870905ce0cd42598609130e2284480897111463ae44fb899d0a8210cc24b8e67053e227c33f84af06521a7446983710c0e28ac1618f251f6a071c0e487a30faa1d9c39787e7058a054407d8ec70cd616941ee904f08ae11546748097102512ce450890112e2228c75c89f7092e399c14f867f06521a746f488d306e228ac6778fb509661d9c16284b7213512ce40b8769102a0a7c33f8a2d058a12cc5158fb486f30de43464ef7836e3b3e28e85869d2705843874dd58c1e436a6c1c1511d451a4e1bb810f0d263b626b9c2351d9d2e6e24c85511735347e2a886509463183432649018dfe0cfc1738705120228c419a8d9f12260e1c1b283a51ded28c6480832907161c1437f82a303da1a745188d1d11a6437c72989e90efa1dc408a82f49a3b0e0c6f24a31a16a2752480c1ed0dfe261c3848705140e0e1448049ed81be3d9232bc1fd0cad277e36790a48a071b3428149d98ad63f1a2aec6a10ab916be34f85ae8d931b2478c49cf855e3d1a4d3c0451ae5265e2168ea487cf19ac1f349878c564322480c709139d21fe3068648870b0e1430cc6190dc91dd62b485a90dba3fcc33285f31f6d16a62b485ed0bde15ce7498fb68a4b17b46ea44b18ada3752193c54721090bce2a18547130d07b63828329095e12c42b98fb90a4a367c3ba82e70ad2189c7db866f0a72377c0ad90b11bc60e247608f39064e19fc34e81ed022a265c2c48a13111a16a419a41ed8a4a367c25885731f721dd42b486271f6e19bc29b84410bf614e40a88de3071219c476083270d3a0a8c43f89831102269c4ef8b6b03da18842c490610efe1df47d5877111860bcc0f084628eeb276419490e7072a125433f869d0546265c17a85890eea27b43e089011d8115ce6cf852522120b9c19f84b10ae6440c406c70913c5185e2b2858289631bfc6cf852513ee19fc34e833f05ce0ca41c584b10c2e0cd41d28a31132e27a47e2856502da160a30bc6ff1b3e23ec29289f707160ca44518327095e1a74151861711a6394c3be877105ea04544f488251f8a111c222815b0b5112c637f8d9f067e0b9c1d28d830dfe367c173833f074a23ec304838b065219fc34e82a30d8e1a4430b88d31ca60d9c3be8a3919ce347c4068997201a12c44f4833b0a3a34726c1c913066a41324cbc2a30d8e125408a91048a4b14944cb8d83092e19fc34e8fb91e4215048794f21864e19fc34e90c71305360e33f869d215219946c18df6932f0c9c33f86ff0d3a0a8c1ca81551f861e1e6cf899c8c2f0e047d44525864e19fc37f869d05460cfc173839502aa431c7e18525221a1c244bf45258e12265a1f4c61907d10c9e382832689d3125c2a190f2864f3c8429287870c2e0c9c257869d05463ee4875854f0ad2367c4ec90e7072a12542744f218a4a1e1c19f82e71b3e43e488445258f0e149433f84af0d3a0cfc173910d218914963c3833f05ce4434790852521fd3c863c3867f0d3a0cfc1738dcf0cca360c87b4df18d5641423c3c7050dfe1e1c6cf89f70c2e10ec15c833f05ce0cd41d2870906ca3bdc5038387015237c23c3c6ff0f0e428447d478785ce0cfc1d2861705720cd424b83270cfe1a7415186c70f0e) (ReplayFast.packedGroup 6 0xe63088404802b005401c80130022059c3da85a91ce900e600a803910a63c5c42082a310ee1a74034801300da38bc08f852310e60e5408a806710ea12640aa855517163c8c35d8ffa80d712641ca869d0d8e19f429786d91e9d019e71788731e2e210408a80690026047c43b806b0ad2116c433833b0abe0ca45e540399e2e00e442c88471c5e21ec35483950c22225c34184e9110a41044318369064d00e678b8069006e00ec0368e2f0a4600e40f688430a1e1c144258775108a055461c8b3f0976310201cc0690026047c01b803b107a2154287811516722fac25d8bf4802b00e41d0884f0c6a08d40348067002201ac0368e190df200542b78f94909f18d479440398072423c202403990f2213c44d8039012d0d0630283408073226c427803912020a9c42f48358d6a1a441528f248fef151c3fb4689a10620a44108f1e8c231a243084831809201142fd85f3050d20be0bd846920f51ce639c8e2a84b705f40bf825b01551ffe6d887c9898a133433c46a38d5e370a2e7c2bf16f106ee37e86ff121d014e0dd805500a61d843aa87e503ce173c80743498d460a8c1a440038e4e1ccc001809a8e9f104438f474d882a1c7a006c00d0e311d2e22587148e47088c6e54715883a122c3e485108dd7020c04581828dd31c0405646e5824e27b236bc13d1e591b264c5815512951b0e1f9895b07ee253a353c0e520391a7e120868780fe031404c467b8292381232fc13f1fcd197602082030e31196e0228049050d0d0611483408ca337a44ea45ff8e0a266a2f1c16d1e651786469836712e1177e24c87228007000c6d545af8aaa19422c7c58f11f628222c7c7071e1d10162c788a083eb00a40fa84048b1f1c1444d45318dfe1bf444b452da0b635ea1ccc6650cd20e62277cd9f09dd144e6af8b2708d2356a277c85d0e0a216a200c62d0d5642021e4c4af0a450e6e212847a820315bc7164009820200240e54399808e012c285438590d621a4015437d843212ca1bcc63308b63f0c6ba43458e0a02b217ac0e51df1053e025814e8367078485b41b19a4a2dd425c8d38815b0de40d98a03216a242c32f83931ace27bc0d889cb092e156c0aa82a11e6a1e0470987130a6217a42ed80ac8363197c6b389ef05ea242c0d8896902aa0e6486f89e10d42437432e834506d223341c28a0283630bd448581b303610bd61be865f05ea25a41cc82a10736280c1c288cd045239e470980ad0bfe36da1cdc2a10cbe0e646b389ef0ab60db4776865d0f02384c36b8713015a178c2f486c30cb614c2056c8350cbe0e64056893d1ace27bc2ad839b0dd60d24869861f13c226bc6f389f8873702b449e865f1ace27bc374869f0d42163c4fc89e1086a379c4d7437d9ace27bc32f815512d2144c6b389ef02aa25a40a880ad127a0ab432f835f0be21b9482740ad815a0de64b482f58366280c1bf8d8683671bf432f40ad8cbe02b44d784ef105a1dec6e686230d460e6c6b389ef02aa0a8c7ba86c306921ffc4e589e104520df2056c65f0d460e6c6b389ef0ab606cc4f082f5015a25a466482a306f227e430f8d850d8620b43bd8f230ffe125c11489cb06fb233486f838512160db450143799ace27bc76189d91326424c4e540ad8366278432f86a30736359c4f7855b0d8a18dc056871310661bac2ef861f13f2276420086b10b82272c0f084970d0e1bf448581b186f2280a056c1b313c2359c4f7865f0ab602b44fc8ec313b2264c3f389ca815b18dc0d989e10ad6359c4f7865f0ab6187c6c288310fda02b42d783f5036238dc4c940ad836627842b580ad036a160a0d8c65f073606cc4f0856b05ea359c4f7855b0d460b9c2198d7d0a5a272c2a290df1406242c19a837f06fa0c8c6788371119902b60f08d6713de197c2ad8d85106a1c54419874b046a18dc17a81b313c215ac351839b035e06c417780ad050231c41448993079235f41b186fd1396379450142f59ace27bc0aa8969036627842b582e70cbe08d46c1890b06460bd4289c37f209d0bd66b389ef02aa25a411a8d831216054419a86370cbe156c448888f1d8e3e6c67882b506e20dcc6eb88cd0d92280a0d9c65f0d460e6c6b389ef0ab61b1424c8115036605440aa8969046a3a8c485829f06460bd43b78771105e1bac37e85df1406202c1bf867b0dc106ce08a8d6713de126432f839b0ab61a9c0d98eaf0e9a178428946a79ace27bc24c865f0d46156c05686a70a621f543ed87bd0e9a37fc730850d036a161a353c637022a359c4f784990cbe1a8c2ad842f0bc2361441787bd1c89197e502865f12d21a9c4f08f17127a3bfc6b389ef0aaa3c5c49e81150742359c4f784991bfa3cec70c856f02a227e44d7843507ee385c2984687853e1a1c191874e8d4f197c4b48ddb1409197e502865f1e2e24f232fc38d1ace27bc0aa8a050546197c2a7856d0ade278477f89af0932045421a8f2320f9197e1c68a050d4e280c1b48d6713de055477787810e261df415182e7067e3b0488689f913c2197c24c85550a52272c2988993085e37b2353c2a305ce0e346b389ef02aa0cfc76090f7221a1a9c33289e11b9e12642aa811513263c8c219907d8e921dbc29881af05ea1f6c1dc8e131ddd41ce4e785970b7d413e37e8a029acf367c5018d670dfa28126b3d04f088226bc2f985691f6e0b5c760866f0d5e))) (q (ReplayFast.packedGroup 6 0x21c651c05f0c5d2cee6518b3b0ff5328e3188ca29b2319c433a85d707d618c46be80870c5d3626120810f1af60b6a6c1c3bd1ce135f631890809af7043c3488d6d8b321362595cb2b04812cee0318b3a994719c48408b3b87d618ba595c10f1dce134c33b859905c12aae0dc82d487cf2aac59d818f1655023e11b808f0501028e155867701460f9a343c5d7080201ea120c289021e12bc6518d83176a35ec31e82b9154a327406280e102061cdc39590030d0e09046b682cf0c8234da6bdc63d0c8235ec0bc8d7c9ab310446ac4d858096108c03d4d839af605b431e86411afb0ef469b4d7b878e36526b9cadd1713063c5c44d6f84360b8a6b6c641193135ae78b8eea959700f45654d67803e02aa6adcc4f08060f5e1eb84d89a9718d43794d49831e065459a4d41831e06545f3474d80861d32697c0ed023d328e31e8ca2956b064455a4d25a1be348e3348eeb1dcd32a62828122954b19045524ca3878619046884c9d8c822dea5ffc13d21be04825f8cb4d006a2e8a5f6c60d1c052e5e34882cd0cf12b9e128902895b32b64573820d03fe32a2573cad9193a080c65d4ad98402083c1058ca28fd700f45318bdb17ce2f7c03e820f208a1c9c3f54ac78bfa14d42c2480f8866203a55dcae717fe066c5cb4a9b970a30040c78ad89407280c0d0818b033a2aea501c0690312061c563445788ae280c6a4445788a2113454d409988ae02625f4cbed178a2cdc5f48a6717122fc409884532041334e2bd86f2999317b42f88280995b05dc37048098c4220225cdc4991d322e6a3e8c1550fa235fc7718d6e98fb1a443598fae869305541a44c718456312e30a85fc8ae7150c7888db51d110b2e34882ca850717ec2fa85690ae506fe0df81de8123022c0488282801304c415f800889af100c627849f09ad31167d08fd0835f12640aa8f230e921dbc7e381ae97f72b4c5fd818f16fd310624a86a91df50ade01082b68387070c0fc41138226397c0c3818f15bd30e663d845314e12fd620e851697df034c03d4a5997de29640628b5a97df031c0668a5497d734542288d0e856f007c15b4a918092085c03d423f847e2a425dacbb50c8218f461f4bb5982618ec60b4a91992e0904548465b8be217b432d4b8b888a111c015480b86c600e2362c391053e1b1424c811510161dbc79545678ace26ba009c631046a0e740fb8f3300263e54045828696f3087411182e096eb3fac26a4463845a118a5b6c6b50d662062075cf970a7a03ac0884b6b843e086c12e4b3f8c8203342484b39818e40da0b1c2351e660e744188162964f0a9416e4ae98f12415a2c7c58f0dd31bfc3744aa184320b72540c6610685187e30f8ff294f717b43794a77810e02aa2dac5b51b1d29ce21c83da94cb32b46a04a298b861ea2502c7070159238e1fb905c8fa71b0424b87d31ae11e961b9836911c511be35283f70c42154421a84990f4a11ba501cd55089e2a82008c01116d5053e008814e8a5b004429649f9802243f24f7c0111ba127b60088f0693c300447a6470f80221c3a252c011094927660089078939700447f049af80223d424c9c011145108c600882308237004408d462f802218ba3c4c0110f1125a60088eb892cf00447e7493d802235b2485c01117690f9e00883e691f7004469748cd8022371a45ac0111c6122860088d6a913f00446eb489b8022372244bc0111bb922460088d9c911f004462548858022365a015c011005501ee008807a8637221418d8cdd089e334a18dc453063522165408a7d089a29ea43dc7a9116921e6444888110e21ea4446423f848608fc53b487781261122334c66f0ce619a485f4715825a138c23487148bbf18842ef431980860c62001c0c300051a7634189668c331a7430c48758d06227a2e7c0430b9d21ce3678d7290d717cc7d448698c46348a3d4c6210f51219e2aa8ef088871a446c8409588860252009c39d00251bde35686f6894f0ac425343318d220cc2431c6911db1217e3488fa690531a447d842dd8d220b72171c69105c51e5e33386690cca13340a246598c6e19623a7c683105116de30487968883004421682211c610c862cb85b71ced0c66065874e82cb0c8418c80f11eb9058e00881650be611040b1485983122b3a42ac195034e2e72429ca73190a113c63e484f87ee2fba425ca6508a22fa2423c58702ea134a422c60d086e277a23cc47908ea17f2170c69105c1210e27b8eea8d0f090c34345cf882a173a006c02d001921061e6840f07c520f62cb86788fd7105c01980cb026a1c6237cc4cb028e23e230ec07300e2175a2d5c69b0c3a0fdc2e285ab0fd611ba372c417083e352a308c0110cea38746f745d184520d9c84c45cf80623cf205ac69105560b8a04ac237016a02522abc39d0c5608d413f45318fa235fc6c444e98d06150c7458fac89b7183431285d10c8d10160ca81a7172500ee01d8cf305822db218dc45119a100ee15d85ce8073150c34186031d161f9a01bc4970aad00d601f86e4802318440084015863609b418e40118a620042009cf33055a379c0fb86b309b5004600a80390c6a00dc01d84e9080a134c37c8fb7006e00d400980111cad1be62bd86fb21ed14be227817a8a5731141608c5a8a1f19dc26c44e99ba6101601b803b00db199433784d880d330045748b9880cf3fb42954015802a) (q (ReplayFast.packedGroup 6 0x43dc33784d910322ffc395817b03ef40dc0fb8e7d177d07de0178127006a121c3a6417b818e2ee40cf8cde8293028c05080d1021e18e414d827104ea29ac24683830ce21bd412040a18c72028c05084b30bf20244045810f0d220ae4257817b03062ad477384d30cee126c76e86d7029216ec56981f7156e1cdc39d872b0f9e171c0dc8d85149629346708cdb00ae0e8a0fbcad309a612bc5ae8b5b16be2abc0fb841d08a213d421184d70e5a11947de45c795fa2bec5808ac1083a04cc01a85c717e916ee52a8a8314fa29fc38a8ab7083e04cc2e385ba956b043c2fc817b030618e405180a10966024404584af21be15ec36b86310ff6297455a8bb90352337a569c0bb018e2bea55aca4b0e521cd408b863b177d05ee31c80a3014212cc2fc80910d22043c04582b9095e05b486f81b703722cac77384d31d3a19cc6c28c4503ee2adc39b872b0ff62ad45698afb15fe11440bd4ab5956a073c6094b2b895e147c0a7807b176a18c43fd8047009203840818a5d0e6e2ad45268ce10406328255bc117020a04cc5dd4ab58e6e1cac27a8bbd033630520e7c19b1771028605180a1039d29ae10c821f05b502860fd80790bf2028c0488691021e022c15c84af070605b40508ee71d3a19cc33b849b091a311438a8bb50c6203840818737048229746e184d714991c5638a8a548143028c0b68377070607ec2fc8091021e022c15c84af21be15ec0508bb50c62038408187370e561fec0bd831b098609047608829103229746928a4c94bb2bec31d8b00949b1cac01780bb14962ee4093874c949718ec27a8ce28ff72a0c31d8a7c8143123433880a082f705ec59c8afa8e2b29345418a7d14ba03043fd45f985ca028c06a8091021e06dc38a85f909a51c5605181b701aa024428f85de81430a9405045f987de177e16a8e2701550b960518179039f024434884050ce219dc7738d8703b6167c2f68cd30481030e0e780c3019629f20e7ca6b018e3152051c10f014617e2067c0cf05ca073a280c71515d90b9606380c11495073e53880bb15d9033e06180cb017a294205fc1cf05c1028e06780bf0106028c1c180710b0609042b780b683e732dc1d68ccc817f033c0518587017e0e0c03a90df0b0609047758501105102fe17280cf014605cc048808b021e12bc0fd8bb5017e18c452c818703e50b96067869100e2043c24686710426024410c867709b2167c2f685bf014605cc1728f97054a0ddc1c190df1b5e11fc2ef4aab95da18ec57840a380e2018c0878405014623ea3a6cce10e9a335a52ccc5518b22e4c3fdc41f00691c5642a8c728c0332ec1d68cce819f043c06785f9830a0ddc1c185870122437c28f86910b06090478b85690ade356c6f885df9cd21c24383896d119e27f44f289b313e625043008229022a177a250c13502522cc2067c6390392161c048808b0a3e148406787150b0e17e468e85210676043c2c18241213e20a42b484a1215917e62c3851f0a42033c31c81c90122022c2fc871582e602cc31d8bb518aa062457d40cf808a033c03d45f9821e05fc04285f8817f02fc65e8afa8d27315431d8c588c632d8431d8b5a8bf3043c3488edd0cee136471383eb194623ea2e7cd49156a2aa20fbcb5f16b6295422881f6891b086410f82e0880b043c6b78edc8747108424642cf820a173c39b4289880a063c5db41f796ba2d6c52c8b2f155e1c545ac41f39726062456040b398b22c040c48c16816306dc0dc807a814343dc1204091821e1a4431c8091085a028433b866f09862de42eb90b50c6235f405985a505c207cc2f8814d112e0cec03d80b103ee0a1c1d1858e816719bc6be810f0cee2de4216859303ae362444b814b1555028631c80910142088c0a690b5067620a42c740a18c72043c34884d90b32024434982db05c20e0c33882a5156e18e4087869109b2166417082db07062cec0508217044202cc31a82418c72163a059c675021e1a4426c8591011d02862cc810f05c219d459d8091085a175c2c886311b2235ea04ac6911dba0b6c33b8d6c8123043c77384d30ce619dc24f849b085616645bc85d705c22cac2c881f30c62225c2fc80870e7a02547648eda8117090404882230c7202cc33787fb085a265c0a68d9b01661fec2618639048202440a6842d132e19bc1118289021e1a4463e82cf067635f42d2807b0be2273c44b80a102fa022c06d4c7d81661fec31c82410122265c33b810f05c6164c0eb8d888ff702cc33782410122088c087863909a61fec2c381491afa06e46e545f98cee07cc6c440b39dce043c34884d90c72090404883eb132e18c40a6822305122cac19d872318fa07dc2fc82810166437c7644b2b809601846b4833a8123024433b8241021e2de43378b2b085a18e42eb8d970296366e0dc8d7d00f5365e08780910cee0b84120863916f22cac21681d70b26175c6c4c66f0ce618c46be8897010e35ee39e817c966f1c244674091812218e408782410d2213642cc82e1054a19c459586931a3a2ade2bd90f70b1d0f9670c86f50bda3e4216ccb4b166e063c55b40919b120904595842d051218e46bd82a50cea0e04349810f0d22136459d80230122366c16c85910e7a365c0be4091821e1a4426c8591012205f46c8808321810246045809107ca09f26bdc241021e35ec1704b3b8b322cec1704d9794ee) (ReplayFast.packedGroup 6 0x1a4c5648ac11eb61fec061802d00fe2cbc03a8fdf0a463d4c20684290a2e061c55b82790e3a2b6438c8729001a40d44254b2f8166043c26284cd099615ec7ac86cb0a2e1bbc33c834b1fca0e1a560cbb50d263d645604aa5878e0c6a3fdc7fb0c7a2a923f0ce190d5609e42e040b38c7202cc3f080750af605f412981c88fc3367c597432581960c9422687e10a992cbe31c80b30af601540be82531e92101223ac475204502ce597856f0af62d2c03a863902fa3d6c059842d0d0e050457645178a2e1a4a597c57b0ade2cbc3478b2a965f05f47ad8aec81672ed434980b30c7a2d9a059c693078e02ca318c6310c7a327228bc5170c7a2cba575c64106352b265af8b5c88372bac20d8189030e2b22576cae316c22bb45a18d7296cf062452e4b5f8c822d7a5b0c64115c52bee57d863d16492b065a18ac096bf18ec6714b5d99ba18f46b04b438312061c3208acc95db190442c4ae397f62b065718189030e2b02571cae303362e4a42ccb9d15da066c60241139686044c42c8e5e96b70ed41e28cb48d2736543494aef973e069c5774b2f965e30dc0c38be696b312742ba4a6188a229825abc08501550ffe21e83fe87633f2c1d881f29633350c61881a316312d4e0f18b531bd914fe735853e96a73f644354ad195a202da1e0cdf10782313c5354b518c5e368255ec0e51d1d0af657e82c1057a323242ac26d10d51d3601f8abc88071d3442a8403097631fc629863f18f52d362148fc080eb01e403a4b4b80e601bc291471d95b21c6438e4b47885a175c03ac0750a452d0e0898b8c84ab0504697424784aa091a42ac85519092cae0a08b2a968318547c84b3b8442090259cc2ff20152cc65cf8c75033a301a597c18b03222e421d3c3a918be31cc1d38c6a965b337c57d81a91771070e10981c296571b2c08e8eeb0d5e3e8258ecffd1052402a250c5ef1de5102644b8b1c87833ad41e042e589420b9212cc4250811092e12582588b730c8c49343d588b201b21e0c6cb209237c41ea85b887630f041d88cf687b721dc1e883da963b1a3c79b802a85ab40e416a816695ff1a3c7cc42818c6a0a0257ecc8f19660afc5ab4ad1804202347f844d98c6a3a6a0e7cc13039e2bea178cbc119ce0bc465242618bde098224fcbd31a6a06a458a43db893e136201dc03b16a600d45d543b98056225c1ed43a9877233dc1d48cea8a5714ac5a08b4505762d1a482c90515a22dc415f8c9695cf344464c82bf16f5094e0be825302fd241656882bd05762d42237c8f11212241423788fe95b70fcc4ae895108de258a568cc9316ce0b0467541c18432093c0e0867894eb008453a4a71885a3802061c0c314e10ee61d683b91a352b2e0c8818f16392afe094813517992af60218aca85cb0b94596812b1689145e28b818b030e2eda28bcc1103222dfa1c1c51707050b3e5ad8cd719220b3c65b4ab9899a131417d4ab794b604a409a8bb30c7e2f3255ac4f308a9030e06480c294e3030c06680c514e12abe2248aad804640b2554c3550cf1101e23e8425080d2a0e5788a8317452a6e5f981911a892a0e0d38c788dcb104437246eb8dd6081c1078c9a94ff350459240a1814233dc5ef82ef196102860508bc505d62ec2050c2ed05e2329a034c0a100d129f68148ae71da5143e335850e94eb00940b34a6b8be23a3252dc129026a2f12145c28b114d296666a8cd916c2338c8108c1690ab315c31f8c888e571874355862d0b821a3c6ad440388061d3238ac03f0e29106e56d818f170d100e20d8c6708061caa240c5d7043a40ea21fcacd10aa2f7a203c633090211f421f84068e3300fc38c4a0388da341a034c06914062b440d38b7c8e9b1d345a540bd819602f45844a55830e06440c98c34949b2f2c0c68b80894304bc2504a4b89e642b22a4c14d0a911fae11086868e9b2d0c31f8b4c88072fc431f8a5887ab0f5420142b7856e059a167c2bf059d1cae20d803517391c660218041175d1c56020803d157d1bae64a82091a2d17e6024821300f5135e26b8ba505822f022efc41b083e10446d78c828a5714ac15e82bf188d171e5e6818f1621145e01780350a2e0afc5e48ac314be13d401e8e3e8b77086412781df070e3f641198635069e0a1a28bc035005e296c55e8ba908a200f4001871889af0af415f8ba6891b2c140c88ac2880b094c0e483870c6a084c11a83a1050d0f9e24c90f28147028c1f343a38412080c6454383805e4002172c131025e049c5ca42ab831e06543f58bc284eb105c1f14241808a2fba0a4ca710c7629d2081c6350b09028e0518189030e2aa2051cb2d03362ab2050ca03153606540c88ab880ab024477a805481171c24383889880ab028c05080d1008a0244348810f011605240818ee709a63a74339849b036e15f41208c4520121fec02a83ef00f507de78b8eda80ab12bc15c808b021e02443188ab70e761f3c39b872b1dce19dc0fd840502da2ed40fb8055018e09d467086b719b509d602880c70a2e336a120c103021e134c05180a101a202447a482e507da177a0bdc0c702f6304a081c0a301420344022814b0206147c03d41038292028402280a30122022c08781fb05ca15ec3fd81030dd6060c202862f05560a9c79c81668207043c0458091029218c468e80a321be1a4415c84af06ee05b45da80e102061cdc1208ec11e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2960ec8085001a027c31c8b471c3205cc5a58b57014a185416340a58c2a1aac31686cb049a165c1d08ac6810b18e40ec809f010a078c35580a900aa15bc5a940858c7200340ec842d013e021436580a52052207c1248e190c5a1aac625868f0a6a0b2453e83551eed029631c800d03b210b42bd809f010a40c405280ab02e618742b78e190e562ce40e040a58c720764216857b001a027c8188173014a148434382230381095e31782e283b300342b4857b03b201d404f82570c720724818827f0dde05cc365827d029a3fd419d869114f2292a13ec173077d076671381d884af0764054809e83b315ec006809f010a40c40b981d9205202ac5a580551ffa07020ecc00d013e15a40ec81730de21bbc2bd86cb04ae01d413e86cb0d260a2434884f3215a0e7c189886285133fd415e427d8492312c5a6825084af1b2c006809f0ad215bc0ec86f1010a1a3c1ed8f5e83b3003481885690ade15ec13e809f169605cc5ab80850e2a1024144824904ae18d40ec427d8a4215ec006809f206205cc38a840905120154702835303e718ec1d441d98d96200c55785fc813f003431c81d9013e078c70c81e308be09f41e983550b2a364a04fc00d013e076481886cb08be15ec0c285690ade393472c807116963c5c02a84c91cc60b3c349840903e618ec30042cf8dde0d3c55a409f83b2003431c809f03c615ec70c8185069e09f60f186ab0c5a1b2c22f86130b2a192c2c240fd8852117a04fc1d90896003481886391c4e184c6cf8075169615a42b7857b0782033c86181851f1a3e0422f8461100210a43a68523024a053413e86ef069e0b2453a81670d22166c06e81f906a20a6c11e82cf07060b642e3809f0e521cd407e8ae7074616ea2e3ca67031e29422ddc811082a0f1468343838c760d4e1e285c6859f0b3c2ef8c87082a32021a8c261070d0b3e0a48c43102107e678b81f884fb18e437a8f170cca3dfc6c7828683b3367c2bd856f001a0b3c2b48aad060618e481886cb03b21bbc378827d00ea340c1a9842d0bae41942e0826d07061a44279832510520d443848707204e100e4f2811512810e0e0c28aad10ee31c41c34353801a15bc31c82cf0ad22ab40ec827d1696393468180750dde15ec0c290310d960e0c348838105360d4c279814d06760c9441443838ade00341678569155a40c40ec827d169639342bd8d0300ea1bc40c288770d960e1c7fa824706a7033c20183518e121c1c1e3831b133109f637886ef0ad215ec0c286cb00aa0d441c341d98af606142b78639001a40c470c81d900ea2d2c5a38e4d04fa0e0414d827f8d260f1c144427d801a0b3c2b48aad03b2340c2b78b4b1c9a18e470c8b4700ea15ec8188ff50e2a0aac1e2848c83b338642bd81850ade15a4167800d00aa0e1c0ec8e4d1cb2115411580711e2e18d413f802503f10766167857b030a015428f85211c3200342b4863903b2207c30e8a9104f907661c38e190c721a3c57f8f7d03b2036c16a43518d1e18542c242e5991218ec64242cf8af615bc31c800d206205740c2815906fe0d3c1a8835306f60ddc70c8259076a0e0c7268e5901722d2c7fe86930c6a09fc25782e51fb21024300863b059d1026320863d15350e0e2bd838303090ed621685d7168e29c40318217038a10221c1c00d206215bc70c82590e9a15ec31c80cf0e2a173c09788b3051235942dd8635050e084c14d8b4b095e0ed43f08487070622dc37543b5876a0f1467b48b78c761f846a0845114a522ce320863d14fd0a2638a828914b922c63778aa890f718ec3208cca877f0af434941c19ce20efc1de81c0877f0f141df8f4690971134228863b153d1c56541863b0a011a2e46188cb117a1ea44634533916e22c443d88b2864b14cc7c542b781e6015415b42bd877e39c2006c639001a15bc2bd82bd028e3d64192842d0a460fc422f8f5b0e322bb2192cf59028e18e419280751696148c214845f01523d6c14d8aec864b3d640a38639095e147c265845f1eb602a4053885902262bb420d884b0bf20a6c38a81fb043e1a2c3838324909718ec55b468b957e18ec52d44d9987e2b842348c3c83c710b45a385d7043a078a15ec56f10963d6c2bd800d0c7202a415e8075039235ac57644059c323c5c26c42bd82fe18e43458055057a1014576484b8af605f215ecf591dd63c9c3f542bb857a2d5415d8b4e8fd705fc0be80a9070d0036006884b169615bc2bd817f0302051c7ac8ab90fd5094612890768fd7148c7ad84290836044c3f58858957342d41f48d670221216642c8ab903122e2255ccadd030e2b32239c201195d073e23981ce956f2bc4605819b1745212e006857b02fe3d640c0856f1eb6132c6f2811308361fac42c83bf01651fae22687e18e0e1c7638489988e33035c3f544738c7a066c5f9434b877e07061dd8c4c81672f4c58a819b1855003631c800d038201d405981470a462d2c21684290536093c83b41c1801a02cc365863909961334262851f021e0d2c40f8d9f0d560704239434b8166043c26684cb1b3e3f94061cf3b070d00366cf800c81231b2c19a86af15721bd2006c0b3028e18e4006842d0a46132c26684c50122030c1a5821d08e73cec769838686971b2c2eb8e190c5a364c3f08277069611cc28bcc4b070d030e2bd80b31eb22bb2006c0b31eb215ec2b78147176a) (q (ReplayFast.packedGroup 6 0x3d647608639080e09e46fe827102d205d422f810f02ee32b40428a7104ba023c3f0831b047e1c1c59b408f866a117c5758641049a39cc452871c810b2b245da90f1042e023c31e8084811f117c0484085814a2fca01dc00d0b06023c00680850c7200140a38523085201d4760803b0131023e0068583000a132c31c800d1d82021401d90f106fa1d12042c00d0b0600140ba8085000a051c04780fc810b0014006808502ea160a042c00d0b0600140a3808f0a4610a431c800d1d822d1c5a5850d02d205dc7ac80951b46021204ac6e10dc6199453d4085976a3b0436581cf1cd637f4716863504ee2b2462580850e0e1c2456d86c9119e27cc3ee89d0811f00342c1808f02ea0012047c0050996117c0068583000a13342658147001a3b0431c8cad02ee05a40dc851f0a9602542e18a71132e2a44047825d0bda1bcc357809f01560c6c11f87070d1502ae12e8533049a033c1ba823f166502560028169176a1fec564800d0a96147c0bb84cd195a043c2658ec10c722d047c885ed0be21bcc33886af06be025414484530a661b241ba82171a6d025604f863d0123330c18d88a50d91023e2168f9080db02446aa40059ad6001201dc42d103d00160068583000a00343658639007602a403684b31bfa3c5c716863504d201d41ea90f680db00ec002814b02d60034760863903c601b47ad80aa80db3b0440e806d1bf100ee01d808f043e07da047c005001a052c0bc803b011e3d6c7608639132e05ac0e7408f903a1a8c338827f066900ee002814b001a3b0431c8095007601d45a38523039210a4128403b8c7200340028095011e3b040a5817902d61d7c16d850d095e37942a5851f0e3200ec482870708dd023e760808e812b00140a5816b001a3b0404a881d079618cc20386710cde09dc71e82791e9203dc036847b08c6227a036c81900da3f7a04ac00502d605e40068ec10c723d6c0558b4714e202546f280c3165a0ef405940ab801a073a01acd830381001613e8639001a3b0400281e30296117c2148e270a4500160068583001a3b0431c814b000a01d45a38523085200d404cc4b31bfa3c5c87b86651fc900d60a580050a4610a431c800d1d822d1c01a881d0c660e6c332808d8bde167201ac639001a3b040028b47159218c43fd814b1696148c214840d1fbe01d404683df016e3c5c0108eeb062607e456c809917d202ac01a84bb051218f466840ab818a05ea052c19f1ac50266318863b0c822bac52c81311975023631c800d1d8200145a3808d030640ac052849f077a2cb2046c639001a3b040028b4702da073c78b8f40800b00347608005011a023e1e58271080d023602a814b000a38140068ec10c72147c40f808d030640ac0dc8de5095e14341ef803b093e37f478b90f70cca023c14d88a5043224142cf85a908dd023e28f828d15fe02c440284ee8077052c70282490c761f842448487011e07ec10c803b0131023e383886e800b02340c180551bca00347608639011e20743198b59080e1a8c0368335103237f423d84550942089453880050c8208fc4828707114d001619a80ab000a2294384890e844b0cd45648217044a18f469b83b71a21089666183bb196d085e19a887b0c76190436c8f891975023e0068ec1011a12bc31c8de500aa060c81583df011e29c44cb825d0186241459687070515030e12486410156026638488ee811f1fec31882ab014a127c57d807d165a090c31e809917e502366cf808d0a3e00347608639103e01540b680c3049e2bfa046cd9f001a05b402a8ec10d9618e4112842d0bae187410b868f1656023440e86330ce219bc03680f71032164423d808f0bf60ed2046c00d0d96092c05b8e6b011a37f431a8516849737f48538280844b05b40068ec1044a207431984070cca19c4337806d008a2cac07b8b75103202c423d85ef113e07442cf422582da015400686cb1bfa3c5c716863521ee0e1c77583350cca19bc1158b751c7a02c40dc81cf04f239ac12582248557031456941cf976a02940e78afa851333543208d4e84ff368475582e284fb00342c1424d92421c0c4914249890a1f820f9cd29089e2a5a0ecc43309d107061a58e70814b18ec3208ce5177e06a458040858c76212c042409188da2c8a042c707019d0036006808502de02440428147014a03f607e8522814b132c22f4091801a02140b78085001a02440b4856f16963934073814702221a442918429085a05c43468fdf2062070437780a51982168a052c0a5074d07060068085028e024407381110d22148c214842d0b4602440068085028e039c08886910d960b3433c9097064902462b7800d010a039c048856908aa05c477440918ad2021426684cb0c72070435586ef012210b440f89970af612041d8809f95d61f82048c1c10d56096437786ed010a0034818809f0af6043c38a8de50996024405281f305562c920e0c085098a13342658639001a1b2c33c851f07ca0d5478b82b6814b1f8431d80a510962fe40c78b28829311442268a6e819f25d44c1898b0f522642052c63b0dca033c0a482e51556320c425882e813f00340b88085813e02142b78f5a810b18e400681d90af6027c818808500ea2d2c8328173014a02a414d81c081570aec57e40a58c7207640428b470d5618b470c856f1696003404f86cb16ae029412488551895) (ReplayFast.packedGroup 6 0x2e641e28bc28deb378c2b78fb91c323e0c2b48e490d5e199431389dd111624e44f586f5022a0e4438c87171dd61c545ee90a90b7d1c662ea833b05b604845e1847d01b20f145cc4717836e161a38ac50d0a42219c4e387bb1b9a35e2381c86d10fa1ea444346f59bc638642b789ac8de7151c78146558d521952378c9f71226275483889708ddb12dc28846eb97a629845eb43e78d520f9a372cfa11c751b862bb856f0db700142c046c98ade160a362c0df097603fa351cd7f02aa0e3454087d08d0f0da46b888750fb617747098db88ce705446f043a393020dfc37f898486ff19cc4c183a306fe251a1d1cf17130219cc4c18e23074519ce38289808ccf048c077868686ff0dfc1d089810e1225fc7828705130517162e287a88b73157c42743b38b72199c1d783b31899199e2dc8c5d078631422ddc2fb06690b961728ea0879b199c33984d4873710b418b839a858f0e2c1e64297852e16ec163469387ee166a321c643126d1a3634480388d17033c32646898e0a390a343c2f51f92368233ec60905b6191a331c705138519563318f2e8ca30da41b988ea8c970dd443a46499382257c05681ed1265190e4b181ed13e519061bb88628c7b0da41b988e48c671c144bd45e98ade37f2274c5550ab2267a204c1550d060a841b686db09d220842f48f12879b0da4842435186a20f34204463182aa19522efc7050bbd0ed61da89588c5f14f46dd88068c5b19f434189d28beb17c42fa86468c3b01bc05b461583562e522dfc9fd07ee2792236c46d015912862df84a08a0f03b475885070239184e0ca8bc28c031b2c45844a193d215544fb44818dfe27ca1a5c4810696351a24fc49f094234f22fec3910c3117b638489f28bbf15544f3414981a605222e3c3911aed16fe2ad90e085cb0ca4056411b8be6111c08d85be858f0a5c16382e514aa2e122ddc19905c9113e504901f13a9101e20b844e87ab0f5420342e385c6208a213c079084d0b1e0c682c68b730f1c5ad40bb8cde02ea052c691014916b635486c48b471a0c3e9442780c62ba2190c4270641166e2a88b9a8a7b157c6204009840e0022227c44f018e4114299ce3309210dbe1118f5286830dbc1a042f392f20bcc4ca4525914a22bc7ab4517938a268c4e487a9137d0b7610e82dc84a33fa412845158c4e11f227fc62720461932277c6431025137e44b84d4896718247b8424f849e12cc572819b172912ce0c481871585123e75e848e894b044c20d844d10b1128624f86bb19e5127e35c86b719d912267a38c5a890f2e0c0c78ad689031adc35d8cfe88fb1824326447b96262f3c0cd8c2888e7107c20e8d5885e31ecc59f42ef8d761452175c2eb05e22f3c1778caa88e317c472742ed841e11ca175c2f105da0bac5d64461805e00b452b43e5865a245a1ebc3d708c223ca036c47100d908fe1f2823f0b7111c6233846b164111be10a8db288db3c744e64463883a1452230c32911ad103624e84d4881334ec2718bd8880f236419488fc87cb08fc47743db88b2134a1ebc323065a24aa1eac323065a24ba1e9c2290d8e1c5a1e0c25907810f3626f84e517a90f2e3d9849087630ec446d832912050f0670f840a82af1c1c0ab43bf8c1a11820d9c62107ee1e9c3f68471036636f21d8c32d07610ede33e89110d0a28221dac92d137207b44eb43b192060c8c49a43a993ca3c644df43a7854a0b821cbc39713390e8e4bb81ed12390e7e38289f4872f1bfc4cc43838dfe26ca1bec6fd0e0a26d21a9c80d13c90d466988d2d09c22f421a5c6b70d7233e21a4cdc5100d0c962e185ac86370f0c73243178bde17cc32341f383e634da15dc6bf10320f5a14bc297057631da172c2c7180206ac5be42e392ce14f212ec25d163e2f8c0cd8c3284bb097456f819d159d0b6e2ea85d300f50af615e8ae485b3224427f429785760a5a167c42b15210b361528da085770aec52a8b8f03322e12163c19f034a2e6215ecbfd0342317215dc18b030e2f9215bc189030e2b120e6c1cd03890aae137831683630aac0d8424d849a2bbc84a42ab96e612d425b8b6e853300940884297981206745d0428d882a354a145c1ed12750a263288a08850308cc40a427f8d9a3762121c2431e69085e31482171d0902fe15480be84fb189c7b74273829a381212ec1a1034e2e32128c62b217a1922127cb8115aa063c5fe424b84962cc2126c24d0322063c58f424d97c60654567424b849606440c38c3284972e340c58be2849310b432742438efa1dac3d5423f86520cb446a4225941225c44808944813f113c04f4217a04611fa0fbc045009611f20f1c293052a01ea0e7c297053201ea0e4cae307860f1c72e41c18bde17cc326417b8d06150c1c6868882cb149436e41499cd6408a07ec25320a903de139826d0b81033e13482730bf903161e6840f07f9030e21b8e6a817719dc0b2409f8822027a059c397069102ae2b79046814b0ddc252409f818e20ba04cc5fb1325023e0478d5f154e113c6a8409584f609dc22c408d811a214a048ca8b08a2114c680408f811e2a742268aa2811f11442298d4c811b052461c4085818202ec551403b97163e5a006c44d08a229bc54483ad1531001631c800d1d8200140a3803b103a18cc3328085168e148c214808d073502160068583007600145ac84cb001a207435786650796))) (q (ReplayFast.packedGroup 6 0x5c4f74263802e098a133c01713d9097600b89e08463005c38740a5802e02920fbc01713b1059600b89ae8143005c118408b802e1e2203dc01704cd01ae00b896880cb005c49e4063802e372a030c0171215017e00b88cc8097005c45a4049802e2282023c017113d011600b889a8057005c44b401d802e00aa00dc01700f500667c483d70a860ec200bc047002e00643808709113900663748894802f011c00d801d00c215f42b4856d0092100400b804502aa006442b40458e12221a00cc15500d5005e00d801d00c215f400b8049003215a40b3856d00c6100403285d700be012c02284d9176a18ec14d87090e0e30ec1f485be80d70fcc2e2885a803b0074030c0ad0e0a367c449401d800a15b41cc81650115006e0fb801d0036005c00c83850e1221b2024c3a11062196c851404780d6011c141804b008a367c438883121dd011e141806b008e367c4268f170ca5011e12e804705d218ac4c388310cb6277c323883710ba170c729877f0fda201c16a404785ce0184024804700c6182c66383330142097c24242e9911a100432942d5910216c4329425d9062196c4ef8d9f071a2172035c2830ca201ac87a870505d101ae2248e490d5e16c4035823509fd01ae200806100be0114023806300ca0b5436a825d0a2615142c4886506fe20fc0358850889315a46f142838096011402385ab0a7219ac3138fb9089215a43e18283065a140c2c1806d0d5e05b40b586d90e0a21f44328849022a1baa224c4011f72119422490f50b861c14381888a8893005c00e84650892189c36586090d151b5638288868c631514318466b8a72194636886fd0ca114e62d580610092011c03185390ca6182c663833d1c0e1b74332866b063a0e92329c8990dfe228a29cc6270a72170c30486468a7310046cf888d1f7222041fb88990d3211940308063100e1fbc3e085390a1a17fc44485690f860cb42c186710d5e05840b4816d067636840e345ff8aa212642734539880214e42be41f78ade07da2d5c5ab1b3e17fc0fb856f0ca3227438288a28bff367c37e86ff113116ae2d58d9f10e116ae382886c8a7315a443c45139106151443044ff809201143158286890b012c0228cf508d22c12217c1610a950f9e3478ede80db01b428943658302432c0c243518dfa17fa191c5631a1109fe80b8a4d0326061c612425f86520c8c05542438e0a22b20e3c1c704be0cb42b48ec106f23ce416b840b03760d4c1218d4b05ae00143578335127e0e2c13f424384861602196c5691b45090e36b816d06a1071e12f82d70ad20a0c0dd86cd0f86378c33286710cde1a5435783890a7216ec71c815106861df43b8827f11fe22044f289311ca2090c0f081c7038a004213fc151037638e41a1877d0ee23e2476083791e720b5c205827f11e23cbc494427f82a206ec71c83430efa1dc413f83f712123cbc49d425f8ad23b041bc8f3905ae102c36688e912a20fcc4ae83f704be25ac3e18de312da1994337832d0b7609fe2af8d0a84bf1c244b641bb83760f9c13f842f04be121400285690af909fe16b842e84bf14940dd83e706ca10bc008822d04fe097a217c1bb07ce10bc242862b09fd10be0dd8701085d0d961b2883a890b0d94486442f8c7a244a1f3c1bb07ce2174292842f04be36644a8894b086225ac242856905ae3b044ae83f30abe16ac4b6442f8376194447443e7837623a46ba866f1b8619420ddc42f06e60da41f3883904be06ea1f3c37307ce06ee38381ba87cf0da41b9883907cd097e292836304be0042328c63d06ca0dcc2928701130e25aa31ec65106ca25c22b3c6511225097e116879b0c563d6c12f44ffa192149212fc60f052243340de825e885f1bf432843e78a4a09fc116856683070bd40c141bb8c7a2432055c0ab1b3e243a055cdf30156240c2b482d706f23ce476088fd081623bc483855f07ee1c1c05687c30cde1abc29c88dd1bbe4142055c0ab11fa1b440dd870712223ee405640ab8da21eac37288e71c221b2c0aa87bb0e0e0da405687d10f02194c38985451dfa23b4217843509fe02ac477406782aa1264151839507ce1b5403347d18dca239c8308f1711b91eee2ac855511de15dc47e46e59c22381c48786e50f551ece2b48dfc8dcb3ba438380ad0ffa3ee446e833511fa0e4408a8f3b074205b437247ab837624423d3c1a5033e2f3a280cc19033e2f0221fc501159610fa351c32d0d4642e2372cddf0e2913f637284fd1dd51e5e0378e4c89671a3c01583eb0965076630181d88ebb03b476b414581ca047c3ae81448ed7104c80c475f883a04e438d474d85a63f623a2c31714651cd60208e968e57051c7ac82f501ca36c46d384f11e350516278814489171144245908901fd1c767b484f48e330bd40728f5906120bf43cb84f10cf1119e3048a7686f7088c442422f845e2c3c68784691a1508be1178b0708ce2c22117c46b140502661bd822f0fe607541bd80991d7d1bd647088f7012e2442325c6050c95168e31581e30c990ba62e186271c923ee46f186af0ade15a437a87030b460ba416d829508f9168e38c85a3072224ba38cc391124d168e1c887a912690ba62ea85c30e2e16246f185690ade153c72486af0d2a19947dc814b1dd60c4c29090a90e2a1c644eb89a5125e27944de85430b460ba467d4719822a24d43d489268e2b) (q (ReplayFast.packedGroup 6 0x162415c82cd060a289408287310e6e1d643c881e700b60f8a004c4af1416026c52382e9144e00243ca804f147613242618f6b061628ac1d58a388013026c52384af009a2844505873b0eae046450d86d709e2027c51d84c90b323dac51180091455027e0768f9d147a1b5c26e858b0b12013c20785528137026c257804d1422027c51d804f0f161e5439d81190ef2286c04086d68233009c7b3409f85ce282c2c685890992130c7b58a2b041e079c512830d062a19e204dc4af009a28440138a0b0eb61d8c39987510f1a1e840278a3b0992130c7b58a2b0012288c2cc8a4701021b5c7b38a1a8103162c2c484dd09f628f420a83fc80b307fc1018a2705d2291a027c58b00b1013602682e7141616342c58589009e28940f3875b0f1a1cac25784cb1476016613a8a3e809f013c50f86a7148a05a450d830f034a28e2026c04d1456050450581fb041608041078207144e28945238a23061a0c5402c8599085a2e5c51f8a3b0036090427880d7141e0c84506809f1479013e0268a2b1416013c6d884cd098a0c2c0284059861a0c543ff4057861e01461d68a38809f01343488a2b14160eb451c830b09e23d62026ca0b0e31009e505858d0b12015c0138a1f025e04dc09a8129142229045158a17009a0b9c17e830506121ffc5128f61023101360138a1f0252285c0978a1101ca04d45158137148201640928a0b0b16162455e81451fc6137425784cb147a3f7451d4027804e01343ae8a17024e05a4508404d804e013451581310256284417a8a16809b286c0288a11024e285c0998a41004e282c026869109f9013650d80511422049c50b813314820384027804d00ae04942c6858b01361fc43ac870b0102283c10a846f1449026e0138cc5148e016402b85890b9204b47314051804e0144027804d0b1a162c0ba8a43141a01fc17a8a1701c61c2c392809a825b087c88041198b1a0462013c05100ae16342c482e7004e2904099812d0272284450b8a2b02d20c1450d8a2503ce1d6c39382fe82330ae4169811885ff05d45218a0d00fe026e04d8451147d009e173804f009a015c2c6858b0b12009c50b812714220bfc51281e70eb605a41bd42ff804e285c0958a2b024e284417f8a3902d2067450d437b9436038c386807f05b305d450641cb82d2286a08cc1cb1445009e173804f009a015c2c6858b0b12009c507811901ba03b40728a1b14220204098870d14561d6c18281e714490466173805900ae0494505858d0b1616247e88f9d1b4e13742788a3d1e360ff43cf876103ce0462013c05900ae0494505858b0b1203440138fd11f3a369c26e84f1147a3c6c1fe879f0ec211bc08cca25060a0c3451587ff02622842013c05900ae04942c6858b0b12009c00f811901ca02dc5088465026228ac1828309144a07943b187a107f628f4212837b05b111be2c690d4842b034410a83051f3e223c0a78f411fb611bc7df452d9a422f3c0d48b128a53173c5a4451399fa06a45824467857a062c0ca8ad4888715942be443d8c7a159a204c54308110f9e3d18f79046a3ccc315839d087a0564857801c801f003c80243c38aaa3c3217bd0bf1dd60bd474e41c5886e21ca081d0ad09e605fa02ac2f7020607146cf80551e423c5c48c8329022a13741e18f410ad2071c3e186710cde0f9c5e5855f0aea25421f3cedb0436110c19643c39232045426e85690f861604760866f1dd60fcc6ba895104b216e217bc1030553367c4b64103838a18d436880550e0a0de44a78fb70ad21c1c33786ab015a0fcc08187bf0fda201c2e183170a6d040e0e287050da201541bc86351f6e1aac1f9894f1e2e245c29e810312a9015602a8961038a25b42aa810312aa1c1c3468987015901560e28f1705521c1448c8e5500a90aa6382896280ab01544ab41c5838a38bc6cf895c838b38bc382895a8207071402a81031e2e07bc3828f170c6a245c4b08555022a1aa4294854509322fdc3ea856f0ee21ef427683f50d861aac70c85c1071203dc0f08bbd07860bda081c49b0a321ab42b683e70206142202ace2f00a9040e37d82f480ab07144b6844b0e1225ac4ae8f17123204544b1805512a215444b6832905521a4469181031d820fcc1e0884e8207261c08786911e2e18d436585131f0e402c2968e9d08ce18248068103016205f2296d00b1f0e0c4c04590e48a27144c28f85210af6078c5ca83c71765144e5e38deb09a61adc170859917990aa64b689190652257408a88e9066a1a042d68a1303df0bd477586691dc901564ae896d0ade1bec48c8555065207bc4b5805511d20cd43408a370b5907be31a81d78d9206e40db8400838b075c3ba81c5038d075e31a909d0ad216a4224851f000a14842208344838b12744148fa5021e1a442b480111c2a08cc15481d70bde071417087f9062507360f781cc83a708b40e94503a086060227fc6331b3e25f226fc1611e6513666cf8663138912ce1bb83f8890b10742108d5687d70fac00e4449865a1ed42c081690819005e00b84b28133005c04c4441802e168a200c0170cf90fa600b84de85b7005c16d42e3802e0b8a0f1c01703c5073e00b81ce8077005c01d43b9802e3e3a1ccc01716a1095e00b8256870b005c1dc40b1802e02c21bfc0170e450cce00b861085d3005c2204011802e004216ac0170a590a6e00b89f88507) (ReplayFast.packedGroup 6 0x7ec0218a27041608145158a2305a63fd2021c001142e00fc0138795006601740fd804d1482016450881470f1a28fc0218a0f048210b4523865d00a5010e0268a4100b228440a3878f0e521e2c3bc803300b628f402180d70a5e283202dc58b0b1211a41fd40598f2a1cec0008a17004e1b14521405384de2892027c001142e00fc013818f0322283c51c8271144e032402e81ff04f22892026c041143e1e5439d8001142e013450880df097236aa026c041143e013450d878f0fbe1e343e38027023205bc5218a0d08a615343828e40809b00040c38a1680831e2c0198041009a290425c80091421013604f878f0e521e543c580330002285c01f80270b1a162c51f804d0172036406880d500ba289c5078a0d00b2082c102809d00fa28945158a23047a1c2c3a680df1421013651f814b013e1e2c3bc80330002285c0218a3d03d215ec52240438f2a1e4c0008a17007e009c2c48425029e07ec02e80c1019a283c5138b3b0bf2022c10c8a47144a28ac0298a2280831e5439d8001142e010408b8a1080831e2c01980098002285c01f858d0b1605d40b48a0d143601fc071870a8003002400082f51421000600480410eba286c07080011476009c2c48f4109ba010c3cc80c5147a13ec52084b91f0a04c2021c00114761e340274041943e002417a80411482404c0bf404180120bd450880011476009c20c84b9009a1e343ca87c70e76144404484dd1bbe286a000c00905ea28fc0008a270b12016c09e8ed700821ec43a98043148e083420f863f0b91010e50880811456082c095859914450106004805b1dae04f40208a1b05ea284439b8043148e020451585991c56288a040c3390b3202d2021c7cb0012016c7a084dd05ea28440178001144e28fc0668027041a010c52086b708c5016e0008a27078e287a028d01b1485010600482f5142200bc0008a27147e0334013875d1d52404c6ef8a1f1456290426e820b083a00c43e687cb0eaa1f9418c871f025603c451e80411446291c51281bd0b65012e17a81848063009c007c6ed1485000602d8a2b0096003c01884dd143e28fc520841d0196002417a8a41004e2844521802f096e1bb43ce87c70f960004399871f06560412018c04b143e00c4507805101da062450d40518012048a018c04b143e016c515827100a1003e0258a1f00b628ac51f8009004e16342c58141085200c452382211676018c50780d7007a2834016807d0102047c55e80dd14220f24007408189ee065c52240318282032c00480270b1a162c107841f0062288c10c801b0482035c5078a0d007a00b47c9807d00861c2c06e811e8063083c00480310086095455e8a1b14221ce4095404b80b628ac004858901ca290421482e90096026c52382ed043228945118081157a284415f8656810300c42c480810086014c3cf40e581b204f402d8a2b147e16342c480e50bf2006c51281fb0442291c0788f730fe1039620e813d0012162c2c4842b0846291c51e80f120be1fc202dc65f0013016c5128129027e0c0451c8125147600240fd820303fe291c513806301b2034c50f8195141d00260048a4101ca107451f40e585ce16342c4805b144a079c09480e50ec61fd43b08a11005e049451d813f0082002452080270e3602e41bf8a470d6e172a072c125147604a418482fd00b628941738a0b0b1a162407287431b62330415c8a2303fa3d8a092c12900b628940048a4105ce16342c58589083204cc50880e5024a07f45118cc1095e04b41f141338012290420c805b144a0b9c2c68589009a04b63c9876103d504a602d8a2500122904173858d0b1228ac10081e70eb61e340948a11025a28ec098c419009904b6515805b144a0804173858d0b12079c3ad8751025228440958a23001229043b187f501e21664523412b8b1a0c42094c009148228ac173858d0b12016c512820103ce1d8c3fa80f1148e1d6c3938a0b0276049451d842b025236c426384cf061628e41d68a1f02d205d450d8a0d005a04ac110821d144e1a7c511412b85ce16342c4805b144a08040f3876100820024520801b01721d7c51f41298b322c9a092c2e70b1a162402d8a2503ce1d6c3c680091482162c20c83e3023312d452140f18b121af410784210b9501362c590688013050402680f1001228941828a2b059a083c103820b148e288c513842d15220a3c7ec400981e20024505820103fa080c08c8a2b1446291c35a84f105fa20f208cc201040628ac8328a4681e30464078804d205605fa08cc2e70b1a162402d8a2503ce1d8c3d0858b023103c6173858d0b12016c51281e70ec61e842c580f10233137427b84fb148a28f42d38a3e81e30b9c2c6858900b628940f3875b0e6600240268a1102821b5c50d8a43023212ec47c8a3a80b70c141878a2b075e28e2027c05b009d026e109804a808713ec51e8043004e020420a832e80b712ec5214057819628fa004ca0b0012287c02b84c909863dac18580511455015e0048a1f095e013450882e70b1a162451d805b00ae0c14512809b0251015e51d80f10012287c257804d14220b9c2c685891456049402b8a250253079c3ad87330f1a02244208a1b147a13ec8154125941608041078207144a291c511830d062a20f2078c0f109e228d204fc417147d026e1018549148d016e257804d14220b9c013858d0b16)))) (q (q (ReplayFast.packedGroup 6 0x19942da85a4839b2fb4707862b14620a4c2bc829a838f367c37f896c837b18ac518829305363c5c2bc409f813e04ae28c8442813f367c05f86b5026a39fc2b286e70d9a41d40b288251b5a04ac0dd8025038e158c2218b4d0a3a146c04f81cb037a04ec6938b77097634fa0e5cd9f0b1d071e2518d750dfa06ba0decd9f070e05cc0ea81cf04c106be6cf8382834b367c08a8944833f0d9c1148e0c832f0e341c880551229064e1c88ea0831b0e441c9838d1235061e1c9838d12dd03860708b9515ca069c62e4183934a267c4a681ed1249055e3578648829f160c0e08031062d052e63183c71971051604683c5012302445468d04827f1bfc05540ed9f8a159409580ec80e315842ad807082773db409d413d930e3d2209dc9d10dfe275209cc3231356156c4db40ff80a203fa09bc6a50d25019e49c806707e504d641a80be82671b0421887d90de504c634d849920a60f0a082c1050ad21b6a096c17709a901466cf8050825719dc15780f304b904a602a894880a31c1c02840e78aaa019e35486c100ce1b4c07340518e1218e42c78e2f1e2e18d400289e502562504354812d1366157c0288dfd1ba60e8411a85690d5604a42df89fd093210d427681b30f7d01464a086a9072218e42c7896d054601440d7812880a315a47db832d00a21604338816902da0b7a096c6390b1e3c5c4a08e2f13ca370c2b786e10cde37f40da896d025a38242f6412d85460e4424c855502aa3c8c3a485c682571c2420141298c72055c2f6404b8096060a092cceb08d233a207fc0ad0e0a11b205fc0ff017e0b5c83a83a4823f03441ef853e817f02fc1c985651f9a0e341c89075123504664a186fd128102fe30b8565104a15c47e28f3901260f7c0b48119017e05b42b285fb0bde0e64296811f1e8a1b7c1ac81ba823f146c05840bf9f8a15942b8816907be20942f7907502ca05b405f852d0dc606ea08ccedb066a086c0b68256822f2f0c62e819319f904167e28639104a17cc84e85ef0aca160c0b686e30b1d03fe2b28fc501e31d74809858081db1ad479240e785460e5424c85e5078612647fb40a98702186c05481d3077103961bb816901b1038e15e84671836062458240e1891a063c30940df81be2b54612819717f9037e06f8ae5031a2c3a06fc1890346319206cc2a705bd03266128b0f03362f2a05dcb0d1a2a06a45e4406584d63d6c14885eb1e91017e1b4805280af15a405d404786c205cc1ac403383b600cc00d40078b0e001c0878046800f001c2388da9008e1b3c28c805f14f2015c24e85830af218a423e405f854e3684003864f16f20c4a023c00704920a9c32786910d9e011c6d08b7901b1011e0a385231b4a160a003cf0902ba0a9c2c386cf0d22160c6d280c91e12039c0238029000e131403284ac800f03242c382a70d9e1a442c18da51e12011c01482351b5209c40a386790c02017c087800700d643bc2bc405f828e0c5c0879062808f0a9c11a8da90d9e1a446d280e7003a037c222805f008e18042bc40df854e08d436786911b4a1be427790b281930a9c6d080c90b0e03661fc831281ab0bec18940cd84460b72064c21f154103160e78f6e8177385422485210a3e17bc220404f809e0e7c4fb40b989d2136205ac5470a8a136204fc7c91a2502766788bc103522c0a025c75d0095026e2808cf081170d441cb40898a262f0a040c60f04c901fe034807f02e212ec294407f97b62c6c0c78c6e80fb340c2be407193b61bfc4eb405d8d6a018202dc705015501663078e5b04fa15e202bc69105f60b32029c603086618c2028c775038d013e37e848080671a3c019400789f2001a026c071084d010e2098484808308b40e6403f879a0f6a019c3ef05b642ca018c2e90af900be24d80ba805b00b45ec8c2f033a3482016c7a7185206ac5c140278af61d9a007c08307fd001e21280070d7d00264c485431331001e3588522800300240038a1f0002285c0c88a3904e20f1c51340098002285c0038a1f031e283a003c0091482001c50d857b0002285c0cf8a44800f01340048a41006628ec0038a43095e000450b81691422037c0a58429147e00fc013858d0b12031c38e80ff141e1cc40688759003607ec0f28f65144a107c1678a46800f003c0198a3b001229042148001142e282c52281a90356283c51c83df04ee18dc6248007079e37e2007c0090af62902004c001142e003c50f800901be038c0e58a108013003c50f802d147e10740008a17007e16342c58041001228440178a1b0086283c01887c50e1601f40264043947e003c50f8041005e286c0048a11004e05ac1ef8a0d08ca290c063841d096e122a017c009142210740284009805a10740198a3b0002285c01381691436066c50780090f8a118c1778042805b00bc01682d9142101060078a1f147e000450b8041141e066c50d8a43004e05a450884b70e3a01360b58a0c8083000450b84e100822912021c6b71456269c523400f947e10740008a170086284400781931489003e0008a17005e009c02787cf031e283c020800e808728fc20e8001142e061c0c781911436283c51c82711486289c0b78a0d005a1144178804e808300cc51d8001142e13742719009147900ce51f858b0066027c1f0844d148500ce04f8041143e015c02c8a1100661e540268a410002285c01f802700ba) (q (ReplayFast.packedGroup 6 0x14840f1415f866a03841d783c5180608fa0a9c3df1cb20eca0a1c2350c6a1aac6e08287042607e2003c377000d03b65f386b717c100ee0af803a81d3252438281d281ab03b405f40b987de043400d409b873e07f2038c1a5042900b6396841f079500160ba817702d200b47ac80050df2050c083810f0a463f7c03a842d01d20cb4365869108be15ec0388777010237dc3138de30492191c33786af04e2183c06a80b909fe054c04d8b190d72090407b892082a70eec0c1822f0e0a079205cc08f0122015405c83bb011e1bac0f986b902a613944eb823902aa07620a9c4571a5503a63488ea30be21672040cf1701fd01c619685fb029e0f64751882901fd00b600286f90af6050c0b4810f0a463f7c21682990396053c29d400582ee05a437c857b028600b40a9808102221334262851f01620014074807102d23cea074c6cf066a16ec156835a80e3117c04583bb0121001622f857b04d62dac002828f00e2023c045400584d6117c00280e903b6024478b82e483b71e940ed40e98c4e0312040c6f9004a042407480750a463f7c2168ec704d608ac14c80050df643dc3329067010202b438282ae805b00b40b486f908be15ec0a181531e2e022c027808f050a01c42ef429988be072c045874505b2023a0a9c54b05320592016c05102d21be42bd8abd005a054c035832d0749054e19a809b07aa0ec42aa8d27185e2a5469a8153080d0b1e02880ad0e0a0b1a16cc04f027215641be42d7885a053400d42d3943a28840c58a48854707fc1518e9e859f1e8c1d242cb80d205cc63440ff9b3e03fa027cd9f009d0b1e6cf83528233367c08c41399b3e04e2045cd9f011500666cf8018857b367c71a42af9b3e11b2004cd9f00110a3e6cf843c8377367c0dd428d9b3e1bc2145cd9f1f110a266cf83b6850b367c250427d9b3e113a112cd9f044909e66cf82f284ef367c1d442759b3e0a22135cd9f0a4909966cf87ea84c3367c2f0425d9b3e39a212bcd9f1c5109566cf88ce8483367c4cc423d9b3e26ca11ccd9f13c908b66cf89f2844f367c4ea421f9b3e251210ecd9f13f9086e6cf89408433367c50442159b3e27a2107cd9f12e108366cf8a008417367c4f142079b3e26c2102cd9f136d080e6cf8a068403367c46941ff9b3e25aa0fecd9f13ed07ae6cf89f083d3367c4fd41e79b3e0e1a0f2cd9f12e9076e6cf899483ab367c49141d39b3e252a0e6cd9f13a10126024823905c60d842228447037b0ad400e41b59a6634e42288a928367107c210828c8307367c7a54041855e0102094c4290af903de07b87b90ad206d46fe812881ef367c7dc8627095e060c2a385430012275c8758a311bf600fc2b785c3189e26a431789eb0d5603dc70c418383060b1c0c186270d9606cc6fe8ec11bc6258402a83f31292183432c8dfb1452253a0d9c1830a9e15bc0d98961129e01544a489650c9622b20d9c62707423cec77482351c32261c0a88363036626a44f588c50a7a3ab474441b38ae63c4445d88c90fae10d40d941839f72275c0c1895b1e763ba46fe898702a20d8c2a785731181060e24b8fb905ce1a0c257833f21e61a546fb8dc30a9e1a1c0c141b585463ee434187b90f8615a433786ab1bc60e240da8341037a261c46041bd9f721ee43e1866f0d560b1c0dac56905ce151c2ba832d1e720e8c4c789731bbe102c4714133837a01440568369026615542af89350f06249a099c05103aa1b2c0568133124e074c1428583124206d402986f3126a208422d8a2d0e8e19ca099c051015a073449a862703a61f0c760866f0d2a04cc49c41d5815a151c2a189210f7224d2099c6210b121b2c3418495095e176415080ab039a24d487d89210c061bcc218813310420f4c1138c9f00f5074e2a785690ade24d44938543039b3a0c2ee8874837b1a0c0de8d9f0232205c02741bd9b3e13740c683a5023204540e68ed1037a022c0dd8326839b367c08c8115074a0634341849509ba0b1c2a386fd011623447bd8a18837b367c76883810116199c2a38be28277367c055813b037a07b438288de837b367c055870511d104ee6cf80ab0e0a23d2061c6271462088487a40a38d5e1f0a03dcd9f11521c1445540678c5628c46fd8295007e3bdc16d40479b3e04ea01fc03f17da383c306845d037a01ec21c85f70c5628c4149829b052a29ac8618dfb08be25942bc80c3008e019a03dc45f0c1a211c74885210881011e315860d06660e8402340679b3e15e475b862b03060ea41da80670b0e3bac18981d30dde01ec3488ac702261c142a189bc80f7367c1c3852507aa1222033cd9f02f205d476d83990a4a0f540ea403f9b3e2fb4707860d08ba06f421c862b1bf63adc518829314d6430c22f8965039a019c2c381791e8205d476d8ee9073200fc29281b107ae33b467484e31781019e3158a31052a183422e81cd01862fb470781bd05260a6c53590c31bf6117c4b28e9100f60c4c2208521028e074c13686ef10d60e846cf8eeb08ba10e475b85c300ce145c32180a30f5224a44d981ed12a1028e6cf89fd05160fca033cd9f0a1a11742fb85c314d6019c3488597070e14940518705015614ac1e281d5824a2c0a051c23f0911019e6cf854f158e040c2d287eb0596124c03381130836028c38284bb1341019e40480670e0a27aa033c70500cd074e3158e491f2a) (ReplayFast.packedGroup 6 0xa5639f80ac839f073c0564249849202b2149cbed01590a4642280ac8513155c0564279a16602b2137cfef0159099e86c80ac84c7383c056425990fe02b2128ca31015909163c180ac84870a6c0564241930e02b211fd06f015908ee13180ac8473099c05642379f7202b2119d0eb015908c674880ac845f277c056422b846202b2111c5b70159086e24180ac842f09140564213a06602b2105ced50159081e6fd80ac840717ac05641ffa04a02b20fcccbf015907de72380ac83eb396c05641eb9c9602b20f4ce85015907962e680ac83c7175405641db8ba602b20ebc2950159074e32280ac839718ac05641c78c5202b20dec627015906ce31280ac835f183405641978c1202b20c9c2910159063e14980ac82f7193405641758c8e02b20abc64f015901561b1806b0375014e0d2805502ae3ee402983d480ab009c145405380060e24145855500a601520b3c1b7037218a42004163856606f2065c4770195057e0ae823a82af0144056c34501590556314839a828708cc0a1411b886e046a0a9c98d0579052e11182d682930a7c32a4143804242ba08dc60d042d0466013817a81870554204836d054217742ed83471c363eb2030c15100c102b60e58e2f015a3a7c3748f17040502b617386e904063a84105811500060e2406185e903fe0a8c05682af1b0207ac24c855502aa3c8c3b785fc8187000c1c48ea104160454103855f02321aac0af80ad03d20a8c1fb86210652186406187730d6e1fb48364119840e082c7508119209a07aa08cc55f00060e240d28499022a07fc15181551e461dbc2fe80ac82031a5c350800c81ff14ac2448ab3057e135c0c78af4808b01143d140fb82321c1410f40ed86fa06bc10240e78dfe0462072c4750291038622c902881970acc0d9406d80da158c2af85470429030e08a86a90bce13aa05bc0050401016e02d81c7041d020635985bc80f707dc0b081cb00f608c44cd407b898241d40b0806b06c6137c00680ab04320a242258943066a3eec14f8f2f0ede1c443b486f3058a274c07c81ef00f605f47a4824e80ff43a40f14033836e06e4019407b93360864013807b0b5e026a03dc49d085e01ac2bd81771dc901e6139858680e7058c4ef40698636052a024c1610091017e6078b4d0a0d00a62fd80250052273c2cb811a803717cc2fd86b50a16142428d8e6d03ea41ca008cabb056e121a002c01b000a00440d280808023189c0eb80110e0a22ea008c00500060e240d280110e0a22fa008c011004e1a742ee874f0485006e38286fd11a10016717800500060e240088027034a1c1400688b9115a15540294005803615dc21b856f0eda370c02f85830eee199400282ba8037000c0088707068a189c7dc80c31bf628c42e18705001a22ec3d488c90d56136c05885870a42006c06b8855077d017e2b7857c807f0fc401f401180be18d40088569065a12c401486fb1d820de46ef840b0df601ec382800d1176238c464405f8e0a2312026c00701ca3c2a013c6fd004e01341ba8705034a2342013c04d06c60fe4026805f004e3a9c07280070395017e0d2804d809a0da402dc7050dfa25ba026c369009a0154074404d8d121c1c1b1906b0689009e1b9805a801f193c2c9864c801b003478b892f0c6a003c4ad823900060e2401389a500be03dc4de8057009a275a02fca050471009e007823900be370c3378d75155a28142b7876d0d9215f40a7802680bf08e402880ad1e2e24bc07b89bd00be1db46e1856f0d9215f40a7866502a60aec519405f847201440568f17125e03dc4de832d13ae000c1c4800f12b62694026c55900be0e8c00cc3f100cd003e0d2800d93ce1bf411c40039e2a050c78b800d01fe18d402680030a2a0a4c0588586801b003400c8515001d006678b86351c320404039807915a21012007cf1700a23a840568f150cca1b2c37b82f7000638640c982c7003204547528be10d762f0a006c0031e2a3c5c337866509a21b2c37b82f700a23864006800f103e00660288ea1015a064c163811501d9003e05680790856161c76d8193069500360018f151e2e38b474e866f0cca134437b81011c320f0436582f7028619c42b48987001a0fb47c3842b0b0e05dc0b48edd04d6127c007826f05d624e449a892104361514532400f9e2e3c5433286f70d960bdc78a81431e2e065c23d400d821a078a001cf171c32000c0078251001a147c0ba400d8c6a000c78b8e19001e094414983130dee3bac716857b1e2a050c338856900d210fc12680e114ea00640fc8287046e17d40b3810710be0b840b985991f1a0ebc006807f09fd003e001800f0c6a013603980770801003e0808f5b1c5a15ec28a8e5921a2078a001ce1902021bdc12c8f171dd638b42bd80511d42003c257804d1eb6064c163811517c62f745cc8a6317be1044065845109221eb40018785166a1be45ed404d801e148478b86f71dd602dc026833a816f014475080ad032603ec163400f9e2e014475086f71dd638b42bd8f15028615a408082af1696055c007824d0a86254c07389ba801f02dc726824b0a8a003c13c41b38cee0ad4539801c808711cc0d980431ab906966e9815f8742050a0a9c0050af903ee19480fa8287040433786711ffe050c7268b1d02a5050e35786ad0ce23ffc6ef908d02021aac0a180290816425c0b6815e82eb))) (q (q (ReplayFast.packedGroup 6 0x10a421680510526096c0fb40158046005404580d900a200240278b4b038e03840cb81ff03ea10b405986cf02ce013411a8a77007e0abc7e08090804701440e38b4b00120364027801501160af40a0819703ea07fc174854100461b3c11a8583073a11e4126402381b20144004804f002a022c2a08b4b038e008c07380770579039e0288b4b00ea038429180b1028e050407380e9028a022a074c05104822d5a073c17d027a044a011c07508521be468180b1055a008c55681c0802b03640288009009e01d40e380e11d0e08c4133825105220a4c29180b10b321be40a080b3074e079c13290ad155a0ac482c86bf002a19b408d40b380b6016413b80b304e90386028814d01c2092429140e180a20534832852304e610a4348827881ab0aa40e6823d1eea08b2054c4510115026635a80290d22026475f80a90592041c25340d18af604b2065c81b1f65030e12b8205042a154404d409f9cf61a0410782a1051e1a8a04ac54f001e0a12045c08b012a02343c3408b81161c1c00440958dce022a047c08f004e020c0518371027d020e0138e7b06e20802025cf5504d60fe419a803f013e020c04a90131bbe012c7a18f5a812b09ac11a809506b209c4028827b055902fe7ad82031e9102561358f5507f20cd401f809f0106057433b83550566058c0cc8051012a319408b8191179502561358f55011e0fe419a803f013e020c0ac815d00aa08d404a81850b0e03941b285190996030c2bc40958e823d6c7a4847708b229ca041c3f91d8e401c0bf818105ea3d6c7a480950106032c13f409f84d6027c803827b01a201440db82bc813f0f7c0db80d100a218dc15e408f834a09aa03fcc6319f606445e4407d801206bc0df406d8b0640c42c3405f9bbe3cfa014c565001d0086290807e803706dc0dc81cb0579003e06c86cd0b0605940dc81b71e720084012808d00a2023c06a806d017e04d425186b502560b544128dad0376044400d85ef02da05ac014829f00be16840e880b1067a146c00781b109fe06d40f986bd013e274a036c57d1e720354070807d00a202342c180d902ca00848558303029e14ec0b580ed011601b402340e180a2053c70a40d580a2160c163816b1fa5023e0288161029e14ea036c06d011d006e06a882502ca128c05f80d90035036e1d2810500110366028824481af0e4c1c8821e814704cc100408d80a20022043c38d1cf1016607380fa80130694004401186ee0362007cb6509a6024427f4009801206e40db81bd05790026007800902fa06f43658011040e055c12980d7032e29da008c6cb037a000c0078009057605f412981d301ae29dc043826901c2019a004c00f046e3d6400480590022161c0a3842d011a148a008c00f046e3d6402c800915c607241de836f002101662c18003046e003c2b780a31eb609c40c0858700b2079c0a38249021e148a004c003001200d61388156801306f410382371eb2003c0518113006a161c37c84a501d20024046c51f0119002627f800903da3c5c08f408d821a043c0e7826b03ce004201ac29515c600d41de8010806b079c16881c8801f161c0518aad0006160c377856f037a1b2c0ea8035030a03cc06d845f001e21dc04680f51549036e2ca85910b09003e07981d50b0600d40c2823701462ab42b780030dde06f4365845f10ee0e8c07a805902f6003c0f380e9030a0d8c0a8825d07121a44279845501b6052c1d382e1053a143c664834309fe07843be878100d21dc4389800905f219fc098891e81eb091c0f381d30d221612079c1bd032e05d201ac1d50b06000c37780a30d9605cc856810301e603d4348856f1eb6000c0b9823720561bbc01a8273002a00fc244824104d500d60518173046e06f4128805916ae2c7401a41d5814605bc0b885030d9606f40cb873c823f1c140ea40a38ad2160c0de8fb70cde19c433280a3046e3d04196816902da0b7c3d9856900061b2c01f81bb0b762f046ba8cf10352047c58141c182fa094c81440e58bde03940e041ab9e6608d40d541c5a1162b520d6cb0f19fa068461241ab8eba0b0c76b40898a9e02240d681ab158506662a78117033218520dfc4590337380c749857882cf014412040c58d9a059c290851f1f2e17cc02880c482cf14d4028820a82772f0460c819b160504ce37f825481ef06bc0e282d680570fa4015810907d61342061c4770709015e0df8fd9057d00fe14582dd007e0ec40288057018500fe145803f04be1bf471780fa80a7180c7da403f80a2030c145825f0dfa1c1407d8053007e2482061c2e3034a059c02882e3037a0f5c145833f0276030c1d8909d07aa1c14001838901ee04ca0b3c16702750b8e14582dd8dfa3eea0b3c25f07c902b60b380ac80e701cc0564033806602b203fc07f0159006600c80ac807f00fc0564045808a02b2007c00f0159015e02b80ac859f0b3c0564007800e02b216dcdd50159013602680ac8147028c05640f781ee02b216bc3e70159019e03380ac80cb0194056413d827a02b20a7c14f0159031606280ac80b3016405642c79a1a02b200bc01701590b1622080ac857f37d405642bd880202b215dc515015905560aa80ac856f0efc05642af89de02b2156c47d0159084610880ac85470c5c056429f85b602b214dd0ef01590a0614080ac83830704056411b823602b214cce250159) (ReplayFast.packedGroup 6 0x8740178029001a0e4c1a4855c805f01440cb81db03c6006400086ff058a079410e80b1003a03b411685c30f523b3c006401980a200742e181db03c6079407680b10032059c00240198dfa1c140818685005e003440387e91b9a1dec00c809b00f6021c02d401980a2009c68f908701160064088402f8e0a1bf40148105005e011c86b864a805f14642c3401781f615f2001c051002e029c21b81c7005e08ec0018716803b01440e38175003a137421680030a420144015c1970589008e135814503ce339a00ec01d004615ac2c1856b0061008e00687050dfe000200ec05103ea01440cb401780a2084a004c0511ff21044247400782160b82000c01701ea1a3c0008007093614640968586800f0144073800101d2002408f801701ea001c0118681066a1a3c36780f30652065c03881ef012a035c5098a1517962f0c0a4834f092608bc06880e5049d00060748009023e005c07a800700461a04079833502ce020c000806b005600742d680e6803b014434785191dc23acc24f810d053d005e004811f01d203cc04b801380a20132003c051021e001a004c0e9003a039c004802b0932005c059803300460a843638681010201dc82587d5002601d421a83c2802700cc0118681003a039c004802b0932005c05986c70542020403b904b0faa004c07a8e81011610cc1e140098012036403a400980a2002410d80768013004c07a849d0066008c00e80e7002e02cc3478ebb0116015401d80c5001213542688eb3008202e202ac05108621a3c310858905421b1c114836b0c0e0f4c78087210eca05446df8f97100e17cc2e182168067014400b80b3002603d402a807500ae01dc2c486210126046c01d80330cc21744039877e8067004c07a8093023600ec00e809500aa01d4073805700ee0fdc310858900661434074869b002e02cc27387bf1d763eac045409380a2015403a801d01ce015c03b83f70c421624019850d002603d4074869b002e02cc01585ff02ce1efc01d80739f5600640454057802603d408780550d220074019851f1ab635a2019c01301ea015400e8fa3189e00cc6b480768067014402a8075002603d4348810f081a00ac00e80e7002e02cc02b87ed100e170c2c381970066167a02bc4350fae0f0a02ac01700aa059c061405580a2007407380d90056126404a801301ea005c059838d005e022c4078229048202da017c0510031007600980f50a32438c00b801301ea03a401490df005604e404f80f90d1e3b8200bc01700a2004c07a819702ce1b3c1ce8f33046a0fe4259815902e208e471081f103a2015c01781d70505005e028819709be059c00980f50032072c117839d1e6612cc737814302ba005a009c01301b2059c028805501ce00740458075002600ec04a808100ee16241fb8621032e03a473387bf1f5601cc059408180a2086a02ac02900250076009802900a2004c21d801d1d8a06bc76584af01b242ec0ad82c71d2605bc0b9816b0b0e038480e82cd02f60154011859901fd00760288013035e12ac25490c305020072009c0e90056020407380130166024c09e808b0cfe125c25790930fba04d43ea80b7054a1edc1c081dc8127014404980750ad607a40c7824281273dd406587db0046384c050819f0075004e028801301ee022a009c051014a112c36781970056072c117823500263ccc1ce8e21012601dc0a881590d321cbc11c87d700ea0f447ca87ed0c420c942d040a580a2020407386b5032e12bc22580a502ce3f641fc822f1e6607ac144816d01a640542c1408180a212bc26e812b002a04dc040417b80a208fa040c4dd095e04ac00a80e90d3601d4286802b027a0202095c05109ba12bc0bd812b026f03ec119412b89ba12bc09580e90d3600ac09e813682f701440e381758b0e05960db816183720af209bc051032e020403a81f503fe161c11081db0161020602881370b3601dc1fa81b303ca0202004c0c5001105560278541008d046e7d280c5818a003a061c0270235023604680c2813f023404f4095811a0252041c08d0105028e04680a280b3023402c40d7811a035a05bc08d016d054e046819a80e30234038407b811a01ea0a7c08d05b1016e046805a8137023404d414b811a061a0a2c08d0319013e046804e8273023409c4047811a011a076c08d01d904f60468152826b02341464133811a1bd2098c08d0c5904ae046827c823f0234112411d811a3b3208dc08d04c1025e0468096822f02344804111811a3db2084c08d0749041e046896e820b02344fa4103811a27fa07dc08d0af103d6046822681e7023410f40e9811a0862073c08d042902ce046820e80ef02341064075811a081201dc08d040100ae04681fc8047023473d4011811a274a004c68f081a00ac084803a800f004400340038006038402880230a4600240a080768047071c216842504920a8c138847e8013022c05980750a9e0144004802301b22d2c2918147009e011c47d880b002902ce02882da80ef014400481c7035e10dc12882cf00ce09c414d80cf04da2db433a831c80eb160c011c0750af602c40288154800701d402880030af6055405840038b06153c0118051000603645a5850d009e011c24b80150d06150c12581511e220b6c3ea87b7097a12fc1ee80f90526022c47d836303b1008e5a58141205604747ac8523003e)) (q (ReplayFast.packedGroup 6 0x180c00f400d80a2006c028800300b60e3406c80ed008e00040078029000e00340b3801101160b1c21d8f5b060e0b2a008c54700390036001802918ea0f1467d80e10b0d000601380010dfe059c0c1400b80a2130416380a704c610ec0d786cd000e036c06782a5039608ac12c8173019a018a001c00d0dfa004c00482a50d22002c006800301161ad405a8027013604c402988210a621c14008810703b20ddc030401380260032001c00d0006004e0048047009e1bf438280130041000e0048003001600340138099000a1814023804f0d3a03b2006c00d0116000c09c8051000600040058009008e013c37f80ed0d2200544168dcd01aa404402682a706ee054402e401580a2000437f83930c3e07e410e400d80a200041c9800b08960024023804f0dfe1a442ad87e70e2620cc30f821d0d62088a005c00b0222002c37e809b0e0a009c00a808b00721554006400b802a022c023800b009d005602880070006005c118852280170144003800b038e00540b085868017000437f808d0fce1c4c419823d00020e4c08090d2800f1c5c28e814d0a42051c003800102020094005808b00121904023804f0dfe016c0aa8015047a0e3c01b400b80a21c5c0a68019028e00241d3800b02f500960288717028e053428e8019001e00940d7817b02a616641d38008804b03640038717028e053428e80190116002407683310c82016c1b183810039001e38b81470a4205340a0851d003206dc012800f0dfa00240238705054a0cc43208007020e052c1c08005005a022c2a387f700d2054407e8112805b01440d7817b0b32054a012c6fd00121c5c0a681470c82148404d87050022008608c8106803f1bcc11487f7104e1f8c0a8831f02050076218838d0d8e000405181010c4621a43038229066e20b200cc1b70032161a004c009015604fc3828000803300242908019027e04ca00cc1b70a3a05040a3814d0c82016c02c838b022e003408481150e29000e02881af03d207dc00182210ad6090a005c59900cd0026028801d00a2002c00480190396081c045801f09be00b40aa802102ad007e02880190396081c045800b0572079c011801f13960a8c2c38021028e055481f80ea80430144010858680170144012800a805b178c1fc402580a2006c00482b9005a009479980510326079c1358b17185a0624636402580da0092016c02500da0144138819300120ae479982d303ce01940c040258572009400f867b00f10096028801902ae0024012827105550096011801f0572009401681e704d63f52016c24d073a0022012c0510325008e028801a803f0144005c01902ad002602880090016059c15c803f066a00640e5802d0046007c67d8cf70066112c2288025150d00b6028800b046a072c0b38009057200fc19a801906c60d7474a8fd702be012c0ac867102c60a6414380452052070c0458091079e084200fc0510016072c0048167003e0ae401f83350032081c011823501160094016802f00622c3401a807f05ea017c0be856b0f2e20aa01ac16d0356308c0ce8bc8806306840ca8c2302da318a017c451005e2c240d08195183e05b462f402f8062317c0c58191183e00bc5e24031809205b479881770af637ac0aa402d805a293c0188a6d02da06ac6c6819d14bd00c60c5819114d2297c017c15d1bbe20ac2b5861c805b06840ca8d8b14d900967a4817302f2038a011c051046a0d747eb815f19de33ac0ac8045011611445428f4920520a62005c05100120ae401f8335003209bc011400980a2006413780090572023a004c051003200d4028801905720cd401f801f005a072c01d802f069a1b3c0b2801f057200fc19a8019049e0bd4421817d001613742828043004a00246318bfd168a406c6304025961a00c456a400b80a20484091807d2121002615c8335007e02f400f884305ea006401e81891846307c6138b3d16d23084004802501ba40bc0fd820903be3032004c84318420bd459e8ca90246307426e84690ed6002c004403b960630640848ec70276062415a8ed718b500b602881cb023a04246778ceb06ae05640168b03018200ec0b7816b16c6122462d90311bbe20ac654812f19da13740378125096e1d2c5ab403b80a233bc54284510067081c045402d80a228bc0e58271017e09640548a84803f0144016801f003200d2017c05100320ae413781e6805b007c15c803f066a0064017800f021208d40168b0f161a2b54293804e80632ac480d8b0a805b014406f80311dae03bc1af8179005a068c6878d151a322a3c042841f17d614cc81e402d80a2308c5348c1f184e031c228802d09e900c606481a3038900be028801f057200fc19a8019023a059c018816b02d21d7405d809d006600bc6878d19151e021420f8beb0a6613d2019c05108c2006415c8b091622293c5618ab1083e031c22881270582124457987af1fb21cd457b402f8eba06a45e2846b005d00c657c857e805f05ac3ae80bb14be02bc27a401f80a200640ab8031057200bc00f83df0b05007e15c8031005e00fc19a805101a63d6c7358e0b056e007c0c7808b012200cc14b8129016100ce17a8ed702f900be01f8335005e00fc19a803301e20222019cb0f19fa069c0ca8bcb0eba3192018c01900a207fa017c00f029e06b200ec26f0033014400e80ed0032000437f85c303ca) (ReplayFast.packedGroup 2 0x900a2000c00090df000a161c2be80ad01f5001602880010a3e001c015400380a20004003849d00121a440878b7500550006001800109820022000c051000600a406c80010012011c076805b0d8e0e3400681090482008c005808b0862007400286fd0e0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24613 : (runProg 6 (evenMask 217) (s24613,get4 s24613 0) p24613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h104 h110 h112 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s24613 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z5868,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z7298,Z1808,Z1808⟩,(R u53 Z2757 53)⟩,⟨⟨(R u1 Z186 1),Z4616,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1178 87),(R Z6825 u110 110),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2027 u104 104),(R Z7468 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u57 Z2950 57)⟩,⟨⟨Z464,Z5389,Z464,Z464⟩,⟨Z1373,Z6980,Z1373,Z1373⟩,⟨Z2228,(R Z7706 u104 104),Z2228,Z2228⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5677 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u78 Z1543 78),Z7177,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R (R u112 (R Z2503 u110 110) 112) u128 128),Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z6336 u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z7348,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u78 Z256 78),Z4730,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 Z1242 57),(R Z6865 u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R Z7572 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z544 u79 79),(R Z5451 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1393,(R Z7018 u110 110),Z1393,Z1393⟩,⟨(R u112 Z2281 112),Z7738,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3357⟩,⟨⟨(R u15 Z719 15),(R Z5714 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u87 Z1594 87),Z7199,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u114 (R Z2609 u113 113) 114),Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4330,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z6549,Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R Z7388 u110 110),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z341 4),(R Z5162 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z6905,Z1305,Z1305⟩,⟨Z2161,Z7645,Z2161,Z2161⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z581 68),(R Z5506 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z7068,Z1469,Z1469⟩,⟨Z2353,(R Z7764 u110 110),Z2353,Z2353⟩,Z3427⟩,⟨⟨(R u65 Z845 65),Z5764,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1623 32),Z7238,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R Z2665 u113 113),Z3722⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4496,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,Z6754,Z1125,Z1125⟩,⟨(R (R Z1974 u104 104) u110 110),Z7439,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),Z5326,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,Z6930,Z1338,Z1338⟩,⟨Z2196,(R Z7676 u104 104),Z2196,Z2196⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u78 Z635 78),(R Z5563 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,Z7116,Z1499,Z1499⟩,⟨(R u15 Z2420 15),(R (R Z7838 u104 104) u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3505⟩,⟨⟨Z917,(R Z5811 u124 124),Z917,Z917⟩,⟨(R Z1735 u50 50),Z7260,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u53 Z2728 53),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z5872 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z7304,Z1816,Z1816⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u65 Z208 65),Z4644,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,Z6831,Z1182,Z1182⟩,⟨Z2046,(R Z7484 u110 110),Z2046,Z2046⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u78 Z473 78),Z5410,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1377,(R Z6986 u104 104),Z1377,Z1377⟩,⟨Z2238,Z7713,Z2238,Z2238⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R u15 Z707 15),(R Z5684 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,(R Z7182 u104 104),Z1553,Z1553⟩,(R u57 (R u53 Z2518 53) 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z6456,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z7353,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u78 Z274 78),(R Z5099 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1270 121),Z6884,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z7586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z551 4),Z5462,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1401 32),(R Z7032 u110 110),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2316,Z7746,Z2316,Z2316⟩,Z3375⟩,⟨⟨(R u15 Z723 15),(R Z5729 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1609 32),(R Z7211 u110 110),(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2623,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4360 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R Z6588 u110 110),Z1105,Z1105⟩,⟨Z1919,Z7409,Z1919,Z1919⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z351 4),(R Z5184 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,Z6909,Z1317,Z1317⟩,⟨Z2176,Z7649,Z2176,Z2176⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z589 68),(R Z5529 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z7073,Z1473,Z1473⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z7799 u110 110),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3462⟩,⟨⟨Z875,Z5781,Z875,Z875⟩,⟨(R u32 Z1627 32),(R Z7244 u110 110),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2689 u50 50),Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4538,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1157 87),Z6768,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1984,Z7444,Z1984,Z1984⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z421 65),Z5338,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1344,Z6937,Z1344,Z1344⟩,⟨Z2212,Z7690,Z2212,Z2212⟩,(R u64 Z3216 64)⟩,⟨⟨(R u78 Z679 78),(R Z5581 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1504 32),Z7123,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u112 Z2430 112),Z3564⟩,⟨⟨(R Z942 u23 23),Z5816,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u114 Z1744 114),(R Z7266 u104 104),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2735 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z6129,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z7334,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u65 Z218 65),(R Z4712 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1212 87),(R Z6842 u104 104),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2056 u48 48),(R Z7506 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z490,(R Z5416 u124 124),Z490,Z490⟩,⟨Z1385,Z6990,Z1385,Z1385⟩,⟨(R Z2264 u48 48),(R Z7721 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3331⟩,⟨⟨(R u15 Z711 15),Z5700,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z7186,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u114 Z2598 114),Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z6497,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),Z7360,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u87 Z310 87),Z5127,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u121 Z1277 121),Z6890,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2137,(R Z7599 u104 104),Z2137,Z2137⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z560 4),Z5479,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1423,Z7042,Z1423,Z1423⟩,⟨Z2321,Z7751,Z2321,Z2321⟩,Z3412⟩,⟨⟨(R u15 Z729 15),Z5748,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1614 32),(R Z7221 u104 104),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2646,Z3692⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4376,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R Z6725 u104 104),Z1114,Z1114⟩,⟨Z1939,Z7425,Z1939,Z1939⟩,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u68 Z365 68),(R Z5191 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,Z6917,Z1326,Z1326⟩,⟨(R Z2183 u110 110),(R Z7661 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3158⟩,⟨⟨Z599,Z5540,Z599,Z599⟩,⟨Z1479,(R Z7089 u104 104),Z1479,Z1479⟩,⟨Z2412,(R Z7812 u110 110),Z2412,Z2412⟩,Z3489⟩,⟨⟨(R u114 Z894 114),(R Z5786 u124 124),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u65 Z1692 65),Z7250,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2698,Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4548,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1163 87),(R Z6787 u104 104),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2003,Z7454,Z2003,Z2003⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z428 65),Z5371,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z6944,Z1358,Z1358⟩,⟨Z2219,Z7694,Z2219,Z2219⟩,Z3257⟩,⟨⟨(R u78 Z684 78),Z5586,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1511 32),(R Z7131 u104 104),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2438,Z3575⟩,⟨⟨(R u87 Z954 87),Z5833,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u114 Z1755 114),(R (R Z7279 u104 104) u110 110),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u117 Z2741 117),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z6197,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z7343,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z249 u14 14),(R Z4724 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1224,Z6848,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R Z7555 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3001 57)⟩,⟨⟨Z535,Z5429,Z535,Z535⟩,⟨Z1389,Z6999,Z1389,Z1389⟩,⟨(R u112 Z2269 112),Z7730,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3351⟩,⟨⟨(R u15 Z715 15),(R Z5705 u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1569 15),Z7193,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u114 Z2602 114),Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4260,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z6533,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z7372,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2859⟩,⟨⟨Z334,(R Z5135 u124 124),Z334,Z334⟩,⟨Z1288,Z6901,Z1288,Z1288⟩,⟨Z2151,(R Z7639 u110 110),Z2151,Z2151⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z566 4),(R Z5500 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1444 u124 124),Z7048,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2344 u110 110),(R Z7759 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3418⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5753,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1618 32),(R Z7232 u104 104),(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2658,Z3716⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4410 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1120,(R Z6742 u104 104),Z1120,Z1120⟩,⟨Z1957,Z7432,Z1957,Z1957⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z377 68),Z5318,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,Z6923,Z1331,Z1331⟩,⟨(R Z2187 u110 110),Z7671,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u78 Z631 78),Z5551,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1495,Z7111,Z1495,Z1495⟩,⟨(R u15 Z2416 15),Z7825,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3498⟩,⟨⟨(R u114 Z903 114),Z5794,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1703 65),Z7254,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2722 53),Z3739⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4586,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),Z6819,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2023,Z7459,Z2023,Z2023⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨Z440,Z5382,Z440,Z440⟩,⟨Z1367,Z6972,Z1367,Z1367⟩,⟨Z2223,Z7700,Z2223,Z2223⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z692 78),Z5668,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1533,Z7135,Z1533,Z1533⟩,(R Z2453 u79 79),Z3589⟩,⟨⟨Z967,(R Z5863 u124 124),Z967,Z967⟩,⟨Z1787,(R Z7288 u110 110),Z1787,Z1787⟩,(R u117 Z2750 117),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z5869 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z7299,Z1813,Z1813⟩,(R u53 Z2761 53)⟩,⟨⟨(R u65 Z202 65),Z4632,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1179 87),Z6827,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2028 u104 104),Z7472,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z465 u14 14),(R Z5394 u124 124),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1374,Z6982,Z1374,Z1374⟩,⟨Z2232,Z7707,Z2232,Z2232⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5678,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1545 78),Z7178,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z6361,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z7349 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u78 Z263 78),Z4732,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),(R Z6871 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z7576,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z545 u79 79),Z5452,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1395 32),(R (R Z7023 u104 104) u110 110),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2292 u124 124),Z7743,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3359⟩,⟨⟨(R u15 Z720 15),Z5715,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u87 Z1597 87),Z7200,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u114 (R Z2610 u113 113) 114),Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4334,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z6553 u110 110),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z7398,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2892⟩,⟨⟨(R u4 Z345 4),Z5163,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,Z6906,Z1310,Z1310⟩,⟨Z2164,(R Z7646 u104 104),Z2164,Z2164⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z583 68),(R Z5507 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,Z7070,Z1470,Z1470⟩,⟨Z2354,Z7766,Z2354,Z2354⟩,Z3430⟩,⟨⟨(R u65 Z851 65),(R Z5765 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z7239,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,Z2666,Z3724⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4502 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,Z6755,Z1126,Z1126⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7440 u110 110),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z398 1),Z5328,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,Z6934,Z1339,Z1339⟩,⟨Z2198,(R Z7683 u110 110),Z2198,Z2198⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z644,Z5564,Z644,Z644⟩,⟨Z1500,Z7118,Z1500,Z1500⟩,⟨(R u15 Z2421 15),(R Z7840 u104 104),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3506⟩,⟨⟨(R Z938 u23 23),Z5812,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1736 u50 50),(R Z7261 u110 110),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u53 Z2729 53),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),Z5914,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z7305,Z1817,Z1817⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z212 65),(R Z4700 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1197 32),(R Z6833 u104 104),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2052 u48 48),(R Z7495 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z478 78),(R Z5412 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1379,Z6987,Z1379,Z1379⟩,⟨Z2241,Z7715,Z2241,Z2241⟩,Z3317⟩,⟨⟨(R u15 Z708 15),Z5685,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1554 32),Z7183,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u57 (R u53 Z2524 53) 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z6493,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1860 68),(R Z7356 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨Z277,Z5100,Z277,Z277⟩,⟨(R u121 Z1271 121),Z6885,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z7588,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z554 4),(R Z5470 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),Z7037,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2318,(R Z7748 u104 104),Z2318,Z2318⟩,Z3376⟩,⟨⟨(R u15 Z724 15),Z5730,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1611 32),Z7213,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2634,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4362,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,Z6716,Z1107,Z1107⟩,⟨Z1924,Z7421,Z1924,Z1924⟩,(R Z2908 u104 104)⟩,⟨⟨(R u4 Z352 4),Z5185,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,Z6910,Z1319,Z1319⟩,⟨Z2177,Z7650,Z2177,Z2177⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z590 68),Z5530,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1474,(R Z7076 u104 104),Z1474,Z1474⟩,⟨(R (R Z2371 u14 14) u48 48),Z7801,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,Z3465⟩,⟨⟨(R Z888 u50 50),(R Z5783 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1659,Z7245,Z1659,Z1659⟩,(R Z2690 u50 50),Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4540,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1158 87),Z6781,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1986,(R Z7447 u104 104),Z1986,Z1986⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z422 65),Z5339,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z6938,Z1346,Z1346⟩,⟨Z2214,(R Z7691 u104 104),Z2214,Z2214⟩,Z3237⟩,⟨⟨(R u78 Z680 78),Z5582,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1505,(R Z7124 u110 110),Z1505,Z1505⟩,(R u112 Z2432 112),Z3566⟩,⟨⟨(R Z943 u23 23),(R Z5829 u124 124),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u114 Z1746 114),Z7267,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u53 Z2736 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z6189,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z7337 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u65 Z219 65),Z4716,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1215 87),Z6843,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2083,(R Z7516 u104 104),Z2083,Z2083⟩,(R u121 Z2982 121)⟩,⟨⟨Z493,Z5417,Z493,Z493⟩,⟨Z1386,Z6992,Z1386,Z1386⟩,⟨Z2266,(R Z7723 u110 110),Z2266,Z2266⟩,Z3337⟩,⟨⟨(R u15 Z712 15),(R Z5702 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7190,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u114 Z2599 114),Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z6517 u110 110),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u53 Z1879 53),(R Z7366 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u87 Z317 87),Z5129,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u121 Z1279 121),Z6891,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2143,Z7633,Z2143,Z2143⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z561 4),Z5484,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1441 u96 96),Z7043,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2334,(R Z7754 u104 104),Z2334,Z2334⟩,Z3413⟩,⟨⟨(R u15 Z731 15),(R Z5750 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z7227,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,Z2647,Z3696⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4382,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,Z6729,Z1116,Z1116⟩,⟨Z1942,Z7426,Z1942,Z1942⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z366 68),Z5192,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,Z6920,Z1328,Z1328⟩,⟨(R Z2184 u110 110),(R Z7663 u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u64 Z3170 64)⟩,⟨⟨(R u15 Z614 15),Z5547,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1481,Z7093,Z1481,Z1481⟩,⟨Z2413,(R Z7818 u104 104),Z2413,Z2413⟩,Z3493⟩,⟨⟨Z895,(R Z5787 u124 124),Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z7251 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u114 Z2704 114),Z3735⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4554,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1164 87),(R Z6789 u110 110),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2014,(R Z7455 u104 104),Z2014,Z2014⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z430 65),(R Z5379 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z6948,Z1363,Z1363⟩,⟨Z2220,Z7695,Z2220,Z2220⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z686 78),(R Z5660 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1513 32),Z7132,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2439,Z3577⟩,⟨⟨(R u87 Z956 87),(R Z5835 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1760,(R Z7281 u104 104),Z1760,Z1760⟩,(R u117 Z2744 117),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z6253,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z7344,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z250 u14 14),(R Z4726 u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1234 u96 96),Z6856,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2112 121),(R Z7562 u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z540 u79 79),Z5430,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1390,Z7001,Z1390,Z1390⟩,⟨(R u112 Z2273 112),(R Z7735 u104 104),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3352⟩,⟨⟨(R u15 Z716 15),(R Z5706 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),Z7194,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u114 Z2606 114),Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4308,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z6537,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),(R Z7377 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u4 Z335 4),(R Z5145 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,Z6902,Z1299,Z1299⟩,⟨Z2154,Z7641,Z2154,Z2154⟩,(R u64 Z3071 64)⟩,⟨⟨(R u68 Z574 68),Z5501,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z7053,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2345 u110 110),Z7760,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3420⟩,⟨⟨(R u1 Z814 1),Z5757,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z7233,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,Z2659,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4412 u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1122,Z6750,Z1122,Z1122⟩,⟨Z1969,Z7434,Z1969,Z1969⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z384 u104 104),Z5319,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1335,Z6924,Z1335,Z1335⟩,⟨(R Z2188 u110 110),(R Z7673 u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3183⟩,⟨⟨(R u78 Z632 78),(R Z5556 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1496,(R Z7112 u104 104),Z1496,Z1496⟩,⟨(R u15 Z2417 15),(R Z7827 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3500⟩,⟨⟨(R u114 Z905 114),Z5795,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1706 u113 113),Z7257,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2724 53),Z3741⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4610 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1175 87),Z6821,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2024 u104 104),(R Z7462 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2946⟩,⟨⟨Z456,Z5386,Z456,Z456⟩,⟨Z1368,(R Z6976 u104 104),Z1368,Z1368⟩,⟨Z2224,(R Z7701 u110 110),Z2224,Z2224⟩,Z3263⟩,⟨⟨(R u78 Z699 78),(R Z5669 u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1534 78),(R Z7161 u104 104),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u112 Z2487 112),Z3591⟩,⟨⟨Z970,Z5864,Z970,Z970⟩,⟨Z1788,Z7295,Z1788,Z1788⟩,(R u117 Z2751 117),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z5870 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,(R Z7301 u104 104),Z1814,Z1814⟩,(R u53 Z2762 53)⟩,⟨⟨(R u65 Z206 65),(R Z4638 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1180 87),Z6829,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2033,(R (R Z7475 u104 104) u110 110),Z2033,Z2033⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z466 u14 14),Z5395,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1375,Z6983,Z1375,Z1375⟩,⟨Z2233,(R Z7708 u110 110),Z2233,Z2233⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5679,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u78 Z1546 78),Z7179,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R (R u112 (R Z2505 u104 104) 112) u128 128),Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z6409,Z1018,Z1018⟩,⟨(R u68 Z1853 68),Z7350,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u78 Z268 78),Z5074,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1265 121),(R Z6872 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z7578,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z546,Z5455,Z546,Z546⟩,⟨Z1396,(R Z7025 u104 104),Z1396,Z1396⟩,⟨Z2295,(R Z7744 u110 110),Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u15 Z721 15),(R Z5722 u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7204,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u114 (R Z2611 u113 113) 114),Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4338,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z6557,Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z7400,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2898⟩,⟨⟨(R u4 Z346 4),(R Z5169 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,Z6907,Z1311,Z1311⟩,⟨Z2166,Z7647,Z2166,Z2166⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z586 68),Z5508,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,Z7071,Z1471,Z1471⟩,⟨Z2356,(R Z7785 u104 104),Z2356,Z2356⟩,Z3441⟩,⟨⟨(R Z859 u113 113),Z5766,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z7242 u104 104),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,Z2671,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4504 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,Z6756,Z1127,Z1127⟩,⟨Z1977,Z7441,Z1977,Z1977⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z415 65),Z5336,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z6935,Z1340,Z1340⟩,⟨Z2207,Z7685,Z2207,Z2207⟩,(R Z3209 u110 110)⟩,⟨⟨Z645,(R Z5578 u124 124),Z645,Z645⟩,⟨(R u32 Z1501 32),Z7120,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u112 Z2428 112),Z3527⟩,⟨⟨(R Z940 u23 23),(R Z5814 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1738 u50 50),Z7262,(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u53 Z2731 53),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),Z5989,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z7309,Z1818,Z1818⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z213 65),Z4704,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1209 87),(R Z6835 u110 110),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2053,Z7501,Z2053,Z2053⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z479 78),Z5413,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1381,(R Z6988 u110 110),Z1381,Z1381⟩,⟨Z2242,(R (R Z7719 u104 104) u110 110),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u15 Z709 15),Z5686,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z7184 u110 110),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u57 (R u53 Z2525 53) 57),Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z6495,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R Z7358 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2843 117)⟩,⟨⟨Z281,(R Z5112 u124 124),Z281,Z281⟩,⟨(R u121 Z1274 121),Z6886,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2131,(R Z7593 u110 110),Z2131,Z2131⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z555 4),Z5473,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1407 32),Z7038,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2319,Z7749,Z2319,Z2319⟩,Z3380⟩,⟨⟨(R u15 Z725 15),(R Z5744 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1612 32),Z7217,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2635,Z3690⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4364,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1108,Z6719,Z1108,Z1108⟩,⟨Z1935,Z7423,Z1935,Z1935⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨(R u4 Z353 4),(R Z5187 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R Z6911 u104 104),Z1322,Z1322⟩,⟨Z2178,(R Z7654 u104 104),Z2178,Z2178⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z592 68),Z5533,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,Z7080,Z1475,Z1475⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z7805 u104 104),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3467⟩,⟨⟨Z891,Z5784,Z891,Z891⟩,⟨(R u1 Z1663 1),Z7246,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u114 Z2693 114),Z3730⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4544 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1160 87),Z6782,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1995,(R Z7449 u110 110),Z1995,Z1995⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),(R Z5360 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z6940 u104 104),Z1347,Z1347⟩,⟨Z2215,Z7692,Z2215,Z2215⟩,Z3254⟩,⟨⟨(R u78 Z681 78),(R Z5584 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1507,Z7126,Z1507,Z1507⟩,(R u112 Z2433 112),Z3570⟩,⟨⟨(R u87 Z944 87),Z5830,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1749,(R Z7272 u104 104),Z1749,Z1749⟩,(R u117 Z2737 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z6191,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z7339 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z225,Z4720,Z225,Z225⟩,⟨(R u87 Z1218 87),Z6845,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u57 Z2086 57),(R Z7518 u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2999⟩,⟨⟨(R u15 Z512 15),Z5419,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1387,(R Z6995 u104 104),Z1387,Z1387⟩,⟨(R Z2267 u48 48),(R Z7727 u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3339⟩,⟨⟨(R u15 Z713 15),Z5703,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1565 15),Z7191,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u114 Z2600 114),Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z6519 u110 110),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1885 53),Z7367,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u87 Z323 87),Z5130,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1280 121),Z6892,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z7634,Z2147,Z2147⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z563 4),(R Z5485 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z7044,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2336,(R Z7756 u104 104),Z2336,Z2336⟩,Z3415⟩,⟨⟨Z758,(R Z5751 u124 124),Z758,Z758⟩,⟨(R u64 (R u32 Z1616 32) 64),Z7228,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,Z2648,Z3707⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4386,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,Z6736,Z1117,Z1117⟩,⟨Z1945,(R Z7428 u104 104),Z1945,Z1945⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z371 68),Z5316,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,Z6921,Z1329,Z1329⟩,⟨(R Z2185 u110 110),Z7665,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u15 Z615 15),(R Z5548 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1485,Z7107,Z1485,Z1485⟩,⟨(R u15 Z2414 15),(R (R Z7819 u104 104) u110 110),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3495⟩,⟨⟨(R u114 Z897 114),Z5788,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1698 65),Z7252,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u114 Z2705 114),Z3737⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4558,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1165 87),Z6791,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2018,(R Z7457 u110 110),Z2018,Z2018⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z431 65),Z5380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z6949,Z1364,Z1364⟩,⟨Z2221,Z7698,Z2221,Z2221⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z689 78),Z5661,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1515 32),(R Z7133 u110 110),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2441,Z3578⟩,⟨⟨Z958,(R Z5836 u124 124),Z958,Z958⟩,⟨Z1765,(R Z7283 u110 110),Z1765,Z1765⟩,(R u117 Z2745 117),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z6280 u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z7346,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2809 53)⟩,⟨⟨Z251,(R Z4728 u124 124),Z251,Z251⟩,⟨Z1235,Z6860,Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z7567,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z541 u79 79),Z5445,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1391,(R Z7003 u104 104),Z1391,Z1391⟩,⟨(R u112 Z2275 112),Z7736,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3353⟩,⟨⟨(R u15 Z717 15),Z5707,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u87 Z1590 87),(R Z7196 u104 104),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u114 (R Z2607 u113 113) 114),Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4314,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z6541,Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z7381,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u4 Z339 4),Z5146,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,Z6903,Z1300,Z1300⟩,⟨Z2157,Z7643,Z2157,Z2157⟩,Z3072⟩,⟨⟨(R u68 Z577 68),(R Z5503 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7057,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),Z7761,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3422⟩,⟨⟨(R u65 Z840 65),(R Z5758 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z7234 u110 110),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R Z2660 u113 113),Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4416,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1123,Z6752,Z1123,Z1123⟩,⟨(R (R Z1971 u104 104) u110 110),Z7435,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u57 Z2922 57)⟩,⟨⟨Z387,(R Z5324 u124 124),Z387,Z387⟩,⟨Z1336,(R Z6926 u104 104),Z1336,Z1336⟩,⟨Z2189,(R (R Z7674 u104 104) u110 110),Z2189,Z2189⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u78 Z633 78),Z5557,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1497,Z7113,Z1497,Z1497⟩,⟨Z2418,(R Z7835 u104 104),Z2418,Z2418⟩,Z3501⟩,⟨⟨(R u114 Z908 114),(R Z5808 u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1712,Z7258,Z1712,Z1712⟩,(R u53 Z2725 53),Z3742⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4612 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1176 87),(R Z6823 u104 104),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2025 u104 104),(R Z7464 u110 110),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z461 u14 14),(R Z5387 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1370,Z6977,Z1370,Z1370⟩,⟨Z2225,Z7702,Z2225,Z2225⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5670,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1535,Z7173,Z1535,Z1535⟩,(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),Z3593⟩,⟨⟨(R u4 Z973 4),(R Z5866 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z7296,Z1789,Z1789⟩,(R u117 (R Z2752 u113 113) 117),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z5871,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z7303 u110 110),Z1815,Z1815⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z207 65),(R Z4640 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1181 87),Z6830,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2042,(R Z7477 u104 104),Z2042,Z2042⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z472 78),(R Z5409 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1376,Z6985,Z1376,Z1376⟩,⟨Z2236,(R Z7712 u104 104),Z2236,Z2236⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u15 Z706 15),Z5683,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1548 u96 96),Z7180,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z6453,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z7351,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u78 Z269 78),Z5086,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1268 121),(R Z6878 u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z7582 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z548 4),(R Z5461 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,(R Z7031 u110 110),Z1398,Z1398⟩,⟨Z2299,Z7745,Z2299,Z2299⟩,Z3373⟩,⟨⟨(R u15 Z722 15),Z5723,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1607 32),Z7205,(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2613,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4358 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,Z6561,Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z7401,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨(R u4 Z347 4),Z5170,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,Z6908,Z1316,Z1316⟩,⟨Z2171,(R Z7648 u110 110),Z2171,Z2171⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z587 68),Z5523,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z7072,Z1472,Z1472⟩,⟨Z2365,Z7789,Z2365,Z2365⟩,Z3460⟩,⟨⟨Z864,(R Z5780 u124 124),Z864,Z864⟩,⟨(R u64 (R u32 Z1626 32) 64),Z7243,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,Z2684,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4514,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R Z6758 u104 104),Z1128,Z1128⟩,⟨Z1982,Z7442,Z1982,Z1982⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z418 65),(R Z5337 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z6936,Z1341,Z1341⟩,⟨Z2210,Z7688,Z2210,Z2210⟩,Z3211⟩,⟨⟨(R Z651 u79 79),Z5579,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1502 32),(R Z7122 u104 104),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u112 Z2429 112),Z3563⟩,⟨⟨Z941,(R Z5815 u124 124),Z941,Z941⟩,⟨Z1743,Z7263,Z1743,Z1743⟩,(R u53 Z2732 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z6061,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z7333,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z214 65),(R Z4710 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1211 87),Z6836,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2055 u48 48),Z7502,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u78 Z485 78),(R Z5415 u124 124),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1384,Z6989,Z1384,Z1384⟩,⟨Z2245,(R Z7720 u104 104),Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u15 Z710 15),(R Z5699 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1557 32),Z7185,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u114 Z2597 114),Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),Z6496,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z7359,Z1871,Z1871⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z304 u23 23),Z5113,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u121 Z1276 121),Z6889,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z7595,Z2136,Z2136⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z557 4),(R Z5478 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1409,Z7041,Z1409,Z1409⟩,⟨Z2320,(R Z7750 u110 110),Z2320,Z2320⟩,Z3384⟩,⟨⟨(R u15 Z728 15),(R Z5747 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z7220,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,Z2639,Z3691⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4366,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1113,Z6720,Z1113,Z1113⟩,⟨Z1937,Z7424,Z1937,Z1937⟩,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨(R u68 Z361 68),(R Z5190 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R Z6913 u110 110),Z1325,Z1325⟩,⟨Z2182,Z7658,Z2182,Z2182⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z595,(R Z5539 u124 124),Z595,Z595⟩,⟨Z1476,Z7083,Z1476,Z1476⟩,⟨Z2401,(R Z7806 u104 104),Z2401,Z2401⟩,Z3488⟩,⟨⟨Z892,Z5785,Z892,Z892⟩,⟨(R u65 Z1689 65),Z7248,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u114 Z2696 114),Z3732⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4546,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1161 87),Z6785,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1998,Z7453,Z1998,Z1998⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z427 65),(R Z5370 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z6942 u110 110),Z1349,Z1349⟩,⟨Z2216,(R Z7693 u110 110),Z2216,Z2216⟩,Z3256⟩,⟨⟨(R u78 Z683 78),(R Z5585 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1509,Z7129,Z1509,Z1509⟩,(R u112 Z2435 112),Z3574⟩,⟨⟨Z945,(R Z5832 u124 124),Z945,Z945⟩,⟨(R u114 Z1752 114),Z7275,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u117 Z2740 117),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z6193,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z7341,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2787 117)⟩,⟨⟨Z244,(R Z4722 u124 124),Z244,Z244⟩,⟨Z1221,Z6846,Z1221,Z1221⟩,⟨(R u57 Z2089 57),(R Z7525 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3000 57)⟩,⟨⟨Z517,(R Z5428 u124 124),Z517,Z517⟩,⟨Z1388,(R Z6997 u110 110),Z1388,Z1388⟩,⟨(R Z2268 u48 48),(R Z7728 u110 110),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3341⟩,⟨⟨(R u15 Z714 15),Z5704,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1566,Z7192,Z1566,Z1566⟩,(R u114 Z2601 114),Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4184,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6521,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1900 117),Z7368,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R Z329 u79 79),Z5133,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1282,(R Z6895 u104 104),Z1282,Z1282⟩,⟨Z2149,(R Z7637 u104 104),Z2149,Z2149⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z564 4),Z5486,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7047 u104 104),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2342 u110 110),(R Z7757 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3417⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5752,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1617 32),Z7229,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2649,Z3710⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4388,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,Z6737,Z1118,Z1118⟩,⟨Z1949,(R Z7430 u110 110),Z1949,Z1949⟩,(R u57 Z2919 57)⟩,⟨⟨(R u68 Z372 68),Z5317,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,Z6922,Z1330,Z1330⟩,⟨Z2186,(R Z7667 u104 104),Z2186,Z2186⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z624 u14 14),Z5549,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1487,Z7108,Z1487,Z1487⟩,⟨Z2415,(R Z7821 u104 104),Z2415,Z2415⟩,Z3496⟩,⟨⟨(R u114 Z899 114),(R Z5793 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u65 Z1700 65),(R Z7253 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2717 u124 124),Z3738⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4578 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1169 87),(R Z6800 u104 104),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2021,Z7458,Z2021,Z2021⟩,(R u121 Z2944 121)⟩,⟨⟨Z436,Z5381,Z436,Z436⟩,⟨Z1366,Z6960,Z1366,Z1366⟩,⟨Z2222,(R Z7699 u104 104),Z2222,Z2222⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z690 78),Z5663,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),Z7134,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2444,Z3579⟩,⟨⟨(R u87 Z961 87),Z5837,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1782,(R Z7287 u110 110),Z1782,Z1782⟩,(R u117 Z2749 117),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z6309,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R Z7347 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z254 u14 14),Z4729,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),Z6861,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z7568,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z543,Z5446,Z543,Z543⟩,⟨Z1392,(R Z7005 u110 110),Z1392,Z1392⟩,⟨(R u112 Z2279 112),(R Z7737 u110 110),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3355⟩,⟨⟨(R u15 Z718 15),Z5708,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1592,(R Z7198 u110 110),Z1592,Z1592⟩,(R u114 (R Z2608 u113 113) 114),Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4324,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z6545 u104 104),Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R Z7386 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2878⟩,⟨⟨(R u4 Z340 4),(R Z5154 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,Z6904,Z1302,Z1302⟩,⟨Z2159,Z7644,Z2159,Z2159⟩,Z3076⟩,⟨⟨(R u68 Z580 68),Z5504,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z7063,Z1447,Z1447⟩,⟨Z2347,(R Z7763 u110 110),Z2347,Z2347⟩,Z3424⟩,⟨⟨(R u65 Z843 65),Z5759,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z7236,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R Z2661 u113 113),Z3721⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4418,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,Z6753,Z1124,Z1124⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7438 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),Z5325,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R Z6928 u110 110),Z1337,Z1337⟩,⟨Z2194,(R Z7675 u104 104),Z2194,Z2194⟩,(R Z3206 u128 128)⟩,⟨⟨(R u78 Z634 78),Z5562,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1498,(R Z7114 u110 110),Z1498,Z1498⟩,⟨(R u15 Z2419 15),(R (R Z7837 u104 104) u110 110),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3503⟩,⟨⟨Z911,Z5809,Z911,Z911⟩,⟨Z1734,(R Z7259 u104 104),Z1734,Z1734⟩,(R u53 Z2726 53),Z3745⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4614,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1177 87),Z6824,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2026 u104 104),Z7466,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z462 u14 14),Z5388,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1372,(R Z6978 u110 110),Z1372,Z1372⟩,⟨Z2226,Z7703,Z2226,Z2226⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5676,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1536 78),Z7176,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u112 (R (R Z2502 u104 104) u110 110) 112),Z3594⟩,⟨⟨(R u4 Z976 4),(R Z5867 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,Z7297,Z1790,Z1790⟩,Z2753,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24613 ok24613)
